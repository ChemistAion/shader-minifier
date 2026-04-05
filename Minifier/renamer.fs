module internal Renamer

open System.Collections.Generic
open System.Text.RegularExpressions
open Ast
open Analyzer

// Regex that matches either ".identifier" (field access) or standalone "identifier".
// Negative lookbehind (?<![0-9]) prevents matching the 'e' in "1e-3" as an identifier.
let private directiveTokenRe = Regex(@"\.([A-Za-z_]\w*)|(?<![0-9])([A-Za-z_]\w*)", RegexOptions.Compiled)

/// Extract macro parameter names from a #define value string.
/// For "#define foo(x,y,z) body", the value is "(x,y,z) body".
/// Returns (set of param names, body-start index in value).
let private parseMacroParams (value: string) =
    if value.Length > 0 && value.[0] = '(' then
        let closeParen = value.IndexOf(')')
        if closeParen > 0 then
            let paramStr = value.[1..closeParen-1]
            let paramNames = paramStr.Split(',') |> Array.map (fun s -> s.Trim()) |> Set.ofArray
            paramNames, closeParen + 1
        else Set.empty, 0
    else Set.empty, 0

/// Collect standalone identifier names referenced in #define macro bodies.
/// These identifiers must not be renamed because macros are text-substitution
/// and can't track scope-dependent renames. Field accesses (.name) and macro
/// parameter names are excluded — fields are handled by member rename fixup.
/// GLSL keywords, builtin types, and builtin functions are also excluded since
/// the renamer never renames them anyway.
let private collectMacroBodyIdents (shaders: Shader[]) =
    let idents = HashSet<string>()
    for shader in shaders do
        for tl in shader.code do
            match tl with
            | TLDirective(["#define"; _; value], _) ->
                let macroParams, bodyStart = parseMacroParams value
                let body = if bodyStart > 0 then value.[bodyStart..] else value
                for m in directiveTokenRe.Matches(body) do
                    if m.Groups.[2].Success then // standalone identifier (not dot-access)
                        let name = m.Groups.[2].Value
                        if not (macroParams.Contains name)
                           && not (Builtin.keywords.Contains name)
                           && not (Builtin.builtinTypes.Contains name)
                           && not (Builtin.builtinFunctions.Contains name) then
                            idents.Add(name) |> ignore
            | _ -> ()
    idents |> Seq.toList

type Signature = {
    str: string
}
with
    static member Create(args: Decl list) = { str = String.concat "," [for ty, _ in args -> ty.name.ToString()] }

let private renList env fct li =
    let mutable env = env
    for i in li do
        env <- fct env i
    env

type private Namespace = VarFunStruct | FieldsOfAllStruct // we consider that all members share a common namespace.

// Environment for renamer
// This object is useful to separate the AST walking from the renaming strategy.
// Maybe we could use a single mutable object, instead of creating envs all the time.
// TODO: create a real class.
[<NoComparison; NoEquality>]
type private Env = {
    // Map from an old identifier name to the new one. Contains names of variables, functions and structs.
    identRenames: Map<string, string>
    // Map from an old identifier name to the new one. Contains names of members of all structs (but not "global" interface blocks members)
    memberRenames: Map<string, string>
    // Store function signatures for overloading. (newName, Map(Signature, oldName)). Not accessed as a map, but with linear search.
    funOverloads: Map<string, Map<Signature, string>>
    // List of names that are still available. Variables, functions and structs share the same name space.
    availableNames: string list
    availableFieldNames: string list

    exportedNames: ExportedName list ref

    // Whether multiple functions can have the same name (but different signature).
    allowOverloading: bool
    // Function that decides a name (and returns the modified Env).
    newName: Namespace -> Env -> Ident -> Env
    // Function called when we enter a scope, to support name reuse via shadowing
    onEnterScope: Env -> Stmt -> Env
}
with
    static member Create(availableNames, availableFieldNames, allowOverloading, newName, onEnterScope) = {
        identRenames = Map.empty
        memberRenames = Map.empty
        funOverloads = Map.empty
        availableNames = availableNames
        availableFieldNames = availableFieldNames
        exportedNames = ref []
        allowOverloading = allowOverloading
        newName = newName
        onEnterScope = onEnterScope
    }

    // Renames the identifier and move its new name from availableNames to identRenames.
    member this.AddRenaming(ns: Namespace, id: Ident, newName) =
        match ns with
        | VarFunStruct ->
            let prevName = id.Name
            let names = this.availableNames |> List.except [newName]
            id.Rename(newName)
            {this with identRenames = this.identRenames.Add(prevName, newName); availableNames = names}
        | FieldsOfAllStruct ->
            let prevName = id.Name
            let names = this.availableFieldNames |> List.except [newName]
            id.Rename(newName)
            {this with memberRenames = this.memberRenames.Add(prevName, newName); availableFieldNames = names}

    // Decide the identifier won't be renamed, and mark its name as used.
    member this.DontRename(id: Ident) = this.AddRenaming(VarFunStruct, id, id.Name)
    member this.DontRenameList(names: string seq) =
        let mutable env = this
        for name in names do env <- env.DontRename(Ident name)
        env

    member this.Update(identRenames, funOverloads, availableNames) =
        {this with identRenames = identRenames; funOverloads = funOverloads; availableNames = availableNames}

type private DeclarationContext =
    | TopLevelDeclaration
    | LocalDeclaration
    | Field of StructOrInterfaceBlock * hasInstanceName: bool
    | FunctionArgument of FunctionType

// This visitor has three jobs:
//  * for every identifier declaration, give it a name (stored in Env) by calling Env.newName or DontRename
//  * for every identifier use, assign to it the stored name by calling Ident.Rename
//  * handle function names differently: use function overloading in the output, for better compression
// This happens in two steps:
//  * first pass on all top level declarations
//  * second pass on function bodies, with reuse of unused names via shadowing (with onEnterScope)
type private RenamerVisitor(options: Options.Options) =

    let export env prefix (id: Ident) =
        if not id.IsUniqueId then
            env.exportedNames.Value <- {prefix = prefix; name = id.OldName; newName = id.Name} :: env.exportedNames.Value

    let rec renExpr (env: Env) expr =
        let mapper _ = function
            | Var v ->
                match env.identRenames.TryFind(v.Name) with
                | Some name -> v.Rename(name); Var v
                | None -> Var v // don't rename things we didn't see a declaration for. (builtins...)
            | Dot (_, field) as e when not (Builtin.isFieldSwizzle field.Name) ->
                match env.memberRenames.TryFind(field.Name) with
                | Some name -> field.Rename(name); e
                | None -> e
            | e -> e
        options.visitor(mapper).iterExpr expr

    let renNamedStruct (env: Env) (structName: Ident) =
        // top level struct declaration, e.g. `struct foo { int a; float b; }`
        if options.noRenamingList |> List.contains structName.Name then
            env.DontRename structName
        else
            let env = env.newName VarFunStruct env structName
            env

    let rec renDecl (context: DeclarationContext) (envForType: Env option) env (ty:Type, vars) =
        let renDeclElt (env: Env) (decl: DeclElt) =
            // Rename expressions in init and size
            Option.iter (renExpr env) decl.init
            List.iter (renExpr env) decl.sizes

            // Rename variable type
            let env: Env =
                match envForType with
                | Some envForType -> // This is when renaming the type of function args or decl in ForD.
                    renType envForType ty |> ignore // use the outer env for the type
                    env // then, keep using the inner env
                | None -> renType env ty

            // Rename declared variable
            let processExternal() =
                if options.preserveExternals then
                    env.DontRename decl.name
                else
                    match env.identRenames.TryFind(decl.name.Name) with
                    | None -> // first time we see this external: pick a new name, export it
                        let env = env.newName VarFunStruct env decl.name
                        export env ExportPrefix.Variable decl.name
                        env
                    | Some name -> // external already declared in another file: rename consistently
                        decl.name.Rename(name)
                        env

            if options.noRenamingList |> List.contains decl.name.Name then
                env.DontRename decl.name
            else
                match context with
                | TopLevelDeclaration when options.preserveAllGlobals ->
                    env.DontRename decl.name
                | TopLevelDeclaration when ty.IsExternal || options.hlsl ->
                    processExternal()
                | Field ({ blockType = InterfaceBlock _ }, hasInstanceName) ->
                    if hasInstanceName then
                        env.newName VarFunStruct env decl.name // we have no tests of this and it doesn't work
                    else
                        processExternal()
                | Field ({ blockType = Struct }, _) -> // named or anonymous struct, with instance or not
                    match env.memberRenames.TryFind(decl.name.Name) with
                    | None -> // first time we see this struct field: pick a new name
                        env.newName FieldsOfAllStruct env decl.name
                    | Some name -> // struct field already renamed in another struct: rename consistently
                        decl.name.Rename(name)
                        env
                | TopLevelDeclaration -> env.newName VarFunStruct env decl.name
                | FunctionArgument _ -> env.newName VarFunStruct env decl.name
                | LocalDeclaration -> env.newName VarFunStruct env decl.name

        renList env renDeclElt vars

    and renStructMember stru hasInstanceName env (structMember : StructMember) =
      match structMember with
      | MemberVariable decl -> renDecl (Field (stru, hasInstanceName)) None env decl
      // TODO: handle struct methods in a followup
      | _ -> env

    and renType (env: Env) (ty: Type) =
        match ty.name with
        | TypeName t ->
            match env.identRenames.TryFind(t.Name) with
            | Some name -> t.Rename(name) // the type name is a reference to a named struct being renamed
            | _ -> () // e.g. builtin type
            env
        | TypeBlock ({ blockType = Struct } as stru) ->
            // struct + variable declaration (top level or local, named or unnamed)
            // e.g. `struct Foo { int a; } s;` or `struct { int a; } s;`
            let env = match stru.name with
                      | Some structName -> renNamedStruct env structName
                      | _ -> env
            // This isn't actually recursive with renDecl, because "Embedded struct definitions are not allowed".
            renList env (renStructMember stru true) stru.members
        | TypeBlock { blockType = InterfaceBlock _ } ->
            failwith "Unsupported: interface block declaration not at top level"

    let rec renStmt env =
        let renOpt o = Option.iter (renExpr env) o
        function
        | Expr e -> renExpr env e; env
        | Decl d ->
            renDecl LocalDeclaration None env d
        | Block b ->
            renList env renStmt b |> ignore<Env>
            env
        | If(cond, th, el) ->
            renStmt (env.onEnterScope env th) th |> ignore<Env>
            Option.iter (fun el -> renStmt (env.onEnterScope env el) el |> ignore<Env>) el
            renExpr env cond
            env
        | ForD(init, cond, inc, body) as stmt ->
            let innerEnv = env.onEnterScope env stmt // In the for scope, we use an env that allows shadowing unused outer decls.
            let envForType = Some env // Use the outer env to rename the init variable's type! In the inner env the type name might have been removed.
            let innerEnv = renDecl LocalDeclaration envForType innerEnv init // Use the inner env to rename the init variable.
            renStmt innerEnv body |> ignore<Env>
            Option.iter (renExpr innerEnv) cond
            Option.iter (renExpr innerEnv) inc
            if options.hlsl then innerEnv
            else env
        | ForE(init, cond, inc, body) as stmt ->
            let innerEnv = env.onEnterScope env stmt
            renOpt init
            renOpt cond
            renOpt inc
            renStmt innerEnv body |> ignore<Env>
            env
        | While(cond, body) as stmt ->
            let innerEnv = env.onEnterScope env stmt
            renExpr innerEnv cond
            renStmt innerEnv body |> ignore<Env>
            env
        | DoWhile(cond, body) as stmt ->
            let innerEnv = env.onEnterScope env stmt
            renExpr innerEnv cond
            renStmt innerEnv body |> ignore<Env>
            env
        | Jump(_, e) -> renOpt e; env
        | Verbatim _ | Directive _ -> env
        | Switch(e, cl) ->
            let renLabel = function
                | Case e -> renExpr env e
                | Default -> ()
            let renCase env (l, sl) =
                renLabel l
                renList env renStmt sl
            renExpr env e
            renList env renCase cl |> ignore<Env>
            env

    let renFunctionWithOverloading env (signature: Signature) (id: Ident) =
        // we're looking for a function name, already used before,
        // but not with the same signature, and which is not in options.noRenamingList.
        let isFunctionNameAvailableForThisSignature(x: KeyValuePair<string, Map<Signature,string>>) =
            not (x.Value.ContainsKey signature || List.contains x.Key options.noRenamingList)
        match env.funOverloads |> Seq.tryFind isFunctionNameAvailableForThisSignature with
        | Some res when env.allowOverloading ->
            // overload an existing function name used with a different signature
            let newName, overloads = res.Key, res.Value
            let funOverloads = env.funOverloads.Add (newName, overloads.Add(signature, id.Name))
            let env = env.Update(env.identRenames.Add(id.Name, newName), funOverloads, env.availableNames)
            id.Rename(newName)
            env
        | _ ->
            // find a new function name
            let prevName = id.Name
            let env = env.newName VarFunStruct env id
            let funOverloads = env.funOverloads.Add (id.Name, Map.empty.Add(signature, prevName))
            let env = env.Update(env.identRenames, funOverloads, env.availableNames)
            env

    let renFunction env (f: FunctionType) =
        if (f.isExternal(options) && options.preserveExternals) || options.preserveAllGlobals then
            env
        elif List.contains f.fName.Name options.noRenamingList then
            env
        else
            match env.identRenames.TryFind(f.fName.Name) with
            | Some name ->
                f.fName.Rename(name) // bug, may cause conflicts
                env
            | None ->
                let newEnv = renFunctionWithOverloading env (Signature.Create f.args) f.fName
                if f.isExternal(options) then export env ExportPrefix.HlslFunction f.fName
                newEnv

    member _.RenTopLevelName env = function
        | TLDecl d -> renDecl TopLevelDeclaration None env d
        | Function(fct, _) -> renFunction env fct
        | TypeDecl ({ blockType = InterfaceBlock _ } as interfaceBlock) ->
            // interface block without an instance name: the members are treated as external global variables
            // e.g. `uniform foo { int a; float b; }`
            renList env (renStructMember interfaceBlock false) interfaceBlock.members
        | TypeDecl ({ blockType = Struct; name = Some structName } as namedStruct) ->
            let env = renNamedStruct env structName
            let env = renList env (renStructMember namedStruct false) namedStruct.members
            env
        | TypeDecl { blockType = Struct; name = None } -> // e.g. `struct {int A;};`
            // TIL Declaring an anonymous struct that doesn't declare a variable is legal and does nothing.
            env
        | _ -> env

    member _.RenTopLevelBody env = function
        | Function(fct, body) ->
            // Use the top level env to rename the return type.
            let env = renType env fct.retType
            // In the function body, we use an env that allows shadowing unused outer decls.
            let envForBody = env.onEnterScope env body

            // Collect type names used in the function arguments so they can't be
            // shadowed by argument renaming. Without this, a struct type like `x`
            // used in `inout x param` could be reused as a parameter name in the
            // same signature, causing GLSL TYPE_NAME vs IDENTIFIER conflicts.
            let argTypeNames = [
                for (ty, _) in fct.args do
                    match ty.name with
                    | TypeName id -> yield id.Name
                    | _ -> ()
            ]
            let envForBody =
                if argTypeNames.IsEmpty then envForBody
                else
                    // Resolve type names through the OUTER env's identRenames
                    // (envForBody may have removed unused mappings via shadowVariables)
                    let resolvedNames = argTypeNames |> List.choose (fun n ->
                        match env.identRenames.TryFind n with
                        | Some resolved -> Some resolved
                        | None -> Some n)
                    // Remove these names from availableNames to prevent reuse
                    let protectedSet = Set.ofList resolvedNames
                    let filteredAvailable = envForBody.availableNames |> List.filter (fun n -> not (protectedSet.Contains n))
                    envForBody.Update(envForBody.identRenames, envForBody.funOverloads, filteredAvailable)

            // Use the function body's env to rename arguments (they can shadow unused top level names).
            let envForType = Some env // Use the top level env to rename the argument types! (In the body env the type names might have been removed.)
            let envForBody = renList envForBody (renDecl (FunctionArgument fct) envForType) fct.args

            // Use the function body's env to rename in the body.
            renStmt envForBody body |> ignore<Env>
        | _ -> ()


(* Contextual renaming *)
type private RenamerImpl(options: Options.Options) =

    let computeContextTable text =
        let contextTable = Dictionary<(char*char), int>()
        for prev, next in Seq.pairwise text do
            contextTable[(prev, next)] <- match contextTable.TryGetValue((prev, next)) with _, n -> n + 1
        contextTable

    // /!\ This function is a performance bottleneck.
    let chooseIdent (contextTable: Dictionary<(char*char), int>) ident candidates =
        let allChars = [char 32 .. char 127] // printable chars
        let prevs = allChars |> Seq.choose (fun c ->
            match contextTable.TryGetValue((c, ident)) with
            | true, occ -> Some (c, occ)
            | false, _ -> None
        )
        let nexts = allChars |> Seq.choose (fun c ->
            match contextTable.TryGetValue((ident, c)) with
            | true, occ -> Some (c, occ)
            | false, _-> None
        )

        let mutable best = -10000, ""
        // For performance, consider at most 26 candidates.
        for word: string in candidates |> Seq.take 26 do
            let firstLetter = word[0]
            let lastLetter = word[word.Length - 1]
            let mutable score = 0

            for c, _ in prevs do // more frequent adjacency with previous character scores better
                match contextTable.TryGetValue((c, firstLetter)) with
                | false, _ -> ()
                | true, occ -> score <- score + occ

            for c, _ in nexts do // more frequent adjacency with following character scores better
                match contextTable.TryGetValue((lastLetter, c)) with
                | false, _ -> ()
                | true, occ -> score <- score + occ

            if word.Length > 1 then // also use adjacency between the 2 letters of an identifier
                score <- score - 1000 // avoid long names if there are 1-letter names available
                match contextTable.TryGetValue((firstLetter, lastLetter)) with
                | false, _ -> ()
                | true, occ -> score <- score + occ

            if score > fst best then best <- score, word
            // If the score is equal, consistently pick the same string, to get a more deterministic behavior.
            elif score = fst best && word < snd best then best <- score, word

        let best = snd best
        assert (best.Length > 0)
        let firstLetter = best[0]
        let lastLetter = best[best.Length - 1]

        // Update the context table. Due to this side-effect, variables in two identical functions
        // may get different names. Compression tests using Crinkler show that (on average) it's
        // still worth updating the tables. Results might differ with kkrunchy, more testing
        // will be useful.
        for c in allChars do
            match contextTable.TryGetValue((c, ident)), contextTable.TryGetValue((c, firstLetter)) with
            | (false, _), _ -> ()
            | (true, n1), (false, _) -> contextTable[(c, firstLetter)] <- n1
            | (true, n1), (true, n2) -> contextTable[(c, firstLetter)] <- n1 + n2
            match contextTable.TryGetValue((ident, c)), contextTable.TryGetValue((lastLetter, c)) with
            | (false, _), _ -> ()
            | (true, n1), (false, _) -> contextTable[(lastLetter, c)] <- n1
            | (true, n1), (true, n2) -> contextTable[(lastLetter, c)] <- n1 + n2

        best


                                    (* ** Renamer ** *)

    let newUniqueId (numberOfUsedIdents: int ref) (ns: Namespace) (env: Env) (id: Ident) =
        numberOfUsedIdents.Value <- numberOfUsedIdents.Value + 1
        let newName = sprintf "%04d" numberOfUsedIdents.Value
        env.AddRenaming(ns, id, newName)

    // A renaming strategy that considers how a variable is used. It optimizes the frequency of
    // adjacent characters, which can make the output more compression-friendly. This is best
    // suited when minifying a single file.
    let optimizeContext contextTable (ns: Namespace) env (id: Ident) =
        match ns with
        | VarFunStruct ->
            let cid = char (1000 + int id.Name)
            let newName = chooseIdent contextTable cid env.availableNames
            env.AddRenaming(ns, id, newName)
        | FieldsOfAllStruct ->
            let newName = env.availableFieldNames.Head
            env.AddRenaming(ns, id, newName)

    // A renaming strategy that always picks the first available name. This optimizes the
    // frequency of a few variables. It also ensures that two identical functions will use the
    // same names for local variables, which can be very important in some multifile scenarios.
    let optimizeNameFrequency (ns: Namespace) (env: Env) (id: Ident) =
        let newName = env.availableNames.Head
        env.AddRenaming(ns, id, newName)

    // A renaming strategy that's bijective: if (and only if) two variables had the same old name,
    // they will get the same new name.
    // This leads to a slightly longer output (because lots of names are created, most of them
    // have two chars). However, this preserves similarities from the input code, so that can be
    // compression-friendly.
    let bijectiveRenaming (ns: Namespace) (allNames: string list) =
        let mutable allNames = allNames
        let d = Dictionary<string, string>()
        fun (env: Env) (id: Ident) ->
            match d.TryGetValue(id.OldName) with
            | true, name ->
                env.AddRenaming(ns, id, name)
            | false, _ ->
                let newName = allNames.Head
                allNames <- allNames.Tail
                d[id.OldName] <- newName
                env.AddRenaming(ns, id, newName)

    // Renaming safe across multiple files (e.g. uniform/in/out variables are
    // renamed in a consistent way) that tries to optimize based on the context
    // and variable reuse.
    let multiFileRenaming contextTable (exportRenames: IDictionary<string, string>) (ns: Namespace) (env: Env) (id: Ident) =
        match exportRenames.TryGetValue(id.Name) with
            | true, newName -> env.AddRenaming(ns, id, newName)
            | false, _ -> optimizeContext contextTable ns env id

    // Implements name reuse via shadowing. This is called when entering a new scope (function body, if, for, while).
    // It marks already assigned names as available again when they are not used inside the scope,
    // so that the names can be reused and shadow the outer names, leading to better compression and shorter names.
    // For example, this lets local variables shadow global variables when they are not used in the function.
    let shadowVariables (env: Env) block =
        // Find all the already assigned identifiers in identRenames that are used in the block.
        // They should be preserved in the renaming environment.
        let usedIdents = Analyzer(options).identUsesInStmt (IdentKind.Var ||| IdentKind.Type) block
        let usedNames = [for ident in usedIdents -> ident.Name]
        let stillUsedSet =
            usedNames |> Seq.map (
                fun name -> match (env.identRenames.TryFind name) with
                            | Some n ->
                                // This name is a renamable identifier (that was renamed to numbers by the first phase)
                                // that already has an associated identRename from an outer scope. It is a use that prevents shadowing!
                                n
                            | None ->
                                // This name might be a renamable identifier (that was renamed to numbers by the first phase)
                                // that has no associated identRename yet, maybe because its declaration is inside the block.
                                // Or it might be a non-renamable identifiers (that is external, or in no-renaming-list,
                                // or a built-in function or type constructor).
                                // Or it might be insidiously an identifier that is already renamed because it is instance-shared
                                // between AST locations as a result of multi-use-site inlining. And that is a use that prevents shadowing!
                                name
                      ) |> set
        let identRenames, reusable = env.identRenames |> Map.partition (fun _ id -> stillUsedSet.Contains id)
        let reusable = [for i in reusable -> i.Value]
                        |> List.filter (fun x -> not (List.contains x options.noRenamingList))
        let allAvailable = reusable @ env.availableNames |> List.distinct
        env.Update(identRenames, env.funOverloads, allAvailable)

    // Compute list of variables names, based on frequency
    let computeListOfNames text =
        let charCounts = Seq.countBy id text |> dict
        let count c = match charCounts.TryGetValue(c) with _, res -> res
        let letters = ['a'..'z'] @ ['A'..'Z'] @ ['_']
        [
            // First, use most frequent letters
            yield! letters |> List.sortBy count |> List.rev |> List.map string

            // Then, generate identifiers with 2 letters
            for c1 in letters do
                for c2 in letters do
                    yield c1.ToString() + c2.ToString()
        ]

    let renameAsts shaders env =
        let mutable env = env
        for shader in shaders do
            // Rename top-level and body at the same time (because the body
            // needs the environment matching the top-level).
            env <- renList env (RenamerVisitor(options).RenTopLevelName) shader.code
            List.iter (RenamerVisitor(options).RenTopLevelBody env) shader.code

        env.exportedNames.Value

    let assignUniqueIds shaders =
        let numberOfUsedIdents = ref 0
        let mutable env = Env.Create([], [], false, newUniqueId numberOfUsedIdents, fun env _ -> env)
        renameAsts shaders env

    // --- Directive body fixup: propagate identifier renames into #define bodies ---

    // Regex that matches either ".identifier" (field access) or standalone "identifier".
    // Negative lookbehind (?<![0-9]) prevents matching the 'e' in "1e-3" as an identifier.
    let tokenRe = Regex(@"\.([A-Za-z_]\w*)|(?<![0-9])([A-Za-z_]\w*)", RegexOptions.Compiled)

    /// Walk all Ident objectsin the AST and collect old→new rename pairs,
    /// separated into identRenames (variables/functions/structs/types) and
    /// memberRenames (struct fields accessed via dot).
    /// When the same OldName maps to different NewNames across scopes,
    /// that entry is removed (ambiguous, not safe to rename in macros).
    let collectRenames (shaders: Shader[]) =
        let identRenames = Dictionary<string, string>()
        let identConflicts = HashSet<string>()
        let memberRenames = Dictionary<string, string>()
        let memberConflicts = HashSet<string>()
        let addIdent (id: Ident) =
            if not (identConflicts.Contains id.OldName) then
                match identRenames.TryGetValue(id.OldName) with
                | true, existing when existing <> id.Name ->
                    // Same old name maps to different new names — ambiguous, skip
                    identRenames.Remove(id.OldName) |> ignore
                    identConflicts.Add(id.OldName) |> ignore
                | true, _ -> () // same mapping, no conflict
                | false, _ ->
                    // Record the mapping (even identity ones, to detect future conflicts)
                    identRenames.[id.OldName] <- id.Name
        let addMember (id: Ident) =
            if not (memberConflicts.Contains id.OldName) then
                match memberRenames.TryGetValue(id.OldName) with
                | true, existing when existing <> id.Name ->
                    memberRenames.Remove(id.OldName) |> ignore
                    memberConflicts.Add(id.OldName) |> ignore
                | true, _ -> ()
                | false, _ ->
                    memberRenames.[id.OldName] <- id.Name
        let rec visitExpr = function
            | Int _ | Float _ | VerbatimExp _ -> ()
            | Var id -> addIdent id
            | Op _ -> ()
            | FunCall(e, args) -> visitExpr e; List.iter visitExpr args
            | Subscript(e, idx) -> visitExpr e; Option.iter visitExpr idx
            | Dot(e, field) -> visitExpr e; addMember field
            | Cast(id, e) -> addIdent id; visitExpr e
            | VectorExp el -> List.iter visitExpr el
        let rec visitStmt = function
            | Block sl -> List.iter visitStmt sl
            | Decl(ty, vars) ->
                visitTypeSpec ty.name
                for v in vars do
                    addIdent v.name
                    Option.iter visitExpr v.init
                    List.iter visitExpr v.sizes
            | Expr e -> visitExpr e
            | If(cond, th, el) ->
                visitExpr cond; visitStmt th; Option.iter visitStmt el
            | ForD(d, cond, inc, body) ->
                let ty, vars = d
                visitTypeSpec ty.name
                for v in vars do addIdent v.name; Option.iter visitExpr v.init; List.iter visitExpr v.sizes
                Option.iter visitExpr cond; Option.iter visitExpr inc; visitStmt body
            | ForE(init, cond, inc, body) ->
                Option.iter visitExpr init; Option.iter visitExpr cond
                Option.iter visitExpr inc; visitStmt body
            | While(cond, body) | DoWhile(cond, body) -> visitExpr cond; visitStmt body
            | Jump(_, e) -> Option.iter visitExpr e
            | Verbatim _ | Directive _ -> ()
            | Switch(e, cases) ->
                visitExpr e
                for (label, sl) in cases do
                    match label with Case ce -> visitExpr ce | Default -> ()
                    List.iter visitStmt sl
        and visitTypeSpec = function
            | TypeName id -> addIdent id
            | TypeBlock stru ->
                Option.iter addIdent stru.name
                for m in stru.members do
                    match m with
                    | MemberVariable(ty, vars) ->
                        visitTypeSpec ty.name
                        for v in vars do addMember v.name
                    | Method(ft, body) -> addIdent ft.fName; visitStmt body
        let visitTopLevel = function
            | Function(ft, body) ->
                addIdent ft.fName
                visitTypeSpec ft.retType.name
                for (ty, vars) in ft.args do visitTypeSpec ty.name; for v in vars do addIdent v.name
                visitStmt body
            | TLDecl(ty, vars) ->
                visitTypeSpec ty.name; for v in vars do addIdent v.name
            | TypeDecl stru ->
                Option.iter addIdent stru.name
                for m in stru.members do
                    match m with
                    | MemberVariable(ty, vars) ->
                        visitTypeSpec ty.name
                        for v in vars do addMember v.name
                    | Method(ft, body) -> addIdent ft.fName; visitStmt body
            | TLVerbatim _ | TLDirective _ | Precision _ -> ()
        for shader in shaders do
            List.iter visitTopLevel shader.code
        identRenames, memberRenames

    /// Extract macro parameter names from a #define value string.
    /// For "#define foo(x,y,z) body", the value is "(x,y,z) body".
    /// Returns (set of param names, body-start index in value).
    let parseMacroParams (value: string) =
        if value.Length > 0 && value.[0] = '(' then
            let closeParen = value.IndexOf(')')
            if closeParen > 0 then
                let paramStr = value.[1..closeParen-1]
                let paramNames = paramStr.Split(',') |> Array.map (fun s -> s.Trim()) |> Set.ofArray
                paramNames, closeParen + 1
            else Set.empty, 0
        else Set.empty, 0

    /// Apply rename maps to tokens in a string.
    /// ".identifier" patterns use memberRenames (field access, ignoring macroParams).
    /// Standalone identifiers use identRenames (excluding macroParams).
    let applyRenamesToText
            (identRenames: Dictionary<string, string>)
            (memberRenames: Dictionary<string, string>)
            (macroParams: Set<string>)
            (text: string) =
        tokenRe.Replace(text, fun m ->
            if m.Groups.[1].Success then
                // Dot-access: ".fieldName" — use memberRenames, ignore macroParams
                let fieldName = m.Groups.[1].Value
                match memberRenames.TryGetValue(fieldName) with
                | true, newName -> "." + newName
                | false, _ ->
                    // Field might also be in identRenames (e.g. same name used as both field and var)
                    match identRenames.TryGetValue(fieldName) with
                    | true, newName when not (macroParams.Contains fieldName) -> "." + newName
                    | _ -> m.Value
            else
                // Standalone identifier — use identRenames, skip macroParams
                let word = m.Groups.[2].Value
                if macroParams.Contains word then word
                else
                    match identRenames.TryGetValue(word) with
                    | true, newName -> newName
                    | false, _ -> word)

    /// Fix up all #define directive bodies in the shader code, applying renames.
    let fixupDirectives identRenames memberRenames (code: TopLevel list) =
        code |> List.map (fun tl ->
            match tl with
            | TLDirective(["#define"; name; value], loc) ->
                let macroParams, bodyStart = parseMacroParams value
                if bodyStart > 0 then
                    let paramPart = value.[..bodyStart-1]
                    let bodyPart = value.[bodyStart..]
                    let newBody = applyRenamesToText identRenames memberRenames macroParams bodyPart
                    TLDirective(["#define"; name; paramPart + newBody], loc)
                else
                    let newValue = applyRenamesToText identRenames memberRenames Set.empty value
                    TLDirective(["#define"; name; newValue], loc)
            | _ -> tl)

    /// Apply directive fixup to all shaders in-place by rebuilding their code lists.
    let fixupAllDirectives (shaders: Shader[]) =
        let identRenames, memberRenames = collectRenames shaders
        if identRenames.Count > 0 || memberRenames.Count > 0 then
            for i in 0 .. shaders.Length - 1 do
                shaders.[i] <- { shaders.[i] with code = fixupDirectives identRenames memberRenames shaders.[i].code }

    // --- End directive body fixup ---

    member _.rename shaders =
        // First we rename each identifier into a unique number, getting them out of the way
        // for analyzing the frequency of each letter in the shader.
        let exportedNames = assignUniqueIds shaders

        // TODO: combine from all shaders
        let forbiddenNames = (Seq.head shaders).forbiddenNames

        // Then, compute the ordered list of variable names to use.
        // Most frequent letters must be picked first because they will compress better.
        let text = [for shader in shaders -> Printer.print shader.code] |> String.concat "\0"
        let names = computeListOfNames text
                 |> List.filter (fun x -> not <| List.contains x forbiddenNames)
        let fieldNames = names

        // Rename each identifier again, this time into valid names, according to the list
        // and to a "context table" (frequencies of adjacent pairs of characters).
        let allowOverloading = not options.noOverloading
        let mutable env =
            if Array.length shaders > 1 then
                // Env.Create(names, true, bijectiveRenaming names, shadowVariables)
                let exportsRenames = Seq.zip [for export in exportedNames -> export.name] names |> dict
                let contextTable = computeContextTable text
                Env.Create(names, names, allowOverloading, multiFileRenaming contextTable exportsRenames, shadowVariables)
            else
                let contextTable = computeContextTable text
                Env.Create(names, fieldNames, allowOverloading, optimizeContext contextTable, shadowVariables)
        env <- env.DontRenameList options.noRenamingList
        env.exportedNames.Value <- exportedNames
        let exportedNames = renameAsts shaders env

        // Propagate renames into #define macro bodies by walking the AST
        fixupAllDirectives shaders

        exportedNames

let rename options (shaders: Shader[]) =
    // Freeze identifiers referenced in #define macro bodies to prevent
    // scope-dependent rename conflicts (macros are text-substitution).
    let macroBodyIdents = collectMacroBodyIdents shaders
    let options =
        if macroBodyIdents.IsEmpty then options
        else { options with Options.noRenamingList = options.noRenamingList @ macroBodyIdents }
    RenamerImpl(options).rename shaders
