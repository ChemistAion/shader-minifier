// Test: struct type names must not be reused as parameter names.
// Without the fix, the renamer could rename both the struct type
// and an argument to the same short name, causing TYPE_NAME vs
// IDENTIFIER parse conflicts in GLSL.

struct MyStruct {
  float val;
  vec3 dir;
  float weight;
};

MyStruct globalHit;

uniform MyInterfaceBlock {
  MyStruct blockHit;
};

struct { MyStruct inner; } wrapped;

// Return type uses MyStruct — renamer must not give the same name to arg
MyStruct getHit() {
  return globalHit;
}

// Overload with MyStruct parameter
int getHit(MyStruct param) {
  return 1;
}

int doWork() {
  MyStruct local;
  local.val = 1.0;
  local.weight = local.val / 2.0;
  local = MyStruct(1.0, vec3(1), local.weight);

  struct { MyStruct inner; } anon;

  for (MyStruct loopVar; true; )
    break;

  for (struct { MyStruct inner; } loopStruct; true; )
    break;

  return int(local.dir.x + anon.inner.val + blockHit.weight);
}

// Overload with different sig
float getHit(vec4 input) {
  float tmp = input.x - 4.0;
  return input.w + tmp * tmp;
}

// Additional structs to pressure the name pool
struct Extra1 { int idx; int count; };
struct Extra2 { int idx; int code; int count; };

Extra1 ex1;
Extra2 ex2;

struct Extra3 { int idx; int count; } ex3;

void main() {
  ex1.idx = 1;
  ex1.count = 2;
  ex2.idx = 3;
  ex2.code = 4;
  ex2.count = 5;
}
