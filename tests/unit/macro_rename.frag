// Test: #define macros that reference struct fields must survive renaming.
// The macro body contains struct field accesses (.pos, .dist, .mat, .objId)
// that must be updated when the renamer changes field names.
// Also tests that macro *parameters* (p,d,m) are NOT confused with global names.

#define SET_HIT(p,d,m) {hit.pos=p;hit.dist=d;hit.mat=m;hit.objId=id;}

struct Hit {
  vec3 pos;
  float dist;
  int mat;
  int objId;
};

void testScene(inout Hit hit, vec3 coord, int id)
{
  float dist = length(coord) - 1.0;
  if (dist < hit.dist)
    SET_HIT(coord, dist, 1);
}

void main() {}

