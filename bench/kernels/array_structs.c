//@ n=2000000
//@ desc=local array of 8-byte structs
struct Pt {
  int32_t x;
  int32_t y;
};

static uint64_t run(uint64_t n) {
  struct Pt pts[64];
  for (uint32_t z = 0; z < 64; z += 1) {
    pts[z].x = (int32_t)z;
    pts[z].y = -(int32_t)z;
  }
  int64_t acc = 0;
  for (uint64_t r = 0; r < n; r += 1) {
    for (uint32_t i = 0; i < 64; i += 1) {
      pts[i].x += pts[i].y & 7;
      pts[i].y ^= pts[i].x;
      acc += (int64_t)pts[i].x;
    }
  }
  return (uint64_t)acc;
}
