//@ n=200000000
//@ desc=struct of two nested 8-byte structs
struct Vec {
  int32_t x;
  int32_t y;
};

struct Seg {
  struct Vec a;
  struct Vec b;
};

static int64_t len2(struct Seg s) {
  int64_t dx = (int64_t)(s.b.x - s.a.x);
  int64_t dy = (int64_t)(s.b.y - s.a.y);
  return dx * dx + dy * dy;
}

static uint64_t run(uint64_t n) {
  struct Seg s = { .a = { .x = 0, .y = 0 }, .b = { .x = 5, .y = 7 } };
  int64_t acc = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    s.a.x = (int32_t)(i & 1023);
    s.b.y += 1;
    s.b.y &= 4095;
    acc += len2(s);
  }
  return (uint64_t)acc;
}
