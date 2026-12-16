//@ n=400000000
//@ desc=8-byte struct of two int32 passed and returned by value
struct Point {
  int32_t x;
  int32_t y;
};

static struct Point add(struct Point a, struct Point b) {
  struct Point r = { a.x + b.x, a.y + b.y };
  return r;
}

static uint64_t run(uint64_t n) {
  struct Point p = {0, 0};
  struct Point d = {3, -2};
  uint64_t acc = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    p = add(p, d);
    p.x &= 0xffff;
    p.y &= 0xffff;
    acc += (uint64_t)(p.x ^ p.y);
  }
  return acc;
}
