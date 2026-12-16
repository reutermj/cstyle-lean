//@ n=400000000
//@ desc=bool locals and short-circuit conditions
static uint64_t run(uint64_t n) {
  uint64_t acc = 0;
  bool flip = false;
  for (uint64_t i = 0; i < n; i += 1) {
    bool even = (i & 1) == 0;
    bool big = i > n / 2;
    if ((even && !big) || (flip && (i % 3) == 0)) {
      acc += i;
    }
    flip = !flip;
  }
  return acc;
}
