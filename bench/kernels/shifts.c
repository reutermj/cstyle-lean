//@ n=400000000
//@ desc=variable shifts and rotates
static uint64_t run(uint64_t n) {
  uint64_t x = 0x9e3779b97f4a7c15ull;
  uint64_t acc = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    uint64_t s = i & 63;
    x = (x << s) | (x >> ((64 - s) & 63));
    x += i;
    acc ^= x;
  }
  return acc;
}
