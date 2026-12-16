//@ n=400000000
//@ desc=xorshift64 RNG with shifts and xor
static uint64_t run(uint64_t n) {
  uint64_t x = 88172645463325252ull;
  uint64_t acc = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    acc += x & 255;
  }
  return acc;
}
