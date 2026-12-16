//@ n=2000000
//@ desc=local uint64_t[256] fill and accumulate
static uint64_t run(uint64_t n) {
  uint64_t a[256] = {0};
  uint64_t acc = 0;
  for (uint64_t r = 0; r < n; r += 1) {
    for (uint32_t i = 0; i < 256; i += 1) {
      a[i] = a[i] * 3 + (uint64_t)i + r;
    }
    acc += a[(uint32_t)(r & 255)];
  }
  return acc;
}
