//@ n=2000000
//@ desc=local uint32_t[256] fill and prefix-sum
static uint64_t run(uint64_t n) {
  uint32_t a[256] = {0};
  uint64_t acc = 0;
  for (uint64_t r = 0; r < n; r += 1) {
    for (uint32_t i = 0; i < 256; i += 1) {
      a[i] = a[i] + i + (uint32_t)r;
    }
    acc += (uint64_t)a[(uint32_t)(r & 255)];
  }
  return acc;
}
