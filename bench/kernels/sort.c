//@ n=200000
//@ desc=insertion sort of a local uint32_t[64]
static uint64_t run(uint64_t n) {
  uint32_t a[64] = {0};
  uint32_t seed = 12345;
  uint64_t acc = 0;
  for (uint64_t r = 0; r < n; r += 1) {
    for (uint32_t z = 0; z < 64; z += 1) {
      seed = seed * 1103515245u + 12345u;
      a[z] = seed >> 16;
    }
    for (uint32_t i = 1; i < 64; i += 1) {
      uint32_t v = a[i];
      uint32_t j = i;
      while (j > 0 && a[j - 1] > v) {
        a[j] = a[j - 1];
        j -= 1;
      }
      a[j] = v;
    }
    acc += (uint64_t)a[(uint32_t)(r & 63)];
  }
  return acc;
}
