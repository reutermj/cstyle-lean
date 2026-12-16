//@ n=20000000
//@ desc=helper that writes a uint32_t[] parameter, called in a loop
static void bump(uint32_t a[], uint32_t len, uint32_t k) {
  for (uint32_t i = 0; i < len; i += 1) {
    a[i] += k ^ i;
  }
}

static uint64_t run(uint64_t n) {
  uint32_t a[128] = {0};
  uint64_t acc = 0;
  for (uint64_t r = 0; r < n; r += 1) {
    bump(a, 128, (uint32_t)r);
    acc += (uint64_t)a[(uint32_t)(r & 127)];
  }
  return acc;
}
