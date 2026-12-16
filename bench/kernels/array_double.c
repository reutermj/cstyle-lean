//@ n=2000000
//@ desc=local double[256] relaxation sweep
static uint64_t run(uint64_t n) {
  double a[256] = {0.0};
  a[0] = 1000.0;
  for (uint64_t r = 0; r < n; r += 1) {
    for (uint32_t i = 1; i < 255; i += 1) {
      a[i] = 0.5 * a[i] + 0.25 * (a[i - 1] + a[i + 1]);
    }
  }
  double acc = 0.0;
  for (uint32_t z = 0; z < 256; z += 1) {
    acc += a[z];
  }
  return (uint64_t)(acc * 1000.0);
}
