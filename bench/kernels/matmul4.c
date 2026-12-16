//@ n=10000000
//@ desc=4x4 double matrix multiply on local arrays
static uint64_t run(uint64_t n) {
  double m[16] = {0.0};
  double t[16] = {0.0};
  double r[16] = {0.0};
  for (uint32_t z = 0; z < 16; z += 1) {
    m[z] = (double)(z % 5) * 0.1;
    r[z] = (z % 5) == 0 ? 1.0 : 0.0;
  }
  for (uint64_t k = 0; k < n; k += 1) {
    for (uint32_t i = 0; i < 4; i += 1) {
      for (uint32_t j = 0; j < 4; j += 1) {
        double s = 0.0;
        for (uint32_t l = 0; l < 4; l += 1) {
          s += r[i * 4 + l] * m[l * 4 + j];
        }
        t[i * 4 + j] = s;
      }
    }
    for (uint32_t q = 0; q < 16; q += 1) {
      r[q] = t[q] * 0.5 + 0.1;
    }
  }
  double acc = 0.0;
  for (uint32_t w = 0; w < 16; w += 1) {
    acc += r[w];
  }
  return (uint64_t)(acc * 1000000.0);
}
