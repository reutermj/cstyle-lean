//@ n=200000000
//@ desc=int to double and double to int conversions
static uint64_t run(uint64_t n) {
  uint64_t acc = 0;
  double scale = 0.37;
  for (uint64_t i = 0; i < n; i += 1) {
    double d = (double)i * scale;
    int32_t k = (int32_t)d;
    acc += (uint64_t)(k & 1023);
  }
  return acc;
}
