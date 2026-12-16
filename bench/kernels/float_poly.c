//@ n=200000000
//@ desc=double Horner polynomial
static uint64_t run(uint64_t n) {
  double acc = 0.0;
  double x = 0.0;
  double dx = 1.0 / (double)n;
  for (uint64_t i = 0; i < n; i += 1) {
    acc += ((((0.5 * x + 1.5) * x - 2.0) * x + 0.25) * x - 1.0);
    x += dx;
  }
  return (uint64_t)(-acc);
}
