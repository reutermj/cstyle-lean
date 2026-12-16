//@ n=20000000
//@ desc=double division and comparison loop (Newton sqrt)
static double my_sqrt(double v) {
  double g = v * 0.5 + 0.5;
  for (int32_t k = 0; k < 6; k += 1) {
    g = 0.5 * (g + v / g);
  }
  return g;
}

static uint64_t run(uint64_t n) {
  double acc = 0.0;
  for (uint64_t i = 1; i <= n; i += 1) {
    acc += my_sqrt((double)i);
  }
  return (uint64_t)acc;
}
