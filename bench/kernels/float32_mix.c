//@ n=200000000
//@ desc=float (32-bit) arithmetic recurrence
static uint64_t run(uint64_t n) {
  float a = 0.5f;
  float b = 0.25f;
  float acc = 0.0f;
  for (uint64_t i = 0; i < n; i += 1) {
    float t = a * 0.999f + b * 0.001f;
    b = a;
    a = t + 0.0001f;
    acc += a;
  }
  return (uint64_t)acc;
}
