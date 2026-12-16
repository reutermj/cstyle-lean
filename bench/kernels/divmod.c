//@ n=200000000
//@ desc=unsigned and signed division and remainder by a variable
static uint64_t run(uint64_t n) {
  uint64_t acc = 0;
  uint32_t d = (uint32_t)(n & 7) + 3;
  int32_t sd = -(int32_t)d;
  for (uint64_t i = 0; i < n; i += 1) {
    uint32_t u = (uint32_t)i;
    int32_t s = (int32_t)(u & 65535) - 30000;
    acc += (uint64_t)(u / d) + (uint64_t)(u % d);
    acc += (uint64_t)(int64_t)(s / sd) + (uint64_t)(int64_t)(s % sd);
  }
  return acc;
}
