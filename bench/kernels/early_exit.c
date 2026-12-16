//@ n=100000000
//@ desc=break, continue and early return inside loops
static uint32_t first_divisor(uint32_t v) {
  for (uint32_t d = 2; d < 64; d += 1) {
    if (v % d == 0) {
      return d;
    }
  }
  return 0;
}

static uint64_t run(uint64_t n) {
  uint64_t acc = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    uint32_t v = (uint32_t)i | 1;
    if ((v & 6) == 6) {
      continue;
    }
    acc += (uint64_t)first_divisor(v);
    if (acc > 0xffffffffffffull) {
      break;
    }
  }
  return acc;
}
