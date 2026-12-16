//@ n=3000000
//@ desc=uint32 nested loops with data-dependent branches
static uint64_t run(uint64_t n) {
  uint64_t total = 0;
  for (uint32_t s = 1; (uint64_t)s < n; s += 1) {
    uint64_t x = (uint64_t)s;
    while (x != 1) {
      if ((x & 1) != 0) {
        x = 3 * x + 1;
      } else {
        x = x >> 1;
      }
      total += 1;
    }
  }
  return total;
}
