//@ n=400000000
//@ desc=uint64 arithmetic loop, no memory
static uint64_t run(uint64_t n) {
  uint64_t acc = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    acc += (i * i) ^ (i >> 3);
  }
  return acc;
}
