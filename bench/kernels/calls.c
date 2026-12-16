//@ n=400000000
//@ desc=small non-inline helper functions called in a loop
static uint64_t mix(uint64_t a, uint64_t b) {
  return (a ^ b) * 0x100000001b3ull;
}

static uint32_t clamp(uint32_t v, uint32_t lo, uint32_t hi) {
  if (v < lo) {
    return lo;
  }
  if (v > hi) {
    return hi;
  }
  return v;
}

static uint64_t run(uint64_t n) {
  uint64_t h = 0xcbf29ce484222325ull;
  for (uint64_t i = 0; i < n; i += 1) {
    h = mix(h, i);
    h += (uint64_t)clamp((uint32_t)h, 1000, 1000000);
  }
  return h;
}
