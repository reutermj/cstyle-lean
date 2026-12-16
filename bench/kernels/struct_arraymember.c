//@ n=50000000
//@ desc=struct with a uint32_t[8] array member (hash state)
struct State {
  uint32_t h[8];
  uint32_t count;
};

static uint64_t run(uint64_t n) {
  struct State s = { .count = 0 };
  for (uint32_t z = 0; z < 8; z += 1) {
    s.h[z] = z + 1;
  }
  for (uint64_t i = 0; i < n; i += 1) {
    uint32_t j = (uint32_t)(i & 7);
    s.h[j] = (s.h[j] ^ (uint32_t)i) * 16777619u;
    s.h[(j + 1) & 7] += s.h[j] >> 5;
    s.count += 1;
  }
  uint64_t acc = (uint64_t)s.count;
  for (uint32_t k = 0; k < 8; k += 1) {
    acc += (uint64_t)s.h[k];
  }
  return acc;
}
