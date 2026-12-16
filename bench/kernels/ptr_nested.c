//@ n=300000000
//@ desc=a struct pointer passed on to a helper taking a pointer to one of its members
typedef struct {
  uint64_t sum;
  uint64_t sq;
  uint32_t count;
  uint32_t max;
} Stats;

static void bump_max(uint32_t *m, uint32_t v) {
  if (v > *m) {
    *m = v;
  }
}

static void record(Stats *s, uint32_t v) {
  s->sum += (uint64_t)v;
  s->sq += (uint64_t)v * (uint64_t)v;
  s->count += 1;
  bump_max(&s->max, v);
}

static uint64_t run(uint64_t n) {
  Stats st = {0};
  uint32_t x = 1;
  for (uint64_t i = 0; i < n; i += 1) {
    x = x * 1664525 + 1013904223;
    record(&st, x >> 16);
  }
  return st.sum ^ st.sq ^ (uint64_t)st.count ^ (uint64_t)st.max;
}
