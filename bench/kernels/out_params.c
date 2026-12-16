//@ n=200000000
//@ desc=function returning two results through pointer out-parameters
static void divmod10(uint32_t v, uint32_t *q, uint32_t *r) {
  *q = v / 10;
  *r = v % 10;
}

static uint64_t run(uint64_t n) {
  uint64_t acc = 0;
  uint32_t q = 0;
  uint32_t r = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    divmod10((uint32_t)i, &q, &r);
    acc += (uint64_t)(q ^ r);
  }
  return acc;
}
