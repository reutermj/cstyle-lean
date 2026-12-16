//@ n=200000000
//@ desc=union float/uint32 type punning (fast inverse sqrt)
union Bits {
  float f;
  uint32_t u;
};

static float rsqrt(float x) {
  union Bits b = {x};
  b.u = 0x5f3759dfu - (b.u >> 1);
  float y = b.f;
  return y * (1.5f - 0.5f * x * y * y);
}

static uint64_t run(uint64_t n) {
  float acc = 0.0f;
  for (uint64_t i = 1; i <= n; i += 1) {
    acc += rsqrt((float)(i & 65535) + 1.0f);
  }
  return (uint64_t)acc;
}
