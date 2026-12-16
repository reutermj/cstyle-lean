//@ n=400000000
//@ desc=uint8 / int16 wrapping arithmetic
static uint64_t run(uint64_t n) {
  uint8_t a = 1;
  uint8_t b = 7;
  int16_t c = 3;
  uint64_t acc = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    a = (uint8_t)(a * 31 + b);
    b = (uint8_t)(b ^ (a >> 3));
    c = (int16_t)(c + (int16_t)a - 100);
    acc += (uint64_t)a + (uint64_t)(uint16_t)c;
  }
  return acc;
}
