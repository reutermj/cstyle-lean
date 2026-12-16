//@ n=50000000
//@ desc=char array: strlen and character counting
static uint32_t count(char c, char s[]) {
  uint32_t k = 0;
  for (size_t i = 0; i < strlen(s); i += 1) {
    if (s[i] == c) {
      k += 1;
    }
  }
  return k;
}

static uint64_t run(uint64_t n) {
  char s[] = "the quick brown fox jumps over the lazy dog";
  uint64_t acc = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    s[0] = (char)(97 + (int32_t)(i % 26));
    uint32_t c1 = count('o', s);
    uint32_t c2 = count(s[0], s);
    acc += (uint64_t)c1 + (uint64_t)c2;
  }
  return acc;
}
