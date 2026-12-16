//@ n=50000
//@ desc=uint8_t[1024] 32x32 cellular automaton (two buffers)
static uint64_t run(uint64_t n) {
  uint8_t g[1024] = {0};
  uint8_t h[1024] = {0};
  g[33] = 1;
  g[34] = 1;
  g[35] = 1;
  g[66] = 1;
  g[97] = 1;
  uint64_t alive = 0;
  for (uint64_t r = 0; r < n; r += 1) {
    for (uint32_t y = 1; y < 31; y += 1) {
      for (uint32_t x = 1; x < 31; x += 1) {
        uint32_t i = y * 32 + x;
        uint32_t c = (uint32_t)g[i - 33] + (uint32_t)g[i - 32] + (uint32_t)g[i - 31]
          + (uint32_t)g[i - 1] + (uint32_t)g[i + 1]
          + (uint32_t)g[i + 31] + (uint32_t)g[i + 32] + (uint32_t)g[i + 33];
        h[i] = (c == 3 || (c == 2 && g[i] != 0)) ? 1 : 0;
      }
    }
    for (uint32_t z = 0; z < 1024; z += 1) {
      g[z] = h[z];
    }
    alive += (uint64_t)g[(uint32_t)(r & 1023)];
  }
  return alive;
}
