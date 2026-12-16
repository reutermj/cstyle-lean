//@ n=5000000
//@ desc=bytecode interpreter: switch over opcodes made at run time
static uint64_t run(uint64_t n) {
  uint8_t code[64] = {0};
  uint32_t seed = (uint32_t)n;
  for (uint32_t i = 0; i < 64; i += 1) {
    seed = seed * 1103515245 + 12345;
    code[i] = (uint8_t)((seed >> 16) % 6);
  }
  uint64_t acc = 1;
  uint64_t reg = 3;
  for (uint64_t r = 0; r < n; r += 1) {
    for (uint32_t pc = 0; pc < 64; pc += 1) {
      switch (code[pc]) {
        case 0:
          acc += reg;
          break;
        case 1:
          reg = reg * 3 + 1;
          break;
        case 2:
          acc ^= reg >> 2;
          break;
        case 3:
          reg -= acc & 15;
          break;
        case 4:
          acc = acc * 7;
          break;
        default:
          reg += 1;
          break;
      }
    }
  }
  return acc + reg;
}
