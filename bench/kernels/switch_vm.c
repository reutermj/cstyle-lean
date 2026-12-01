//@ n=2000000
//@ desc=bytecode interpreter: switch over a local opcode array
static uint64_t run(uint64_t n) {
  uint8_t code[16] = {0, 1, 2, 0, 3, 1, 4, 2, 0, 5, 3, 1, 2, 4, 0, 5};
  uint64_t acc = 1;
  uint64_t reg = 3;
  for (uint64_t r = 0; r < n; r++) {
    for (uint32_t pc = 0; pc < 16; pc++) {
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
