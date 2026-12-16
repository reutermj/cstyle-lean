//@ n=1000
//@ desc=LZ77 compression of 64 KB: hash of 3-byte prefixes, match at the last position, literal or match tokens
static uint32_t compress(const uint8_t src[], uint32_t len, uint8_t out[], uint32_t heads[]) {
  for (uint32_t i = 0; i < 4096; i += 1) {
    heads[i] = 0xffffffffu;
  }
  uint32_t ip = 0;
  uint32_t op = 0;
  while (ip + 3 <= len) {
    uint32_t key = ((uint32_t)src[ip] << 16) ^ ((uint32_t)src[ip + 1] << 8) ^ (uint32_t)src[ip + 2];
    uint32_t h = (key * 2654435761u) >> 20;
    uint32_t cand = heads[h];
    heads[h] = ip;
    uint32_t m = 0;
    if (cand != 0xffffffffu && ip - cand < 65536u) {
      while (ip + m < len && m < 255 && src[cand + m] == src[ip + m]) {
        m += 1;
      }
    }
    if (m >= 4) {
      out[op] = 1;
      out[op + 1] = (uint8_t)m;
      out[op + 2] = (uint8_t)((ip - cand) >> 8);
      out[op + 3] = (uint8_t)(ip - cand);
      op += 4;
      ip += m;
    } else {
      out[op] = 0;
      out[op + 1] = src[ip];
      op += 2;
      ip += 1;
    }
  }
  while (ip < len) {
    out[op] = 0;
    out[op + 1] = src[ip];
    op += 2;
    ip += 1;
  }
  return op;
}

static uint64_t run(uint64_t n) {
  uint8_t *src = malloc(sizeof(uint8_t) * 65536);
  uint8_t *out = malloc(sizeof(uint8_t) * 131080);
  uint32_t *heads = malloc(sizeof(uint32_t) * 4096);
  uint64_t acc = 0;
  for (uint64_t r = 0; r < n; r += 1) {
    uint32_t x = (uint32_t)r + 1u;
    for (uint32_t i = 0; i < 65536; i += 1) {
      x = x * 1103515245u + 12345u;
      uint32_t back = (x >> 16) % 64u;
      if (i > 64 && (x >> 8) % 4u != 0) {
        src[i] = src[i - 1 - back];
      } else {
        src[i] = (uint8_t)(97u + (x >> 20) % 26u);
      }
    }
    uint32_t op = compress(src, 65536, out, heads);
    acc += (uint64_t)op + (uint64_t)out[op / 2];
  }
  return acc;
}
