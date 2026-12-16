//@ n=200000000
//@ desc=bit-field struct read-modify-write
struct Header {
  uint32_t version : 4;
  uint32_t kind : 3;
  uint32_t urgent : 1;
  uint32_t length : 16;
  uint32_t seq : 8;
};

static uint64_t run(uint64_t n) {
  struct Header h = { 1, 2, 0, 100, 0 };
  uint64_t acc = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    h.seq += 1;
    h.length = (h.length + h.seq) & 0xffff;
    h.urgent = (h.seq & 1);
    h.kind = (h.kind + 1) & 7;
    acc += (uint64_t)h.length + (uint64_t)h.kind;
  }
  return acc;
}
