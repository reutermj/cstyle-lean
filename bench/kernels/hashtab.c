//@ n=5000
//@ desc=chained hash table of 256 buckets: count 2000 keys, then sum the counts
typedef struct Entry {
  uint64_t key;
  uint64_t count;
  struct Entry *next;
} Entry;

static bool bump(Entry *e, uint64_t k) {
  if (e == NULL) return false;
  if (e->key == k) {
    e->count += 1;
    return true;
  }
  return bump(e->next, k);
}

static uint64_t chain_sum(const Entry *e) {
  uint64_t s = 0;
  const Entry *p = e;
  while (p != NULL) {
    s += p->count * (p->key & 7);
    p = p->next;
  }
  return s;
}

static uint64_t run(uint64_t n) {
  uint64_t acc = 0;
  for (uint64_t r = 0; r < n; r += 1) {
    Entry *buckets[256];
    for (uint32_t b = 0; b < 256; b += 1) {
      buckets[b] = NULL;
    }
    uint64_t x = r;
    for (uint32_t i = 0; i < 2000; i += 1) {
      x = x * 6364136223846793005 + 1442695040888963407;
      uint64_t k = x >> 54;
      uint32_t h = (uint32_t)((k * 2654435761) & 255);
      if (!bump(buckets[h], k)) {
        Entry *e = malloc(sizeof(Entry));
        e->key = k;
        e->count = 1;
        e->next = buckets[h];
        buckets[h] = e;
      }
    }
    for (uint32_t c = 0; c < 256; c += 1) {
      acc += chain_sum(buckets[c]);
    }
  }
  return acc;
}
