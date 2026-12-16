//@ n=3000
//@ desc=word frequencies: generate text, count its words in a chained hash table, sort the counts
typedef struct Entry {
  char word[16];
  uint32_t len;
  uint32_t count;
  struct Entry *next;
} Entry;

static uint32_t hash_word(const char text[], uint32_t start, uint32_t len) {
  uint32_t h = 2166136261u;
  for (uint32_t k = 0; k < len; k += 1) {
    h = (h ^ (uint32_t)(uint8_t)text[start + k]) * 16777619u;
  }
  return h;
}

static bool same(const Entry *e, const char text[], uint32_t start, uint32_t len) {
  if (e->len != len) return false;
  for (uint32_t k = 0; k < len; k += 1) {
    if (e->word[k] != text[start + k]) return false;
  }
  return true;
}

static bool bump(Entry *e, const char text[], uint32_t start, uint32_t len) {
  if (e == NULL) return false;
  if (same(e, text, start, len)) {
    e->count += 1;
    return true;
  }
  return bump(e->next, text, start, len);
}

static uint64_t run(uint64_t n) {
  char syl[32] = "kalomenitusaporevidanexu";
  uint64_t acc = 0;
  for (uint64_t r = 0; r < n; r += 1) {
    char *text = calloc(8192, sizeof(char));
    uint32_t pos = 0;
    uint32_t x = (uint32_t)r * 2654435761u + 1u;
    while (pos < 8000) {
      x = x * 1103515245u + 12345u;
      uint32_t syls = 1u + (x >> 16) % 3u;
      for (uint32_t s = 0; s < syls; s += 1) {
        x = x * 1103515245u + 12345u;
        uint32_t i = ((x >> 16) % 12u) * 2u;
        text[pos] = syl[i];
        text[pos + 1] = syl[i + 1];
        pos += 2;
      }
      text[pos] = ' ';
      pos += 1;
    }
    Entry *buckets[1024];
    for (uint32_t b = 0; b < 1024; b += 1) {
      buckets[b] = NULL;
    }
    uint32_t start = 0;
    uint32_t distinct = 0;
    for (uint32_t p = 0; p < pos; p += 1) {
      if (text[p] == ' ') {
        uint32_t len = p - start;
        if (len > 0 && len < 16) {
          uint32_t h = hash_word(text, start, len) & 1023u;
          if (!bump(buckets[h], text, start, len)) {
            Entry *e = malloc(sizeof(Entry));
            for (uint32_t k = 0; k < len; k += 1) {
              e->word[k] = text[start + k];
            }
            e->len = len;
            e->count = 1;
            e->next = buckets[h];
            buckets[h] = e;
            distinct += 1;
          }
        }
        start = p + 1;
      }
    }
    uint32_t *counts = calloc(distinct + 1, sizeof(uint32_t));
    uint32_t m = 0;
    for (uint32_t c = 0; c < 1024; c += 1) {
      const Entry *q = buckets[c];
      while (q != NULL) {
        counts[m] = q->count;
        m += 1;
        q = q->next;
      }
    }
    for (uint32_t i = 1; i < m; i += 1) {
      uint32_t j = i;
      while (j > 0 && counts[j - 1] < counts[j]) {
        uint32_t t = counts[j - 1];
        counts[j - 1] = counts[j];
        counts[j] = t;
        j -= 1;
      }
    }
    acc += (uint64_t)counts[0] * 1000 + (uint64_t)counts[m / 2] * 10 + (uint64_t)m;
  }
  return acc;
}
