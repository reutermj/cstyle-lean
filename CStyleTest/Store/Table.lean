module

public import CStyle
public import CStyleTest.Store.Cache

/-! A store of four words. Its functions have the calls' names, in the namespace of the type, so that
one line makes it a store. Every value of it is possible, so it has no condition. -/

open CStyle.Ext.Api

typedef struct {
  bool has[4];
  uint32_t words[4];
} table;

namespace table

table kv_new(void) {
  table t = {};
  return t;
}

enum kv_status kv_put(table *t, uint32_t key, const uint32_t words[], uint32_t n) {
  if (n != 1 || key >= 4) return KV_REFUSED;
  t->has[key] = true;
  t->words[key] = words[0];
  return KV_OK;
}

enum kv_status kv_get(const table *t, uint32_t key, uint32_t *word) {
  if (key >= 4 || !t->has[key]) return KV_MISSING;
  *word = t->words[key];
  return KV_OK;
}

-- With a loop, which a witness has to run.
uint32_t kv_count(const table *t) {
  uint32_t n = 0;
  for (uint32_t i = 0; i < 4; i += 1) {
    if (t->has[i]) n += 1;
  }
  return n;
}

void kv_drop(table *t, uint32_t key) {
  if (key < 4) t->has[key] = false;
}

end table

#provide kv_store with table
#provide kv_cache with table
