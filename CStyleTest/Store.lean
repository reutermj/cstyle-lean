module

public import CStyle

/-! A header, and rules about any store that provides it: a spec that stands alone, with no store in
it. The providers are in `CStyleTest.Store.Slot` and `CStyleTest.Store.Table`, a second header that
builds on this one in `CStyleTest.Store.Cache`, and the proofs in `CStyleTest.Store.Proofs`. -/

open CStyle.Ext.Api

enum kv_status { KV_OK, KV_MISSING, KV_REFUSED };

#header kv_store {
  -- What a store keeps: each store decides what.
  typedef struct kv_store kv_store;

  -- A store that was just made.
  kv_store kv_new(void);
  -- Stores `words`, which has to be one word, under `key`. A store may refuse it.
  enum kv_status kv_put(kv_store *store, uint32_t key, const uint32_t words[], uint32_t n);
  -- The word under `key`.
  enum kv_status kv_get(const kv_store *store, uint32_t key, uint32_t *word);
  -- How many keys have a word.
  uint32_t kv_count(const kv_store *);
}

-- What a client can find out.
bool has_key(const kv_store *store, uint32_t key) {
  uint32_t word = 0;
  return kv_get(store, key, &word) == KV_OK;
}

-- Stores `words[i]` under `i`, for each of `n` words.
void put_all(kv_store *store, const uint32_t words[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    uint32_t one[1] = {words[i]};
    kv_put(store, i, one, 1);
  }
}

-- A word that a store took can be read.
bool prop_get_after_put(kv_store store, uint32_t key, const uint32_t words[], uint32_t n) {
  if (kv_put(&store, key, words, n) != KV_OK) return true;
  uint32_t word = 0;
  return kv_get(&store, key, &word) == KV_OK && word == words[0];
}

-- Storing a word leaves the others.
bool prop_put_keeps_others(kv_store store, uint32_t key, uint32_t other, const uint32_t words[], uint32_t n) {
  if (key == other) return true;
  bool before = has_key(&store, other);
  kv_put(&store, key, words, n);
  return has_key(&store, other) == before;
}

-- A store with a word counts at least one.
bool prop_count_is_not_zero(kv_store store, uint32_t key) {
  if (!has_key(&store, key)) return true;
  return kv_count(&store) > 0;
}

-- A new store is empty. It names the struct only in its body.
bool prop_new_is_empty(uint32_t key) {
  kv_store store = kv_new();
  return !has_key(&store, key);
}

-- Some store takes a word.
bool witness_put_succeeds(void) {
  kv_store store = kv_new();
  uint32_t words[2] = {7, 8};
  put_all(&store, words, 2);
  uint32_t word = 0;
  return kv_get(&store, 1, &word) == KV_OK && word == 8;
}

-- Not about a store: an ordinary property, among the rules.
bool prop_ok_is_zero(void) {
  return KV_OK == 0;
}

#witness prop_ok_is_zero
