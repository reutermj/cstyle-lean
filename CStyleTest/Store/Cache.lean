module

public import CStyle
public import CStyleTest.Store

/-! A second header on the same struct: a cache is a store with more calls. -/

open CStyle.Ext.Api

#header kv_cache {
  typedef kv_store kv_cache;

  -- Drops the word under `key`.
  void kv_drop(kv_cache *cache, uint32_t key);
}

-- It names the cache alone, and calls the store's functions on it.
bool prop_dropped_is_missing(kv_cache cache, uint32_t key) {
  kv_drop(&cache, key);
  return !has_key(&cache, key);
}

-- It names the store alone, and calls the cache's: in C they are one struct.
bool prop_drop_is_final(kv_store store, uint32_t key) {
  kv_drop(&store, key);
  kv_store once = store;
  kv_drop(&store, key);
  return has_key(&once, key) == has_key(&store, key);
}
