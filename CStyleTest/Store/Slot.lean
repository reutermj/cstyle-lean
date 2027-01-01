module

public import CStyle
public import CStyleTest.Store.Cache

/-! A store of one word: storing another drops it. Its functions have names of their own, and it keeps
a count that only some values of it have right. -/

open CStyle.Ext.Api

typedef struct {
  bool used;
  uint32_t key;
  uint32_t word;
  uint32_t count;
} slot;

slot slot_new(void) {
  slot s = {};
  return s;
}

-- The state as a model parameter, as a spec has it, is the same as a pointer.
enum kv_status slot_put<slot *s>(uint32_t key, const uint32_t words[], uint32_t n) {
  if (n != 1) return KV_REFUSED;
  s->used = true;
  s->key = key;
  s->word = words[0];
  s->count = 1;
  return KV_OK;
}

enum kv_status slot_get(const slot *s, uint32_t key, uint32_t *word) {
  if (!s->used || s->key != key) return KV_MISSING;
  *word = s->word;
  return KV_OK;
}

uint32_t slot_count(const slot *s) {
  return s->count;
}

-- The states that a slot can be in.
bool slot_is_possible(const slot *s) {
  return s->count == (s->used ? 1 : 0);
}

void slot_drop(slot *s, uint32_t key) {
  if (s->used && s->key == key) {
    s->used = false;
    s->count = 0;
  }
}

#provide kv_store with slot {
  .kv_new = slot_new,
  .kv_put = slot_put,
  .kv_get = slot_get,
  .kv_count = slot_count,
} where slot_is_possible by
  refine ⟨by decide, ?_⟩
  intro s key S _ words n
  simp only [slot.provides.kv_store.kv_put]
  by_cases h : n = 1 <;> simp [slot_put, slot_is_possible, h]

#provide kv_cache with slot { .kv_drop = slot_drop } where slot_is_possible by
  intro s key
  by_cases hu : s.used <;> by_cases hk : s.key = key <;>
    simp [slot_drop, slot_is_possible, hu, hk]
