module

public import CStyle
public import CStyleTest.Store.Slot
public import CStyleTest.Store.Table

/-! The rules of `CStyleTest.Store`, proved of two stores. -/

open CStyle.Ext.Api

public section

#property prop_get_after_put of slot by
  intro s key S _ words n possible
  by_cases h : n = 1 <;> simp [prop_get_after_put, slot_put, slot_get, h, KV_OK, KV_REFUSED]

#property prop_get_after_put of table by
  intro t key S _ words n
  by_cases h : n = 1 <;> by_cases hk : 4 ≤ key
  case neg =>
    have hn : ¬ 4 ≤ key.toNat := hk
    simp [prop_get_after_put, table.kv_put, table.kv_get, h, hk, hn, KV_OK, Nat.not_le.mp hn,
      Array.getElem_modify]
  all_goals simp [prop_get_after_put, table.kv_put, h, hk, KV_OK, KV_REFUSED]

-- It is true of the possible slots only: one with a word and a count of 0 is none.
#property prop_count_is_not_zero of slot by
  intro s key possible
  by_cases hu : s.used <;> by_cases hk : s.key = key <;>
    simp_all [prop_count_is_not_zero, has_key, slot_get, slot_count, slot_is_possible, KV_OK, KV_MISSING]

-- No argument is a store: a rule about the one it makes.
#property prop_new_is_empty of slot by
  intro key
  have : (default : slot).used = false := by decide
  simp [prop_new_is_empty, has_key, slot_new, slot_get, KV_OK, KV_MISSING, this]

#property prop_new_is_empty of table by
  intro key
  by_cases hk : 4 ≤ key
  · simp [prop_new_is_empty, has_key, table.kv_new, table.kv_get, KV_OK, KV_MISSING, hk]
  · have : key = 0 ∨ key = 1 ∨ key = 2 ∨ key = 3 := by grind
    rcases this with rfl | rfl | rfl | rfl <;> decide +kernel

-- The rule names the cache, and calls the store's functions.
#property prop_dropped_is_missing of slot by
  intro s key possible
  by_cases hu : s.used <;> by_cases hk : s.key = key <;>
    simp [prop_dropped_is_missing, has_key, slot_drop, slot_get, KV_OK, KV_MISSING, hu, hk]

#property prop_drop_is_final of slot by
  intro s key possible
  by_cases hu : s.used <;> by_cases hk : s.key = key <;>
    simp [prop_drop_is_final, has_key, slot_drop, slot_get, KV_OK, KV_MISSING, hu, hk]

#property prop_drop_is_final of table by
  intro t key
  by_cases hk : 4 ≤ key
  · simp [prop_drop_is_final, has_key, table.kv_drop, table.kv_get, KV_OK, KV_MISSING, hk, UInt32.not_lt.mpr hk]
  · have hn : ¬ 4 ≤ key.toNat := hk
    simp [prop_drop_is_final, has_key, table.kv_drop, table.kv_get, KV_OK, KV_MISSING, hk, hn,
      UInt32.not_le.mp hk, Nat.not_le.mp hn, Array.getElem_modify]

#property prop_dropped_is_missing of table by
  intro t key
  by_cases hk : 4 ≤ key
  · simp [prop_dropped_is_missing, has_key, table.kv_drop, table.kv_get, KV_OK, KV_MISSING, hk, UInt32.not_lt.mpr hk]
  · have hn : ¬ 4 ≤ key.toNat := hk
    simp [prop_dropped_is_missing, has_key, table.kv_drop, table.kv_get, KV_OK, KV_MISSING, hk, hn,
      UInt32.not_le.mp hk, Nat.not_le.mp hn, Array.getElem_modify]

-- It is false of a slot: see `CStyleTest.Store.Errors`.
#property prop_put_keeps_others of table by
  intro t key other S _ words n
  by_cases he : key = other
  · simp [prop_put_keeps_others, he]
  by_cases h : n = 1
  case neg => simp [prop_put_keeps_others, has_key, table.kv_put, h]
  by_cases hk : 4 ≤ key
  · simp [prop_put_keeps_others, has_key, table.kv_put, hk]
  by_cases ho : 4 ≤ other
  · simp [prop_put_keeps_others, has_key, table.kv_get, ho]
  have hn : ¬ 4 ≤ key.toNat := hk
  have hm : ¬ 4 ≤ other.toNat := ho
  have hd : key.toNat ≠ other.toNat := fun e => he (UInt32.toNat_inj.mp e)
  simp [prop_put_keeps_others, has_key, table.kv_put, table.kv_get, h, hk, ho, he, hm, hd, KV_OK,
    Nat.not_le.mp hm, Array.getElem_modify]

-- A rule's loop, and a provider's, run.
#witness witness_put_succeeds of table

-- A witness about one store, which calls the functions about any.
bool witness_table_counts(void) {
  table t = table.kv_new();
  uint32_t words[3] = {7, 8, 9};
  put_all(&t, words, 3);
  return kv_count(&t) == 3 && has_key(&t, 2) && !has_key(&t, 3);
}

#witness witness_table_counts

-- And an ordinary function may call a header's call itself.
uint32_t word_of(const slot *s) {
  uint32_t word = 0;
  kv_get(s, 5, &word);
  return word;
}
