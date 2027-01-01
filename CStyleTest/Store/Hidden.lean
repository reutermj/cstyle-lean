module

public import CStyle
public import CStyleTest.Store.Slot
public import CStyleTest.Store.Table

/-! Rules for `CStyleTest.Store.Check`, whose proofs assume more, or are less visible, than they seem. -/

open CStyle.Ext.Api

-- A second header that writes nothing, so that its `#provide` needs no condition: it still has the first
-- header's, and so has a rule that names the second alone.
#header kv_view {
  typedef kv_store kv_view;
  uint32_t kv_peek(const kv_view *view);
}
uint32_t slot_peek(const slot *s) {
  return s->word;
}
#provide kv_view with slot { .kv_peek = slot_peek }

bool prop_view_counts(kv_view view, uint32_t key) {
  if (!has_key(&view, key)) return true;
  return kv_count(&view) > 0;
}
#property prop_view_counts of slot by
  intro s key possible
  by_cases hu : s.used <;> by_cases hk : s.key = key <;>
    simp_all [prop_view_counts, has_key, slot_get, slot_count, slot_is_possible, KV_OK, KV_MISSING]

-- One that takes no store assumes nothing of one.
bool prop_new_has_no_word(void) {
  kv_view view = kv_new();
  return kv_peek(&view) == 0;
}
#property prop_new_has_no_word of slot by decide
