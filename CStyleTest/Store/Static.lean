module

public import CStyle
public import CStyleTest.Store.Slot
public import CStyleTest.Store.Table

/-! Rules that are their file's own, and a helper of a rule, for `CStyleTest.Store.Check`. -/

open CStyle.Ext.Api

uint32_t twice(uint32_t n) {
  return n * 2;
}

-- It is a different function for each store, so that no pin can be of it: of `twice`, one can.
uint32_t twice_count(const kv_store *store) {
  return twice(kv_count(store));
}

static bool prop_twice_is_even(kv_store store) {
  return twice_count(&store) % 2 == 0;
}
#property prop_twice_is_even of table by
  intro t
  simp [prop_twice_is_even, twice_count, twice]
  grind

static bool prop_not_proved(kv_store store) {
  return kv_count(&store) == 0;
}

static bool witness_new_counts_none(void) {
  kv_store store = kv_new();
  return kv_count(&store) == 0;
}
#witness witness_new_counts_none of table

static bool witness_not_run(void) {
  kv_store store = kv_new();
  return kv_count(&store) == 0;
}
