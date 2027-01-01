module

public import CStyle
public import CStyleTest.Store.Unproved

/-! A rule whose proofs are finished, of stores whose conditions are not proved: nothing in this module
is wrong. -/

open CStyle.Ext.Api

-- A store has at most one word. It is false of `trusting`, which counts 2.
bool prop_has_one_or_none(kv_store store) {
  return kv_count(&store) <= 1;
}

public section

#property prop_has_one_or_none of trusting by
  intro t possible
  by_cases h : t.s.used <;>
    simp_all [prop_has_one_or_none, trusting.kv_count, trusting.is_possible, slot_is_possible]

#property prop_has_one_or_none of hoping by
  intro h possible
  simp_all [prop_has_one_or_none, hoping.kv_count, hoping.is_zero]
