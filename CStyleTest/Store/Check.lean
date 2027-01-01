module

import CStyle
import all CStyleTest.Store
import all CStyleTest.Store.Cache
import all CStyleTest.Store.Slot
import all CStyleTest.Store.Table
import all CStyleTest.Store.Proofs
import all CStyleTest.Store.Conditions
import all CStyleTest.Store.Hidden
import all CStyleTest.Store.Static
import all CStyleTest.Store.Trusting
import all CStyleTest.Store.Unproved
import all CStyleTest.Store.Values

/-! What `#check_api` says of rules about any store: that each is proved of some type, or of each type
it is claimed of. -/

open CStyle.Ext.Api

-- Every rule is proved of some store. One is proved of slots only, whose condition the check has to say.
/--
error: the API's checks fail:
  `prop_count_is_not_zero` is proved of `slot` only where `slot_is_possible` is true: say so, `#check_api … of slot where slot_is_possible`
-/
#guard_msgs in
#check_api CStyleTest.Store, CStyleTest.Store.Cache, CStyleTest.Store.Slot, CStyleTest.Store.Table,
  CStyleTest.Store.Proofs

-- Both rules about a cache are proved of both.
#check_api CStyleTest.Store.Cache, CStyleTest.Store.Proofs of slot where slot_is_possible, table

-- But not each rule of each. Storing a word in a slot drops another, so that rule is not true of it.
/--
error: the API's checks fail:
  `prop_count_is_not_zero` is not proved of `table`: it needs `#property prop_count_is_not_zero of table`
  `prop_put_keeps_others` is not proved of `slot`: it needs `#property prop_put_keeps_others of slot`
-/
#guard_msgs in
#check_api CStyleTest.Store, CStyleTest.Store.Cache, CStyleTest.Store.Proofs of slot where slot_is_possible, table

/--
error: the rules of `slot` are proved only of values where `slot_is_possible` is true: say so, `slot where slot_is_possible`
-/
#guard_msgs in
#check_api CStyleTest.Store, CStyleTest.Store.Proofs of slot

/--
error: the rules of `slot` are proved only of values where `slot_is_possible` is true: say so, `slot where slot_is_possible`
-/
#guard_msgs in
#check_api CStyleTest.Store, CStyleTest.Store.Proofs of slot where prop_ok_is_zero

/--
error: no rule here is about values of `table` where `slot_is_possible` is true: leave out `where slot_is_possible`
-/
#guard_msgs in
#check_api CStyleTest.Store, CStyleTest.Store.Proofs of table where slot_is_possible

/--
error: `uint8_t` provides no header
-/
#guard_msgs in
#check_api CStyleTest.Store, CStyleTest.Store.Proofs of uint8_t

/--
error: these modules have no property about a header's struct, to be proved of a type
-/
#guard_msgs in
#check_api CStyleTest.Store.Slot of table

-- Without the module of the proofs, nothing is proved.
/--
error: the API's checks fail:
  `prop_count_is_not_zero` is about any `kv_store`, and proved of none: it needs `#property prop_count_is_not_zero of T`
  `prop_get_after_put` is about any `kv_store`, and proved of none: it needs `#property prop_get_after_put of T`
  `prop_new_is_empty` is about any `kv_store`, and proved of none: it needs `#property prop_new_is_empty of T`
  `prop_put_keeps_others` is about any `kv_store`, and proved of none: it needs `#property prop_put_keeps_others of T`
  `witness_put_succeeds` is about any `kv_store`, and proved of none: it needs `#witness witness_put_succeeds of T`
-/
#guard_msgs in
#check_api CStyleTest.Store

/-! What the generated statements say: of a slot, for possible ones only. -/

/--
info: prop_count_is_not_zero.holds.slot (store : slot) (key : uint32_t) (possible : slot_is_possible store = true) :
  prop_count_is_not_zero store key = true
-/
#guard_msgs in
#check prop_count_is_not_zero.holds.slot
/--
info: prop_get_after_put.holds.table (store : table) (key : uint32_t) {__words_storage : Type}
  [CArray __words_storage uint32_t] (words : __words_storage) (n : uint32_t) :
  prop_get_after_put store key words n = true
-/
#guard_msgs in
#check prop_get_after_put.holds.table
/--
info: prop_drop_is_final.holds.table (store : table) (key : uint32_t) : prop_drop_is_final store key = true
-/
#guard_msgs in
#check prop_drop_is_final.holds.table
/--
info: slot.provides.kv_store.possible :
  slot_is_possible kv_new = true ∧
    ∀ (store : slot) (key : uint32_t) {__words_storage : Type} [inst : CArray __words_storage uint32_t]
      (words : __words_storage) (n : uint32_t),
      slot_is_possible store = true → slot_is_possible (kv_put store key words n).snd = true
-/
#guard_msgs in
#check slot.provides.kv_store.possible
/--
info: slot.provides.kv_store.kv_put (store : slot) (key : uint32_t) {__words_storage : Type} [CArray __words_storage uint32_t]
  (words : __words_storage) (n : uint32_t) : kv_put store key words n = slot_put store key words n
-/
#guard_msgs in
#check slot.provides.kv_store.kv_put
/--
info: table.provides.kv_cache.kv_drop (cache : table) (key : uint32_t) : kv_drop cache key = cache.kv_drop key
-/
#guard_msgs in
#check table.provides.kv_cache.kv_drop
/--
info: 'prop_get_after_put.holds.table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prop_get_after_put.holds.table

/-! What makes a type a provider is checked, though the modules given do not have it. Nothing else is
wrong here: the rule's proofs use the condition, which is not proved. -/

/--
error: the API's checks fail:
  what makes `trusting` a `kv_store` depends on `trusting_put`
-/
#guard_msgs in
#check_api CStyleTest.Store.Trusting of trusting where trusting.is_possible
/--
error: the API's checks fail:
  what makes `hoping` a `kv_store` depends on `sorry`
-/
#guard_msgs in
#check_api CStyleTest.Store.Trusting of hoping where hoping.is_zero

-- A call that uses an axiom, and a rule about a second header, which the type does not provide.
/--
error: the API's checks fail:
  what makes `guessing` a `kv_store` depends on `guess`
  `prop_drop_is_final` is about `kv_cache`, which `guessing` does not provide
  `prop_dropped_is_missing` is about `kv_cache`, which `guessing` does not provide
-/
#guard_msgs in
#check_api CStyleTest.Store.Cache of guessing

/-! The condition is the one that the theorem assumes, whatever header the rule names. -/

/--
error: the API's checks fail:
  `prop_view_counts` is proved of `slot` only where `slot_is_possible` is true: say so, `#check_api … of slot where slot_is_possible`
-/
#guard_msgs in
#check_api CStyleTest.Store.Hidden
/--
error: the rules of `slot` are proved only of values where `slot_is_possible` is true: say so, `slot where slot_is_possible`
-/
#guard_msgs in
#check_api CStyleTest.Store.Hidden of slot
#check_api CStyleTest.Store.Hidden of slot where slot_is_possible

-- One type with two: both are said.
/--
error: the rules of `level` are proved only of values where `is_high` is true: say so, `level where is_high`
-/
#guard_msgs in
#check_api CStyleTest.Store.Conditions of level where is_low
#check_api CStyleTest.Store.Conditions of level where is_low, level where is_high

/-! Rules that are `static` are checked as others are. -/

/--
error: the API's checks fail:
  `prop_not_proved` is about any `kv_store`, and proved of none: it needs `#property prop_not_proved of T`
  `witness_not_run` is about any `kv_store`, and proved of none: it needs `#witness witness_not_run of T`
-/
#guard_msgs in
#check_api CStyleTest.Store.Static
/--
error: the API's checks fail:
  `prop_not_proved` is not proved of `table`: it needs `#property prop_not_proved of table`
  `witness_not_run` is about any `kv_store`, and proved of none: it needs `#witness witness_not_run of T`
-/
#guard_msgs in
#check_api CStyleTest.Store.Static of table

/-! Of a function about any store, the ordinary functions in it need pins. -/

/--
error: the properties may say too little:
  `twice`, which `prop_twice_is_even` relies on, has no `#pins twice`
-/
#guard_msgs in
#check_pins CStyleTest.Store.Static
#check_pins CStyleTest.Store.Static except twice

-- The rules of `CStyleTest.Store.Values` that are false, one with a theorem written by hand.
/--
error: the API's checks fail:
  `prop_any_limit` is not proved of `dial`: it needs `#property prop_any_limit of dial`
  `prop_first_does_not_matter` is about `names`, which `dial` does not provide
  `prop_first_is_small` is not proved of `dial`: it needs `#property prop_first_is_small of dial`
  `prop_new_reads_start` is not proved of `dial`: it needs `#property prop_new_reads_start of dial`
  `prop_settings_are_small` is about `server`, which `dial` does not provide
-/
#guard_msgs in
#check_api CStyleTest.Store.Values of dial where dial_ok
