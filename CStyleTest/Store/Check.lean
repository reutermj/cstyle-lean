module

import CStyle
import all CStyleTest.Store
import all CStyleTest.Store.Cache
import all CStyleTest.Store.Slot
import all CStyleTest.Store.Table
import all CStyleTest.Store.Proofs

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
error: `slot` was provided with another condition, `slot_is_possible`
-/
#guard_msgs in
#check_api CStyleTest.Store, CStyleTest.Store.Proofs of slot where prop_ok_is_zero

/--
error: `table` was provided without a condition: its rules are about every value of it. Leave out `where slot_is_possible`
-/
#guard_msgs in
#check_api CStyleTest.Store, CStyleTest.Store.Proofs of table where slot_is_possible

/--
error: `uint32_t` provides no header
-/
#guard_msgs in
#check_api CStyleTest.Store, CStyleTest.Store.Proofs of uint32_t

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
