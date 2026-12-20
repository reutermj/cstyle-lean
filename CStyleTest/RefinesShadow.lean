module

public import CStyle
import all CStyleTest.ClaimApi.Implementation

/-! A refinement in a module of its own is about the implementation's static variables, even where
a declaration of its module has the name of one: here `num_cores`, of another size. The tactic
stops to show the statement, whose `num_cores_size` is the static array's size, 2. -/

open CStyle.Ext.Api

private def num_cores : Array UInt32 := #[0, 0, 0, 0, 0]

/--
error: the statement
num_devices : uint32_t
num_cores next_core : Array uint32_t
num_cores_size : num_cores.size = 2
next_core_size : next_core.size = 2
device : nh_device.«*»
out : nh_core.«*»
hinv : inv num_devices num_cores = true
⊢ let got := impl num_devices num_cores next_core device out;
  let want := nh_claim_core (abs num_devices num_cores next_core) device out;
  got.fst = want.fst ∧
    got.snd.snd = want.snd.snd ∧
      abs num_devices num_cores got.snd.fst = want.snd.fst ∧ got.snd.fst.size = 2 ∧ inv num_devices num_cores = true
-/
#guard_msgs in
refines nh_claim_core with abs, inv by
  fail "the statement"
