module

public import CStyle
public import CStyleTest.Models
import Std.Tactic.Do

/-! Properties: C functions returning `bool`, true when the property holds. `#property` states
that one holds for every value of its parameters, and `#witness` that one with no parameters
holds, proved by running it. -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`; Lean v4.36's `vcgen` is still experimental.
set_option linter.deprecated.syntax false

/-! Proof helpers: what a successful claim does. -/

/-- The host after claiming core `i` of device `d`. -/
def claimed (host : nh_host) (d i : uint32_t) : nh_host :=
  host.modifyElem_devices d.toNat fun x => x.modifyElem_cores i.toNat fun c =>
    c.modify_claimed fun _ => true

/-- A device past the two a host has has no cores. -/
theorem device_lt (host : nh_host) (d : Nat) (i : uint32_t) (h : i < host.devices[d]!.num_cores) :
    d < 2 := by
  refine Classical.byContradiction fun hd => ?_
  rw [getElem!_neg _ _ (by simp [nh_host.devices_size]; omega)] at h
  have : (default : nh_dev_state).num_cores = 0 := by decide
  rw [this] at h
  exact absurd (UInt32.lt_iff_toNat_lt.mp h) (by simp)

/-- A claim that succeeds claims a free core `i` of the device and hands out its handle. -/
theorem nh_claim_core_ok (host : nh_host) (dev : nh_device.«*») (out : nh_core.«*») :
    (nh_claim_core host dev out).1 = NH_OK →
    ∃ i : uint32_t, i < 4 ∧ (nh_device_index host dev).toNat < 2 ∧
      host.devices[(nh_device_index host dev).toNat]!.cores[i.toNat]!.claimed = false ∧
      (nh_claim_core host dev out).2.1 = claimed host (nh_device_index host dev) i ∧
      (nh_claim_core host dev out).2.2 = nh_core_handle (nh_device_index host dev) i := by
  generalize h : nh_claim_core host dev out = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (4 - s.2.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = host ∧ s.2.2.2 ≤ 4⌝
    | .inr s => ⌜s.1 = none ∨ ∃ i : uint32_t, i < 4 ∧ (nh_device_index host dev).toNat < 2 ∧
        host.devices[(nh_device_index host dev).toNat]!.cores[i.toNat]!.claimed = false ∧
        s.1 = some (NH_OK, claimed host (nh_device_index host dev) i,
          nh_core_handle (nh_device_index host dev) i)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  all_goals (try simp_all +zetaDelta [claimed, NH_OK, NH_BUSY, NH_BAD_DEVICE])
  case vc2.step.isTrue.isTrue.isTrue =>
    rename_i hlt hread _
    have hd := device_lt _ _ _ hlt.1
    have hi : _ < 4 := UInt32.lt_iff_toNat_lt.mp hlt.2
    rw [nh_host.read_devices_elem_cores_elem_claimed _ _ _ hd hi] at hread
    exact ⟨_, hlt.2, hd, hread.resolve_left (by omega), rfl, rfl⟩
  case vc3.step.isTrue.isTrue.isFalse =>
    rename_i hread _
    have := hread.1.2
    refine ⟨by omega, ?_⟩
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]
    simp only [UInt32.reduceToNat]
    omega
  case vc7.isFalse.post.success.h_1 =>
    rename_i h
    obtain ⟨i, hi, hd, hc, rfl⟩ := h
    exact fun _ => ⟨i, hi, hd, hc, rfl, rfl⟩

theorem nh_device_index_claimed (host : nh_host) (d i : uint32_t) (dev : nh_device.«*») :
    nh_device_index (claimed host d i) dev = nh_device_index host dev := by
  simp [nh_device_index, claimed]

/-- Cores of a device have different handles. -/
theorem nh_core_handle_inj (d i j : uint32_t) (hi : i < 4) (hj : j < 4)
    (h : nh_core_handle d i = nh_core_handle d j) : i = j := by
  have hid : ∀ x, CStyle.CHandle.id (CStyle.CHandle.ofId x : nh_core.«*») = x := fun _ => rfl
  have := congrArg (fun p => (CStyle.CHandle.id p).toNat) h
  simp [nh_core_handle, CStyle.CCast.cast, hid, UInt64.toNat_add, UInt64.toNat_mul] at this
  have hi := UInt32.lt_iff_toNat_lt.mp hi
  have hj := UInt32.lt_iff_toNat_lt.mp hj
  simp at hi hj
  apply UInt32.toNat_inj.mp
  omega

/-! Properties take the model by value and pass its address to calls, so they return a plain
`bool`. -/

-- Two successful claims on a device never return the same core.
bool prop_claims_are_exclusive(nh_host host, nh_device *dev) {
  nh_core *a = NULL;
  nh_core *b = NULL;
  if (nh_claim_core<&host>(dev, &a) != NH_OK) return true;
  if (nh_claim_core<&host>(dev, &b) != NH_OK) return true;
  return a != b;
}

#property prop_claims_are_exclusive by
  intro host dev
  simp only [prop_claims_are_exclusive]
  generalize hr1 : nh_claim_core host dev (CStyle.CHandle.ofId 0) = r1
  by_cases h1 : r1.1 = NH_OK
  · obtain ⟨i, hi, hd, -, hh, ho⟩ := nh_claim_core_ok host dev _ (hr1 ▸ h1)
    rw [hr1] at hh ho
    rw [hh]
    generalize hr2 :
      nh_claim_core (claimed host (nh_device_index host dev) i) dev (CStyle.CHandle.ofId 0) = r2
    by_cases h2 : r2.1 = NH_OK
    · obtain ⟨j, hj, -, hc', -, ho'⟩ := nh_claim_core_ok _ dev _ (hr2 ▸ h2)
      rw [hr2] at ho'
      rw [nh_device_index_claimed] at hc' ho'
      have hij : i ≠ j := by
        rintro rfl
        have hi' := UInt32.lt_iff_toNat_lt.mp hi
        simp at hi'
        simp [claimed, getElem!_pos, Array.getElem_modify, nh_host.devices_size,
          nh_dev_state.cores_size, hd, hi'] at hc'
      simp [h1, h2, ho, ho']
      exact fun e => hij (nh_core_handle_inj _ _ _ hi hj e)
    · simp [h1, h2]
  · simp [h1]

/-- info: prop_claims_are_exclusive.holds (host : nh_host) (dev : nh_device.«*») : prop_claims_are_exclusive host dev = true -/
#guard_msgs in
#check prop_claims_are_exclusive.holds

/-! Witnesses: properties with no parameters, proved by running them. One that reaches the
property's last `return` shows its early returns leave something to prove. -/

bool witness_two_claims_succeed(void) {
  nh_host host = two_devices();
  nh_core *a = NULL;
  nh_core *b = NULL;
  if (nh_claim_core<&host>(device(0), &a) != NH_OK) return false;
  if (nh_claim_core<&host>(device(0), &b) != NH_OK) return false;
  return a != b;
}

#witness witness_two_claims_succeed

/-- info: witness_two_claims_succeed.holds : witness_two_claims_succeed = true -/
#guard_msgs in
#check witness_two_claims_succeed.holds

-- Loops inside loops: `claims` claims four times in a loop.
bool witness_claims(void) {
  return claims(0) == 1102 && claims(1) == 11105;
}

#witness witness_claims

-- A `while` loop, and no loop at all.
bool witness_steps(void) {
  uint32_t n = 5;
  uint32_t steps = 0;
  while (n != 0) {
    n -= 1;
    steps += 1;
  }
  return steps == 5;
}

#witness witness_steps

bool witness_version(void) {
  return nh_version() == 3;
}

#witness witness_version

/-- info: 'witness_two_claims_succeed.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_two_claims_succeed.holds

/-! Errors -/

-- Taking the model as a model parameter, the property writes through it and returns it.
bool prop_by_model<nh_host *host>(uint32_t d) {
  nh_core *a = NULL;
  return nh_claim_core<host>(device(d), &a) == NH_OK || true;
}

/-- error: `prop_by_model` returns `host` as well as its `bool`, as it writes through it or passes it on, but a property returns a plain `bool`: take a model by value, `T x` rather than `<T *x>`, and pass its address to calls, `&x` -/
#guard_msgs in
#property prop_by_model by simp

uint32_t not_bool(uint32_t x) {
  return x;
}

/-- error: `not_bool` returns `uint32_t`, but a property returns `bool` -/
#guard_msgs in
#property not_bool by simp

/-- error: `prop_claims_are_exclusive` takes parameters, but a witness takes none: `#property prop_claims_are_exclusive` states that it holds for every value of them -/
#guard_msgs in
#witness prop_claims_are_exclusive

bool witness_false(void) {
  return claims(0) == 1103;
}

/-- error: `witness_false` returns `false`, so it is no witness -/
#guard_msgs in
#witness witness_false

bool prop_false(uint32_t x) {
  return x == x + 1;
}

-- A proof that fails declares nothing.
#guard_msgs (drop error) in
#property prop_false by
  intro x
  simp

/-- error: Unknown constant `prop_false.holds` -/
#guard_msgs in
#check prop_false.holds
