module

public import CStyle
public import CStyleTest.ClaimApi.Spec
import CStyleTest.ClaimApi.Proofs
import CStyleTest.ClaimApi.Properties

/-! Part 4 of the worked example in docs/writing-an-api.md: a fast implementation, proved
equivalent to the spec. Cores are never released, so the claimed cores of a device are always its
first few, and a count replaces the spec's loop. -/

open CStyle.Ext.Api

static uint32_t num_devices = 2;
static uint32_t num_cores[2] = {2, 1};
-- Cores are claimed in order: those below `next_core[d]` are claimed.
static uint32_t next_core[2];

implements nh_status nh_claim_core(nh_device *device, nh_core **out) {
  uintptr_t id = (uintptr_t)device;
  if (id == 0 || id > (uintptr_t)num_devices) return NH_BAD_DEVICE;
  uint32_t d = (uint32_t)(id - 1);
  if (next_core[d] >= num_cores[d] || next_core[d] >= 4) return NH_BUSY;
  *out = nh_core_handle(d, next_core[d]);
  next_core[d] += 1;
  return NH_OK;
}

/-! ### What its state means in the spec's model -/

nh_dev_state dev_state(uint32_t n, uint32_t next) {
  nh_dev_state s = {.num_cores = n};
  s.cores[0].claimed = next > 0;
  s.cores[1].claimed = next > 1;
  s.cores[2].claimed = next > 2;
  s.cores[3].claimed = next > 3;
  return s;
}

nh_host abs(void) {
  nh_host h = {.num_devices = num_devices};
  h.devices[0] = dev_state(num_cores[0], next_core[0]);
  h.devices[1] = dev_state(num_cores[1], next_core[1]);
  return h;
}

-- The model has room for two devices of four cores.
bool inv(void) {
  return num_devices <= 2 && num_cores[0] <= 4 && num_cores[1] <= 4;
}

/-! ### Proof helpers -/

theorem cindex_nat (n : Nat) : CStyle.CIndex.toNat n = n := rfl

theorem lt_four (j : UInt32) (hj : j < 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  have := UInt32.lt_iff_toNat_lt.mp hj
  simp at this
  rcases (by omega : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3) with h | h | h | h <;>
    simp [← UInt32.toNat_inj, h]

/-- A handle the implementation takes for a device names device `(id - 1)` of the spec's. -/
theorem valid_index (nd : UInt32) (id : UInt64) (hnd : nd ≤ 2)
    (h : ¬(id = 0 ∨ nd.toUInt64 < id)) : (id - 1).toUInt32 < nd ∧ (id - 1).toUInt32.toNat < 2 := by
  have h0 : id.toNat ≠ 0 := fun h' => h (.inl (UInt64.toNat_inj.mp (by simpa using h')))
  have h1 : id.toNat ≤ nd.toNat := by
    have := fun h' => h (.inr h')
    simp [UInt64.lt_iff_toNat_lt] at this
    exact this
  have h2 := UInt32.le_iff_toNat_le.mp hnd
  have h3 : (id - 1).toNat = id.toNat - 1 := by
    have := UInt64.toNat_lt id
    rw [UInt64.toNat_sub]; simp; omega
  simp only [UInt32.lt_iff_toNat_lt, UInt64.toNat_toUInt32, h3]
  simp at h2
  omega

/-! Reading the spec's model. -/

theorem dev_eq (a b : nh_dev_state) (h1 : a.num_cores = b.num_cores)
    (h2 : ∀ j : Nat, j < 4 → a.cores[j]!.claimed = b.cores[j]!.claimed) : a = b := by
  refine nh_dev_state.ext _ _ (Array.ext (by simp [nh_dev_state.cores_size]) fun j hj _ => ?_) h1
  simp only [nh_dev_state.cores_size] at hj
  have := h2 j hj
  rw [nh_core_state.ext_iff]
  simpa [getElem!_pos, nh_dev_state.cores_size, hj] using this

theorem host_eq (s t : nh_host) (h1 : s.num_devices = t.num_devices)
    (h2 : ∀ k : Nat, k < 2 → s.devices[k]! = t.devices[k]!) : s = t := by
  refine nh_host.ext _ _ (Array.ext (by simp [nh_host.devices_size]) fun k hk _ => ?_) h1
  simp only [nh_host.devices_size] at hk
  have := h2 k hk
  simpa [getElem!_pos, nh_host.devices_size, hk] using this

/-! Reading `abs`. -/

theorem dev_state_num_cores (n m : uint32_t) : (dev_state n m).num_cores = n := by
  simp [dev_state]

theorem dev_state_claimed (n m j : uint32_t) (hj : j < 4) :
    (dev_state n m).cores[j.toNat]!.claimed = decide (j < m) := by
  rcases lt_four j hj with rfl | rfl | rfl | rfl <;>
    simp [dev_state, cindex_nat, getElem!_pos, Array.getElem_modify, nh_dev_state.cores_size]

theorem abs_num_devices (nd : uint32_t) (nc m : Array uint32_t) :
    (abs nd nc m).num_devices = nd := by
  simp [abs]

theorem abs_devices (nd : uint32_t) (nc m : Array uint32_t) (k : Nat) (hk : k < 2) :
    (abs nd nc m).devices[k]! = dev_state nc[k]! m[k]! := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    simp [abs, cindex_nat, getElem!_pos, Array.getElem_modify, nh_host.devices_size]

/-- Claiming the next core of a device that claims in order. -/
theorem dev_state_claim (n i : uint32_t) (hi : i < 4) :
    dev_state n (i + 1) =
      (dev_state n i).modifyElem_cores i.toNat (fun c => c.modify_claimed fun _ => true) := by
  refine dev_eq _ _ (by simp [dev_state_num_cores]) fun j hj => ?_
  have hj' : j.toUInt32 < 4 := by simp [UInt32.lt_iff_toNat_lt]; omega
  have hjj : j.toUInt32.toNat = j := by simp; omega
  have h1 := dev_state_claimed n (i + 1) _ hj'
  have h2 := dev_state_claimed n i _ hj'
  rw [hjj] at h1 h2
  rw [getElem!_pos _ _ (by simp [nh_dev_state.cores_size]; omega)] at h2
  have hi' := UInt32.lt_iff_toNat_lt.mp hi
  simp at hi'
  have hsum : (i + 1).toNat = i.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
  rw [h1]
  simp [getElem!_pos, Array.getElem_modify, nh_dev_state.cores_size, hj]
  by_cases h : j = i.toNat
  · subst h
    simp [UInt32.lt_iff_toNat_lt, hsum]
  · simp [Ne.symm h, h2, UInt32.lt_iff_toNat_lt, hsum, hjj]
    omega

theorem abs_claim (nd : uint32_t) (nc m : Array uint32_t) (hm : m.size = 2) (d i : uint32_t)
    (hmi : m[d.toNat]! = i) (hi : i < 4) :
    abs nd nc (m.modify d.toNat (· + 1)) = claimed (abs nd nc m) d i := by
  refine host_eq _ _ (by simp [abs_num_devices, claimed_num_devices]) fun k hk => ?_
  rw [abs_devices _ _ _ _ hk, claimed_devices _ _ _ _ hk, abs_devices _ _ _ _ hk]
  by_cases h : k = d.toNat
  · subst h
    have e : (m.modify d.toNat (· + 1))[d.toNat]! = i + 1 := by
      simp [getElem!_pos, Array.getElem_modify, hm, hk]
      simpa [getElem!_pos, hm, hk] using hmi
    simp [e, hmi, dev_state_claim _ _ hi]
  · simp [getElem!_pos, Array.getElem_modify, hm, hk, h, Ne.symm h]

/-! ### The refinement -/

-- The implementation starts with the two devices of the properties' witnesses.
refines initially two_devices with abs, inv by
  decide

refines nh_claim_core with abs, inv by
  intro got want
  have hinv0 := hinv
  simp only [inv, cindex_nat] at hinv
  simp at hinv
  obtain ⟨⟨hnd, hnc0⟩, hnc1⟩ := hinv
  have hnc : ∀ k : Nat, k < 2 → (abs num_devices num_cores next_core).devices[k]!.num_cores ≤ 4 := by
    intro k hk
    rw [abs_devices _ _ _ _ hk, dev_state_num_cores]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> assumption
  have hnd' : (abs num_devices num_cores next_core).num_devices ≤ 2 := by
    rw [abs_num_devices]; exact hnd
  have hidx : nh_device_index (abs num_devices num_cores next_core) device =
      if (CStyle.CCast.cast device : uintptr_t) = 0 ∨
          (CStyle.CCast.cast num_devices : uintptr_t) < CStyle.CCast.cast device then num_devices
      else CStyle.CCast.cast ((CStyle.CCast.cast device : uintptr_t) - 1) := by
    simp [nh_device_index, abs_num_devices]; split <;> rfl
  rcases nh_claim_core_cases _ device out hnd' hnc with ⟨hge, hr⟩ | ⟨hlt, hall, hr⟩ |
      ⟨hlt, i, hi, hbelow, hfree, hr⟩ <;>
    simp only [want, hr] <;> simp only [got] <;> rw [hidx] at * <;>
    by_cases hc : (CStyle.CCast.cast device : uintptr_t) = 0 ∨
          (CStyle.CCast.cast num_devices : uintptr_t) < CStyle.CCast.cast device
  · simp [nh_claim_core.impl, hc, next_core_size, hinv0]
  · have := valid_index _ _ hnd hc
    simp only [hc, ite_false, abs_num_devices] at hge
    exact absurd hge (UInt32.not_le.mpr this.1)
  · simp only [hc, ite_true, abs_num_devices] at hlt
    exact absurd hlt (UInt32.lt_irrefl _)
  · -- Every core of the device is claimed: the count has reached the last.
    have hv := valid_index _ _ hnd hc
    simp only [hc, ite_false] at hall
    simp [nh_claim_core.impl, hc]
    generalize hdd :
      (CStyle.CCast.cast ((CStyle.CCast.cast device : uintptr_t) - 1) : uint32_t) = d at *
    have hd : d.toNat < 2 := hdd ▸ hv.2
    simp only [abs_devices _ _ _ _ hd, dev_state_num_cores] at hall
    have hn : num_cores[d.toNat]! ≤ 4 := by
      rcases (by omega : d.toNat = 0 ∨ d.toNat = 1) with h | h <;> rw [h] <;> assumption
    have hbusy : num_cores[d.toNat]! ≤ next_core[d.toNat]! ∨ 4 ≤ next_core[d.toNat]! := by
      refine Classical.byContradiction fun h => ?_
      simp only [not_or, UInt32.not_le] at h
      have := hall _ h.1
      rw [dev_state_claimed _ _ _ h.2] at this
      simp at this
    simp [hbusy, next_core_size, hinv0]
  · simp only [hc, ite_true, abs_num_devices] at hlt
    exact absurd hlt (UInt32.lt_irrefl _)
  · -- Core `i` is the first free one: the next in order.
    have hv := valid_index _ _ hnd hc
    simp only [hc, ite_false] at hi hbelow hfree ⊢
    simp [nh_claim_core.impl, hc]
    generalize hdd :
      (CStyle.CCast.cast ((CStyle.CCast.cast device : uintptr_t) - 1) : uint32_t) = d at *
    have hd : d.toNat < 2 := hdd ▸ hv.2
    simp only [abs_devices _ _ _ _ hd, dev_state_num_cores] at hi hbelow hfree
    have hn : num_cores[d.toNat]! ≤ 4 := by
      rcases (by omega : d.toNat = 0 ∨ d.toNat = 1) with h | h <;> rw [h] <;> assumption
    have hi4 := UInt32.lt_of_lt_of_le hi hn
    rw [dev_state_claimed _ _ _ hi4] at hfree
    simp only [decide_eq_false_iff_not, UInt32.not_lt] at hfree
    have hni : next_core[d.toNat]! = i := by
      refine Classical.byContradiction fun h => ?_
      have hlt := UInt32.lt_of_le_of_ne hfree h
      have := hbelow _ hlt
      rw [dev_state_claimed _ _ _ (UInt32.lt_of_lt_of_le hlt (UInt32.le_of_lt hi4))] at this
      simp at this
    have hfit : ¬(num_cores[d.toNat]! ≤ i ∨ 4 ≤ i) := by
      simp only [not_or, UInt32.not_le]; exact ⟨hi, hi4⟩
    simp [hni, hfit, abs_claim _ _ _ next_core_size _ _ hni hi4, next_core_size, hinv0]

/-! ### What it gives

Any sequence of claims on the implementation returns what the same claims on the spec do. -/

/-- A claim and what it gives back to C: its status and the handle in `out`. -/
def implClaim (s : uint32_t × Array uint32_t × Array uint32_t) (c : nh_device.«*» × nh_core.«*») :
    (nh_status × nh_core.«*») × (uint32_t × Array uint32_t × Array uint32_t) :=
  let r := nh_claim_core.impl s.1 s.2.1 s.2.2 c.1 c.2
  ((r.1, r.2.2), (s.1, s.2.1, r.2.1))

def specClaim (host : nh_host) (c : nh_device.«*» × nh_core.«*») :
    (nh_status × nh_core.«*») × nh_host :=
  let r := nh_claim_core host c.1 c.2
  ((r.1, r.2.2), r.2.1)

-- From the static variables' initial values, the implementation's state when C first calls it.
theorem claims_refine (cs : List (nh_device.«*» × nh_core.«*»)) :
    (CStyle.runCalls implClaim (num_devices, num_cores, next_core) cs).1 =
      (CStyle.runCalls specClaim two_devices cs).1 := by
  obtain ⟨h0, hinv⟩ := two_devices.refines
  have := CStyle.runCalls_refines (impl := implClaim) (spec := specClaim)
    (fun s => abs s.1 s.2.1 s.2.2)
    (fun s => s.2.1.size = 2 ∧ s.2.2.size = 2 ∧ inv s.1 s.2.1 = true) (fun s c ⟨h1, h2, hs⟩ => by
      obtain ⟨r1, r2, r3, r4, r5⟩ := nh_claim_core.refines s.1 s.2.1 s.2.2 h1 h2 c.1 c.2 hs
      exact ⟨by simp [implClaim, specClaim, r1, r2], r3, h1, r4, r5⟩) cs (num_devices, num_cores, next_core)
    ⟨rfl, rfl, hinv⟩
  simpa [h0] using this.1

/-! So the properties of part 2 hold of the implementation: two claims that succeed hand out
different cores. -/

theorem impl_claims_are_exclusive (num_devices : uint32_t) (num_cores next_core : Array uint32_t)
    (h1 : num_cores.size = 2) (h2 : next_core.size = 2) (dev : nh_device.«*»)
    (h : inv num_devices num_cores = true) :
    let a := nh_claim_core.impl num_devices num_cores next_core dev c_null%
    let b := nh_claim_core.impl num_devices num_cores a.2.1 dev c_null%
    a.1 = NH_OK → b.1 = NH_OK → a.2.2 ≠ b.2.2 := by
  intro a b
  obtain ⟨a1, a2, a3, a4, a5⟩ := nh_claim_core.refines _ _ _ h1 h2 dev c_null% h
  obtain ⟨b1, b2, -⟩ := nh_claim_core.refines _ _ _ h1 a4 dev c_null% a5
  have p := prop_claims_are_exclusive.holds (abs num_devices num_cores next_core) dev
  simp only [prop_claims_are_exclusive] at p
  simp only [a, b, a1, a2, b1, b2, a3]
  generalize nh_claim_core (abs num_devices num_cores next_core) dev c_null% = r1 at p ⊢
  generalize nh_claim_core r1.2.1 dev c_null% = r2 at p ⊢
  intro ha hb
  simpa [ha, hb] using p

-- The build checks the proofs use only Lean's standard axioms.
/-- info: '_private.CStyleTest.ClaimApi.Implementation.0.impl_claims_are_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms impl_claims_are_exclusive

/-- info: '_private.CStyleTest.ClaimApi.Implementation.0.claims_refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms claims_refine
