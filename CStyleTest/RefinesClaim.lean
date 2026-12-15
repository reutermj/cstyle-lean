module

public import CStyleTest.Models
import Std.Tactic.Do

/-! A fast implementation proved equivalent to its spec: `nh_claim_core` of `Models`, whose spec
looks for a free core in a loop, implemented over a bitmask per device, which finds the first free
core with a few bit operations. -/

open CStyle.Ext.Api

/-! ### The implementation -/

static uint32_t num_devices = 2;
static uint32_t num_cores[2] = {2, 1};
-- Bit `i` of `masks[d]` is set when core `i` of device `d` is claimed.
static uint32_t masks[2];

implements nh_status nh_claim_core(nh_device *device, nh_core **out) {
  uintptr_t id = (uintptr_t)device;
  if (id == 0 || id > (uintptr_t)num_devices) return NH_BAD_DEVICE;
  uint32_t d = (uint32_t)(id - 1);
  uint32_t free = ~masks[d] & ((1u << num_cores[d]) - 1u);
  if (free == 0) return NH_BUSY;
  uint32_t i = (free & 1) != 0 ? 0 : (free & 2) != 0 ? 1 : (free & 4) != 0 ? 2 : 3;
  masks[d] |= 1u << i;
  *out = nh_core_handle(d, i);
  return NH_OK;
}

/-! ### What its state means in the spec's model -/

nh_dev_state dev_state(uint32_t n, uint32_t mask) {
  nh_dev_state s = {.num_cores = n};
  s.cores[0].claimed = (mask & 1) != 0;
  s.cores[1].claimed = (mask & 2) != 0;
  s.cores[2].claimed = (mask & 4) != 0;
  s.cores[3].claimed = (mask & 8) != 0;
  return s;
}

nh_host abs(void) {
  nh_host h = {.num_devices = num_devices};
  h.devices[0] = dev_state(num_cores[0], masks[0]);
  h.devices[1] = dev_state(num_cores[1], masks[1]);
  return h;
}

-- The model has room for two devices of four cores; a mask uses a bit per core.
bool inv(void) {
  return num_devices <= 2 && num_cores[0] <= 4 && num_cores[1] <= 4 && masks[0] < 16 &&
    masks[1] < 16;
}

/-! ### Proof helpers -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`; Lean v4.36's `vcgen` is still experimental.
set_option linter.deprecated.syntax false

theorem cindex_nat (n : Nat) : CStyle.CIndex.toNat n = n := rfl

/-- A property of every `x < N` follows from one of each `k < N`, which `decide` checks. -/
theorem uint32_cases {P : UInt32 → Prop} (N : Nat) (h : ∀ k : Fin N, P (UInt32.ofNat k))
    (x : UInt32) (hx : x.toNat < N) : P x := by
  simpa using h ⟨x.toNat, hx⟩

theorem lt_four (j : UInt32) (hj : j < 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
  uint32_cases (P := fun j => j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) 4 (by decide) j
    (by simpa [UInt32.lt_iff_toNat_lt] using hj)

/-! The bit operations, checked for each mask of four bits. -/

/-- The core the implementation picks: the first free one in the mask `m` of `n` cores. -/
abbrev first_free (m n : UInt32) : UInt32 :=
  let f := ~~~m &&& ((1 <<< n) - 1)
  if f &&& 1 = 0 then (if f &&& 2 = 0 then (if f &&& 4 = 0 then 3 else 2) else 1) else 0

abbrev PickFree (m n j : UInt32) : Prop :=
  ~~~m &&& ((1 <<< n) - 1) ≠ 0 →
    first_free m n < n ∧ m &&& (1 <<< first_free m n) = 0 ∧
      (j < first_free m n → m &&& (1 <<< j) ≠ 0)

abbrev NoneFree (m n j : UInt32) : Prop :=
  ~~~m &&& ((1 <<< n) - 1) = 0 → j < n → m &&& (1 <<< j) ≠ 0

abbrev OrBit (x i j : UInt32) : Prop :=
  ((x ||| 1 <<< i) &&& (1 <<< j) != 0) = (decide (j = i) || x &&& (1 <<< j) != 0) ∧
    x ||| 1 <<< i < 16

/-- If any core is free, `first_free` is the first. -/
theorem pick_free (m n j : UInt32) (hm : m < 16) (hn : n ≤ 4) (hj : j < 4) : PickFree m n j :=
  have h : ∀ m : Fin 16, ∀ n : Fin 5, ∀ j : Fin 4,
      PickFree (UInt32.ofNat m) (UInt32.ofNat n) (UInt32.ofNat j) := by decide
  uint32_cases (P := fun m => PickFree m n j) 16 (fun m =>
    uint32_cases (P := fun n => PickFree _ n j) 5 (fun n =>
      uint32_cases (P := fun j => PickFree _ _ j) 4 (fun j => h m n j) j
        (by simpa [UInt32.lt_iff_toNat_lt] using hj)) n
      (by simp [UInt32.le_iff_toNat_le] at hn; omega)) m
    (by simpa [UInt32.lt_iff_toNat_lt] using hm)

/-- If none is free, every core is claimed. -/
theorem none_free (m n j : UInt32) (hm : m < 16) (hn : n ≤ 4) (hj : j < 4) : NoneFree m n j :=
  have h : ∀ m : Fin 16, ∀ n : Fin 5, ∀ j : Fin 4,
      NoneFree (UInt32.ofNat m) (UInt32.ofNat n) (UInt32.ofNat j) := by decide
  uint32_cases (P := fun m => NoneFree m n j) 16 (fun m =>
    uint32_cases (P := fun n => NoneFree _ n j) 5 (fun n =>
      uint32_cases (P := fun j => NoneFree _ _ j) 4 (fun j => h m n j) j
        (by simpa [UInt32.lt_iff_toNat_lt] using hj)) n
      (by simp [UInt32.le_iff_toNat_le] at hn; omega)) m
    (by simpa [UInt32.lt_iff_toNat_lt] using hm)

/-- Setting bit `i` sets that bit alone. -/
theorem or_bit (x i j : UInt32) (hx : x < 16) (hi : i < 4) (hj : j < 4) : OrBit x i j :=
  have h : ∀ x : Fin 16, ∀ i : Fin 4, ∀ j : Fin 4,
      OrBit (UInt32.ofNat x) (UInt32.ofNat i) (UInt32.ofNat j) := by decide
  uint32_cases (P := fun x => OrBit x i j) 16 (fun x =>
    uint32_cases (P := fun i => OrBit _ i j) 4 (fun i =>
      uint32_cases (P := fun j => OrBit _ _ j) 4 (fun j => h x i j) j
        (by simpa [UInt32.lt_iff_toNat_lt] using hj)) i
      (by simpa [UInt32.lt_iff_toNat_lt] using hi)) x
    (by simpa [UInt32.lt_iff_toNat_lt] using hx)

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

/-- The host after claiming core `i` of device `d`. -/
def claimed (host : nh_host) (d i : uint32_t) : nh_host :=
  host.modifyElem_devices d.toNat fun x => x.modifyElem_cores i.toNat fun c =>
    c.modify_claimed fun _ => true

theorem devices_get (host : nh_host) (d : Nat) (hd : d < 2) :
    host.devices[d]! = host.devices[d]'(by simp [nh_host.devices_size, hd]) :=
  getElem!_pos _ _ _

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

theorem claimed_num_devices (host : nh_host) (d i : uint32_t) :
    (claimed host d i).num_devices = host.num_devices := by
  simp [claimed]

theorem claimed_devices (host : nh_host) (d i : uint32_t) (k : Nat) (hk : k < 2) :
    (claimed host d i).devices[k]! = if k = d.toNat then
      host.devices[k]!.modifyElem_cores i.toNat (fun c => c.modify_claimed fun _ => true)
    else host.devices[k]! := by
  simp [claimed, getElem!_pos, Array.getElem_modify, nh_host.devices_size, hk]
  split <;> simp_all <;> omega

/-- The spec's claim, of at most four cores: a bad device, every core claimed, or the first free
core `i` claimed. -/
theorem nh_claim_core_cases (host : nh_host) (dev : nh_device.«*») (out : nh_core.«*»)
    (hnd : host.num_devices ≤ 2) (hnc : ∀ d : Nat, d < 2 → host.devices[d]!.num_cores ≤ 4) :
    let d := nh_device_index host dev
    let s := host.devices[d.toNat]!
    (host.num_devices ≤ d ∧ nh_claim_core host dev out = (NH_BAD_DEVICE, host, out)) ∨
    (d < host.num_devices ∧ (∀ j : uint32_t, j < s.num_cores → s.cores[j.toNat]!.claimed = true) ∧
      nh_claim_core host dev out = (NH_BUSY, host, out)) ∨
    (d < host.num_devices ∧ ∃ i : uint32_t, i < s.num_cores ∧
      (∀ j : uint32_t, j < i → s.cores[j.toNat]!.claimed = true) ∧
      s.cores[i.toNat]!.claimed = false ∧
      nh_claim_core host dev out = (NH_OK, claimed host d i, nh_core_handle d i)) := by
  intro d s
  generalize h : nh_claim_core host dev out = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun st => ULift.up (s.num_cores.toNat - st.2.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl st => ⌜st.1 = none ∧ st.2.1 = host ∧ st.2.2.1 = out ∧ st.2.2.2 ≤ s.num_cores ∧
        ∀ j : uint32_t, j < st.2.2.2 → s.cores[j.toNat]!.claimed = true⌝
    | .inr st => ⌜(st.1 = none ∧ st.2.1 = host ∧ st.2.2.1 = out ∧
          ∀ j : uint32_t, j < s.num_cores → s.cores[j.toNat]!.claimed = true) ∨
        ∃ i : uint32_t, i < s.num_cores ∧
          (∀ j : uint32_t, j < i → s.cores[j.toNat]!.claimed = true) ∧
          s.cores[i.toNat]!.claimed = false ∧
          st.1 = some (NH_OK, claimed host d i, nh_core_handle d i)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc3.step.isTrue.isTrue.isFalse =>
    -- `simp_all` drops the loop's condition, `i < num_cores`, which the next step needs: read it
    -- first.
    rename_i b _ _ _ _ _ _ hcond _ hread hinv
    have hhost : b.2.1 = host := hinv.2.2.1
    simp +zetaDelta only [CStyle.CIndex.toNat_uint32, nh_host.read_devices_elem_num_cores_checked,
      Bool.and_eq_true, decide_eq_true_eq] at hcond hread
    rw [hhost] at hcond hread
    obtain ⟨hlt, _⟩ := hcond
    have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
    have hb := UInt32.toNat_lt (host.devices[(nh_device_index host dev).toNat]!.num_cores)
    obtain ⟨_, _, _, _, _, hall⟩ := hinv
    simp_all +zetaDelta
    obtain ⟨⟨hd, hi⟩, hread⟩ := hread
    rw [nh_host.read_devices_elem_cores_elem_claimed _ _ _ hd hi, devices_get _ _ hd] at hread
    have hsum' : (b.2.2.2 + 1).toNat = b.2.2.2.toNat + 1 := by
      rw [UInt32.toNat_add]; simp; omega
    refine ⟨by omega, UInt32.le_iff_toNat_le.mpr (by rw [hsum']; omega), fun j hj => ?_⟩
    have hj := UInt32.lt_iff_toNat_lt.mp hj
    rw [hsum'] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact hall j (UInt32.lt_iff_toNat_lt.mpr hj)
    · rw [UInt32.toNat_inj.mp hj]
      exact hread
  all_goals (try simp_all +zetaDelta [claimed, NH_OK, NH_BUSY, NH_BAD_DEVICE])
  case vc2.step.isTrue.isTrue.isTrue =>
    rename_i b _ _ _ _ _ _ _ _ hdev hlt hread hinv
    obtain ⟨hlt, hi4⟩ := hlt
    have hd : (nh_device_index host dev).toNat < 2 := by
      have := UInt32.lt_iff_toNat_lt.mp hdev
      have := UInt32.le_iff_toNat_le.mp hnd
      simp at this; omega
    have hi : b.2.2.2.toNat < 4 := by simpa [UInt32.lt_iff_toNat_lt] using hi4
    simp only [devices_get _ _ hd] at *
    rw [nh_host.read_devices_elem_cores_elem_claimed _ _ _ hd hi, devices_get _ _ hd] at hread
    exact ⟨_, hlt, hinv.2.2.2.2.2, hread.resolve_left (by omega), rfl, rfl⟩
  case vc5.step.isFalse =>
    rename_i hdev hge hinv
    -- The loop stops at the last core, or at the fourth, which is the last too.
    intro j hj
    refine hinv.2.2.2.2.2 j ?_
    have hd : (nh_device_index host dev).toNat < 2 := by
      have := UInt32.lt_iff_toNat_lt.mp hdev
      have := UInt32.le_iff_toNat_le.mp hnd
      simp at this; omega
    have hnc' := hnc _ hd
    simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.reduceToNat] at *
    rw [← devices_get _ _ hd] at hnc'
    omega

/-! Reading `abs`. -/

theorem dev_state_num_cores (n m : uint32_t) : (dev_state n m).num_cores = n := by
  simp [dev_state]

theorem dev_state_claimed (n m j : uint32_t) (hj : j < 4) :
    (dev_state n m).cores[j.toNat]!.claimed = (m &&& (1 <<< j) != 0) := by
  rcases lt_four j hj with rfl | rfl | rfl | rfl <;>
    simp [dev_state, cindex_nat, getElem!_pos, Array.getElem_modify, nh_dev_state.cores_size]

theorem abs_num_devices (nd : uint32_t) (nc m : Array uint32_t) :
    (abs nd nc m).num_devices = nd := by
  simp [abs]

theorem abs_devices (nd : uint32_t) (nc m : Array uint32_t) (k : Nat) (hk : k < 2) :
    (abs nd nc m).devices[k]! = dev_state nc[k]! m[k]! := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    simp [abs, cindex_nat, getElem!_pos, Array.getElem_modify, nh_host.devices_size]

/-- Setting bit `i` of a mask claims core `i`. -/
theorem dev_state_claim (n x i : uint32_t) (hx : x < 16) (hi : i < 4) :
    dev_state n (x ||| 1 <<< i) =
      (dev_state n x).modifyElem_cores i.toNat (fun c => c.modify_claimed fun _ => true) := by
  refine dev_eq _ _ (by simp [dev_state_num_cores]) fun j hj => ?_
  have hj' : j.toUInt32 < 4 := by simp [UInt32.lt_iff_toNat_lt]; omega
  have hjj : j.toUInt32.toNat = j := by simp; omega
  have := dev_state_claimed n (x ||| 1 <<< i) _ hj'
  have hx' := dev_state_claimed n x _ hj'
  rw [hjj] at this hx'
  rw [this, (or_bit x i _ hx hi hj').1]
  rw [getElem!_pos _ _ (by simp [nh_dev_state.cores_size]; omega)] at hx'
  simp [getElem!_pos, Array.getElem_modify, nh_dev_state.cores_size, hj]
  by_cases h : j = i.toNat
  · subst h; simp
  · have : j.toUInt32 ≠ i := fun h' => h (by rw [← h', hjj])
    simp [this, Ne.symm h]
    simpa using hx'.symm

theorem abs_claim (nd : uint32_t) (nc m : Array uint32_t) (hm : m.size = 2) (d i : uint32_t)
    (hm' : m[d.toNat]! < 16) (hi : i < 4) :
    abs nd nc (m.modify d.toNat (· ||| 1 <<< i)) = claimed (abs nd nc m) d i := by
  refine host_eq _ _ (by simp [abs_num_devices, claimed_num_devices]) fun k hk => ?_
  rw [abs_devices _ _ _ _ hk, claimed_devices _ _ _ _ hk, abs_devices _ _ _ _ hk]
  by_cases h : k = d.toNat
  · subst h
    have e : (m.modify d.toNat (· ||| 1 <<< i))[d.toNat]! = m[d.toNat]! ||| 1 <<< i := by
      simp [getElem!_pos, Array.getElem_modify, hm, hk]
    simp [e, dev_state_claim _ _ _ hm' hi]
  · simp [getElem!_pos, Array.getElem_modify, hm, hk, h, Ne.symm h]

theorem inv_claim (nd : uint32_t) (nc m : Array uint32_t) (hm : m.size = 2) (d i : uint32_t)
    (hd : d.toNat < 2) (hi : i < 4) (h : inv nd nc m = true) :
    inv nd nc (m.modify d.toNat (· ||| 1 <<< i)) = true := by
  simp only [inv, cindex_nat] at h ⊢
  simp at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨h1, ?_⟩, ?_⟩ <;> rcases (by omega : d.toNat = 0 ∨ d.toNat = 1) with hd | hd <;>
    simp [hd, getElem!_pos, Array.getElem_modify, hm] at * <;>
    first | assumption | exact (or_bit _ i 0 ‹_› hi (by decide)).2

/-! ### The refinement -/

-- The implementation starts with the two devices of `Models`' example.
refines initially two_devices with abs, inv by
  decide

refines nh_claim_core with abs, inv by
  intro got want
  have hinv0 := hinv
  simp only [inv, cindex_nat] at hinv
  simp at hinv
  obtain ⟨⟨⟨⟨hnd, hnc0⟩, hnc1⟩, hm0⟩, hm1⟩ := hinv
  have hnc : ∀ k : Nat, k < 2 → (abs num_devices num_cores masks).devices[k]!.num_cores ≤ 4 := by
    intro k hk
    rw [abs_devices _ _ _ _ hk, dev_state_num_cores]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> assumption
  have hnd' : (abs num_devices num_cores masks).num_devices ≤ 2 := by
    rw [abs_num_devices]; exact hnd
  have hidx : nh_device_index (abs num_devices num_cores masks) device =
      if (CStyle.CCast.cast device : uintptr_t) = 0 ∨
          (CStyle.CCast.cast num_devices : uintptr_t) < CStyle.CCast.cast device then num_devices
      else CStyle.CCast.cast ((CStyle.CCast.cast device : uintptr_t) - 1) := by
    simp [nh_device_index, abs_num_devices]; split <;> rfl
  rcases nh_claim_core_cases _ device out hnd' hnc with ⟨hge, hr⟩ | ⟨hlt, hall, hr⟩ |
      ⟨hlt, i, hi, hbelow, hfree, hr⟩ <;>
    simp only [want, hr] <;> simp only [got] <;> rw [hidx] at * <;>
    by_cases hc : (CStyle.CCast.cast device : uintptr_t) = 0 ∨
          (CStyle.CCast.cast num_devices : uintptr_t) < CStyle.CCast.cast device
  · simp [nh_claim_core.impl, hc, masks_size, hinv0]
  · have := valid_index _ _ hnd hc
    simp only [hc, ite_false, abs_num_devices] at hge
    exact absurd hge (UInt32.not_le.mpr this.1)
  · simp only [hc, ite_true, abs_num_devices] at hlt
    exact absurd hlt (UInt32.lt_irrefl _)
  · -- Every core of the device is claimed: no bit of the mask is clear either.
    have hv := valid_index _ _ hnd hc
    simp only [hc, ite_false] at hall
    simp [nh_claim_core.impl, hc]
    generalize hdd :
      (CStyle.CCast.cast ((CStyle.CCast.cast device : uintptr_t) - 1) : uint32_t) = d at *
    have hd : d.toNat < 2 := hdd ▸ hv.2
    simp only [abs_devices _ _ _ _ hd, dev_state_num_cores] at hall
    have hn : num_cores[d.toNat]! ≤ 4 ∧ masks[d.toNat]! < 16 := by
      rcases (by omega : d.toNat = 0 ∨ d.toNat = 1) with h | h <;> rw [h] <;>
        exact ⟨by assumption, by assumption⟩
    have hz : ~~~masks[d.toNat]! &&& ((1 <<< num_cores[d.toNat]!) - 1) = 0 := by
      refine Classical.byContradiction fun hf => ?_
      obtain ⟨hlt, hbit, _⟩ := pick_free masks[d.toNat]! num_cores[d.toNat]! 0 hn.2 hn.1
        (by decide) hf
      have := hall _ hlt
      rw [dev_state_claimed _ _ _ (UInt32.lt_of_lt_of_le hlt hn.1)] at this
      simp [hbit] at this
    simp [hz, masks_size, hinv0]
  · simp only [hc, ite_true, abs_num_devices] at hlt
    exact absurd hlt (UInt32.lt_irrefl _)
  · -- Core `i` is the first free one: the first bit clear in the mask.
    have hv := valid_index _ _ hnd hc
    simp only [hc, ite_false] at hi hbelow hfree ⊢
    simp [nh_claim_core.impl, hc]
    generalize hdd :
      (CStyle.CCast.cast ((CStyle.CCast.cast device : uintptr_t) - 1) : uint32_t) = d at *
    have hd : d.toNat < 2 := hdd ▸ hv.2
    simp only [abs_devices _ _ _ _ hd, dev_state_num_cores] at hi hbelow hfree
    have hn : num_cores[d.toNat]! ≤ 4 ∧ masks[d.toNat]! < 16 := by
      rcases (by omega : d.toNat = 0 ∨ d.toNat = 1) with h | h <;> rw [h] <;>
        exact ⟨by assumption, by assumption⟩
    have hi4 := UInt32.lt_of_lt_of_le hi hn.1
    rw [dev_state_claimed _ _ _ hi4] at hfree
    have hnz : ~~~masks[d.toNat]! &&& ((1 <<< num_cores[d.toNat]!) - 1) ≠ 0 := fun hz => by
      have := none_free _ _ i hn.2 hn.1 hi4 hz hi
      simp [this] at hfree
    have hp := pick_free masks[d.toNat]! num_cores[d.toNat]! i hn.2 hn.1 hi4 hnz
    generalize hpick : first_free masks[d.toNat]! num_cores[d.toNat]! = p at *
    simp only [first_free] at hpick
    rw [hpick]
    obtain ⟨hplt, hpbit, hpbelow⟩ := hp
    have hpi : p = i := by
      rcases Nat.lt_trichotomy p.toNat i.toNat with h | h | h
      · have := hbelow p (UInt32.lt_iff_toNat_lt.mpr h)
        rw [dev_state_claimed _ _ _ (UInt32.lt_of_lt_of_le hplt hn.1)] at this
        simp [hpbit] at this
      · exact UInt32.toNat_inj.mp h
      · have := hpbelow (UInt32.lt_iff_toNat_lt.mpr h)
        simp at hfree
        exact absurd hfree this
    subst hpi
    simp [hnz, abs_claim _ _ _ masks_size _ _ hn.2 hi4, inv_claim _ _ _ masks_size _ _ hd hi4 hinv0,
      masks_size]

-- Standard axioms only: the bit operations are checked by `decide`, not `bv_decide`.
/-- info: '_private.CStyleTest.RefinesClaim.0.nh_claim_core.refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nh_claim_core.refines
