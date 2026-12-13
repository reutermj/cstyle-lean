module

public import CStyle
public import CStyleTest.ClaimApi.Spec
import Std.Tactic.Do

/-! Part 3 of the worked example in docs/writing-an-api.md: proof helpers, lemmas about the spec
that the properties' proofs use. They may be as technical as they need: nobody reviewing the API
reads them, and the build checks them. -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`; Lean v4.36's `vcgen` is still experimental.
set_option linter.deprecated.syntax false

public section

/-- The host after claiming core `i` of device `d`. -/
def claimed (host : nh_host) (d i : uint32_t) : nh_host :=
  host.modifyElem_devices d.toNat fun x => x.modifyElem_cores i.toNat fun c =>
    c.modify_claimed fun _ => true

theorem devices_get (host : nh_host) (d : Nat) (hd : d < 2) :
    host.devices[d]! = host.devices[d]'(by simp [nh_host.devices_size, hd]) :=
  getElem!_pos _ _ _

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

/-- Claiming core `i` of device `d` marks it claimed. -/
theorem claimed_core (host : nh_host) (d i : uint32_t) (hd : d.toNat < 2) (hi : i < 4) :
    (claimed host d i).devices[d.toNat]!.cores[i.toNat]!.claimed = true := by
  have hi' := UInt32.lt_iff_toNat_lt.mp hi
  simp at hi'
  simp [claimed, getElem!_pos, Array.getElem_modify, nh_host.devices_size, nh_dev_state.cores_size,
    hd, hi']

theorem claimed_num_devices (host : nh_host) (d i : uint32_t) :
    (claimed host d i).num_devices = host.num_devices := by
  simp [claimed]

theorem claimed_devices (host : nh_host) (d i : uint32_t) (k : Nat) (hk : k < 2) :
    (claimed host d i).devices[k]! = if k = d.toNat then
      host.devices[k]!.modifyElem_cores i.toNat (fun c => c.modify_claimed fun _ => true)
    else host.devices[k]! := by
  simp [claimed, getElem!_pos, Array.getElem_modify, nh_host.devices_size, hk]
  split <;> simp_all <;> omega

theorem nh_device_index_claimed (host : nh_host) (d i : uint32_t) (dev : nh_device.«*») :
    nh_device_index (claimed host d i) dev = nh_device_index host dev := by
  simp [nh_device_index, claimed]

/-- The id of the handle for core `i` of device `d`, for the devices and cores a host has. -/
theorem nh_core_handle_id (d i : uint32_t) (hd : d.toNat < 2) (hi : i < 4) :
    (CStyle.CHandle.id (nh_core_handle d i)).toNat = d.toNat * 4 + i.toNat + 1 := by
  have hid : ∀ x, CStyle.CHandle.id (CStyle.CHandle.ofId x : nh_core.«*») = x := fun _ => rfl
  have hi := UInt32.lt_iff_toNat_lt.mp hi
  simp at hi
  simp [nh_core_handle, CStyle.CCast.cast, hid, UInt64.toNat_add, UInt64.toNat_mul]
  omega

/-- Cores of a device have different handles. -/
theorem nh_core_handle_inj (d i j : uint32_t) (hd : d.toNat < 2) (hi : i < 4) (hj : j < 4)
    (h : nh_core_handle d i = nh_core_handle d j) : i = j := by
  have := congrArg (fun p => (CStyle.CHandle.id p).toNat) h
  simp only [nh_core_handle_id d i hd hi, nh_core_handle_id d j hd hj] at this
  exact UInt32.toNat_inj.mp (by omega)

/-- No core's handle is `NULL`: its id is not 0. -/
theorem nh_core_handle_id_ne_zero (d i : uint32_t) (hd : d.toNat < 2) (hi : i < 4) :
    CStyle.CHandle.id (nh_core_handle d i) ≠ 0 := fun h => by
  have := congrArg UInt64.toNat h
  rw [nh_core_handle_id d i hd hi] at this
  simp at this

end
