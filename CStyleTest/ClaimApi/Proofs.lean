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

/-- Claiming core `i` of device `d` marks it claimed. -/
theorem claimed_core (host : nh_host) (d i : uint32_t) (hd : d.toNat < 2) (hi : i < 4) :
    (claimed host d i).devices[d.toNat]!.cores[i.toNat]!.claimed = true := by
  have hi' := UInt32.lt_iff_toNat_lt.mp hi
  simp at hi'
  simp [claimed, getElem!_pos, Array.getElem_modify, nh_host.devices_size, nh_dev_state.cores_size,
    hd, hi']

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
