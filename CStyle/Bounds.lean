module

public meta import Lean.Meta.Tactic.Simp.Simproc
public meta import Lean.Meta.Tactic.Simp.Types
public meta import Lean.Meta.AppBuilder
public meta import Lean.Elab.Tactic.Omega
public import CStyle.Runtime

/-!
The tactic that proves an array index in bounds, so that the access needs no check (`c_bounds`).
-/

open Lean Meta Simp

public meta section

namespace CStyle

/-- `x &&& m` as `x % (m + 1)` when `m + 1` is a power of two: a mask, as `i & 7` indexes an
8-element array, which `omega` then bounds. -/
simproc andMaskToMod ((_ : Nat) &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ x m := e | return .continue
  let some mv := m.nat? | return .continue
  let k := (mv + 1).log2
  unless 2 ^ k = mv + 1 do return .continue
  let rhs ← mkAppM ``HMod.hMod #[x, mkNatLit (mv + 1)]
  let pf := mkApp2 (mkConst ``Nat.and_two_pow_sub_one_eq_mod) x (mkNatLit k)
  return .done { expr := rhs, proof? := some (← mkExpectedTypeHint pf (← mkEq e rhs)) }

/--
`c_bounds`: an array index, `i.toNat < n`, from the hypotheses the conditions of enclosing `if`s
and loops give, when they bound it with linear arithmetic. Fails otherwise, and the access then
checks the index at run time.
-/
macro "c_bounds" : tactic => `(tactic| (
  simp (config := { failIfUnchanged := false }) only [decide_eq_true_eq, Bool.and_eq_true,
    UInt8.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt,
    USize.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt16.le_iff_toNat_le, UInt32.le_iff_toNat_le,
    UInt64.le_iff_toNat_le, USize.le_iff_toNat_le,
    UInt8.toNat_toUSize, UInt16.toNat_toUSize, UInt32.toNat_toUSize,
    UInt8.toNat_add, UInt16.toNat_add, UInt32.toNat_add, UInt8.toNat_mul, UInt16.toNat_mul,
    UInt32.toNat_mul, UInt8.toNat_sub, UInt16.toNat_sub, UInt32.toNat_sub,
    UInt8.toNat_ofNat, UInt16.toNat_ofNat, UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    UInt8.toNat_and, UInt16.toNat_and, UInt32.toNat_and, andMaskToMod,
    -- Casts between the unsigned types, and 64-bit arithmetic.
    CStyle.CCast.cast, UInt64.toNat_toUInt32, UInt64.toNat_toUInt16, UInt64.toNat_toUInt8,
    UInt32.toNat_toUInt16, UInt32.toNat_toUInt8, UInt16.toNat_toUInt8, UInt8.toNat_toUInt32,
    UInt16.toNat_toUInt32, UInt8.toNat_toUInt16, UInt64.toNat_and, UInt64.toNat_add,
    UInt64.toNat_ofNat, USize.toNat_ofNat] at *
  omega))

end CStyle
