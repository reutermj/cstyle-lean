module

public import CStyle.CSem
public import CStyle.CSemIso
public import CStyle.Runtime

/-!
# Laws of the printed programs' semantics

Lemmas that turn a run of `CStyle.CSem` on a program into bit vectors, for proofs that a printed
program does what the Lean function it was printed from does.

The program's side and the Lean side are each rewritten into one form, operation by operation: C's
`uint32_t` addition and Lean's `UInt32` addition both become `BitVec` addition, the tests the
printer adds before a division become nothing where `BitVec` division gives the same result, and
shift counts, masked by the printer and reduced modulo the width by Lean, become the count modulo
the width. What is left is the same term on both sides, or close enough for `grind`. Everything is
checked by the kernel: no `bv_decide`, no `native_decide`.
-/

@[expose] public section

namespace CStyle.CAst

/-! ### Values -/

theorem wrap_s {t : Ty} (hb : t.bits = w) (hs : t.signed = true) (v : Int) :
    t.wrap v = (BitVec.ofInt w v).toInt := by
  subst hb
  cases t <;> simp_all [Ty.signed, Ty.wrap, Ty.bits, Ty.max, BitVec.toInt_ofInt, Int.bmod] <;>
    split <;> omega

theorem wrap_u {t : Ty} (hb : t.bits = w) (hs : t.signed = false) (hn : t ≠ .bool) (v : Int) :
    t.wrap v = ↑(BitVec.ofInt w v).toNat := by
  subst hb
  cases t <;> simp_all [Ty.signed, Ty.wrap, Ty.bits, BitVec.toNat_ofInt] <;> omega

theorem ofInt_natCast_toNat (x : BitVec w) : BitVec.ofInt w ↑x.toNat = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem toInt_emod_toNat (x : BitVec w) : (x.toInt % 2 ^ w).toNat = x.toNat := by
  have h : (x.toNat : Int) < 2 ^ w := by exact_mod_cast x.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rw [Int.emod_eq_of_lt (by omega) h]; simp
  · rw [Int.sub_emod]; simp; rw [Int.emod_eq_of_lt (by omega) h]; simp

theorem natCast_emod_toNat (x : BitVec w) : ((x.toNat : Int) % 2 ^ w).toNat = x.toNat := by
  have h : (x.toNat : Int) < 2 ^ w := by exact_mod_cast x.isLt
  rw [Int.emod_eq_of_lt (by omega) h]; simp

theorem ofInt_compl (x : BitVec w) : BitVec.ofInt w (-x.toInt - 1) = ~~~x := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_neg, BitVec.ofInt_toInt,
    BitVec.neg_eq_not_add, ← BitVec.sub_eq_add_neg, show BitVec.ofInt w 1 = 1#w by simp,
    BitVec.add_sub_cancel]

theorem ofInt_compl_u (x : BitVec w) : BitVec.ofInt w (-↑x.toNat - 1) = ~~~x := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_neg, ofInt_natCast_toNat,
    BitVec.neg_eq_not_add, ← BitVec.sub_eq_add_neg, show BitVec.ofInt w 1 = 1#w by simp,
    BitVec.add_sub_cancel]

/-! ### Signed arithmetic -/

section
variable {t : Ty} {w : Nat} (hb : t.bits = w) (hs : t.signed = true) (x y : BitVec w)
include hb hs

theorem add_s : Op.eval .add t x.toInt y.toInt = some (x + y).toInt := by
  simp [Op.eval, wrap_s hb hs, BitVec.ofInt_add]

theorem sub_s : Op.eval .sub t x.toInt y.toInt = some (x - y).toInt := by
  simp [Op.eval, wrap_s hb hs, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.sub_eq_add_neg]

theorem mul_s : Op.eval .mul t x.toInt y.toInt = some (x * y).toInt := by
  simp [Op.eval, wrap_s hb hs, BitVec.ofInt_mul]

theorem and_s : Op.eval .and t x.toInt y.toInt = some (x &&& y).toInt := by
  subst hb; simp [Op.eval, wrap_s rfl hs, toInt_emod_toNat, ← BitVec.toNat_and]

theorem xor_s : Op.eval .xor t x.toInt y.toInt = some (x ^^^ y).toInt := by
  subst hb; simp [Op.eval, wrap_s rfl hs, toInt_emod_toNat, ← BitVec.toNat_xor]

theorem or_s : Op.eval .or t x.toInt y.toInt = some (x ||| y).toInt := by
  subst hb; simp [Op.eval, wrap_s rfl hs, toInt_emod_toNat, ← BitVec.toNat_or]

theorem div_s : Op.eval .div t x.toInt y.toInt =
    if y.toInt = 0 ∨ (x.toInt = t.min ∧ y.toInt = -1) then none else some (x.sdiv y).toInt := by
  simp [Op.eval, wrap_s hb hs, hs, BitVec.toInt_sdiv, BitVec.toInt_ofInt]

theorem mod_s : Op.eval .mod t x.toInt y.toInt =
    if y.toInt = 0 ∨ (x.toInt = t.min ∧ y.toInt = -1) then none else some (x.srem y).toInt := by
  simp [Op.eval, wrap_s hb hs, hs, ← BitVec.toInt_srem]

theorem neg_s : t.wrap (-x.toInt) = (-x).toInt := by
  simp [wrap_s hb hs, BitVec.ofInt_neg]

theorem compl_s : t.wrap (-x.toInt - 1) = (~~~x).toInt := by
  rw [wrap_s hb hs, ofInt_compl]

end

/-! ### Unsigned arithmetic -/

section
variable {t : Ty} {w : Nat} (hb : t.bits = w) (hs : t.signed = false) (hn : t ≠ .bool)
  (x y : BitVec w)
include hb hs hn

theorem add_u : Op.eval .add t ↑x.toNat ↑y.toNat = some ↑(x + y).toNat := by
  simp [Op.eval, wrap_u hb hs hn, BitVec.ofInt_add]

theorem sub_u : Op.eval .sub t ↑x.toNat ↑y.toNat = some ↑(x - y).toNat := by
  simp only [Op.eval, wrap_u hb hs hn, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    ofInt_natCast_toNat, BitVec.sub_eq_add_neg]

theorem mul_u : Op.eval .mul t ↑x.toNat ↑y.toNat = some ↑(x * y).toNat := by
  simp [Op.eval, wrap_u hb hs hn, BitVec.ofInt_mul]

theorem and_u : Op.eval .and t ↑x.toNat ↑y.toNat = some ↑(x &&& y).toNat := by
  subst hb
  simp [Op.eval, wrap_u rfl hs hn, natCast_emod_toNat, ← BitVec.toNat_and]

theorem xor_u : Op.eval .xor t ↑x.toNat ↑y.toNat = some ↑(x ^^^ y).toNat := by
  subst hb
  simp [Op.eval, wrap_u rfl hs hn, natCast_emod_toNat, ← BitVec.toNat_xor]

theorem or_u : Op.eval .or t ↑x.toNat ↑y.toNat = some ↑(x ||| y).toNat := by
  subst hb
  simp [Op.eval, wrap_u rfl hs hn, natCast_emod_toNat, ← BitVec.toNat_or]

theorem div_u : Op.eval .div t ↑x.toNat ↑y.toNat =
    if y = 0#w then none else some ↑(x / y).toNat := by
  simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]
  have : (↑x.toNat : Int).tdiv ↑y.toNat = ↑(x / y).toNat := by rw [BitVec.toNat_udiv]; rfl
  simp only [Op.eval, wrap_u hb hs hn, hs, this, ofInt_natCast_toNat, Bool.false_and, Bool.or_false,
    beq_iff_eq, Int.natCast_eq_zero]

theorem mod_u : Op.eval .mod t ↑x.toNat ↑y.toNat =
    if y = 0#w then none else some ↑(x % y).toNat := by
  simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]
  have : (↑x.toNat : Int).tmod ↑y.toNat = ↑(x % y).toNat := by rw [BitVec.toNat_umod]; rfl
  simp only [Op.eval, wrap_u hb hs hn, hs, this, ofInt_natCast_toNat, Bool.false_and, Bool.or_false,
    beq_iff_eq, Int.natCast_eq_zero]

theorem neg_u : t.wrap (-↑x.toNat) = ↑(-x).toNat := by
  simp [wrap_u hb hs hn, BitVec.ofInt_neg]

theorem compl_u : t.wrap (-↑x.toNat - 1) = ↑(~~~x).toNat := by
  rw [wrap_u hb hs hn, ofInt_compl_u]

end

/-! ### Shifts

The count has a type of its own, of `m` bits; whether it is in `[0, w)` is one unsigned comparison,
since a negative count has its top bit set and `w ≤ 2 ^ (m - 1)`. -/

theorem shl_val_s (x : BitVec w) (n : Nat) : BitVec.ofInt w (x.toInt * 2 ^ n) = x <<< n := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow, BitVec.toNat_ofInt]
  norm_cast

theorem shl_val_u (x : BitVec w) (n : Nat) : BitVec.ofInt w (↑x.toNat * 2 ^ n) = x <<< n := by
  rw [BitVec.ofInt_mul, ofInt_natCast_toNat, BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow, BitVec.toNat_ofInt]
  norm_cast

theorem shr_val_s (x : BitVec w) (n : Nat) : BitVec.ofInt w (x.toInt >>> n) = x.sshiftRight n := by
  rw [← BitVec.toInt_sshiftRight, BitVec.ofInt_toInt]

theorem shr_val_u (x : BitVec w) (n : Nat) : BitVec.ofInt w ((↑x.toNat : Int) >>> n) = x >>> n := by
  rw [show ((↑x.toNat : Int) >>> n) = ↑(x >>> n).toNat by
    simp [BitVec.toNat_ushiftRight, Int.natCast_shiftRight], ofInt_natCast_toNat]

/-- A count of `m` bits, signed or not, is in `[0, w)` when its bits are below `w`. -/
theorem count_s {w m : Nat} (y : BitVec m) (hm : w < 2 ^ (m - 1)) :
    (y.toInt < 0 ∨ (w : Int) ≤ y.toInt) ↔ BitVec.ofNat m w ≤ y := by
  cases m with
  | zero => simp at hm; subst hm; simp [BitVec.le_def]; omega
  | succ k =>
    have := y.isLt
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [Nat.add_sub_cancel] at hm
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toInt_eq_toNat_cond]
    rw [h2] at *
    split <;> omega

theorem count_s_toNat (y : BitVec m) (h : 0 ≤ y.toInt) : y.toInt.toNat = y.toNat := by
  have := y.isLt
  have h' : (y.toNat : Int) < 2 ^ m := by exact_mod_cast this
  rw [BitVec.toInt_eq_toNat_cond] at *
  split at h
  · rw [ite_eq_left (by assumption)]; simp
  · rw [ite_eq_right (by assumption)] at *; push_cast at h; omega

theorem count_u {w m : Nat} (y : BitVec m) (hm : w < 2 ^ (m - 1)) :
    ((w : Int) ≤ ↑y.toNat) ↔ BitVec.ofNat m w ≤ y := by
  have h1 : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : w < 2 ^ m := Nat.lt_of_lt_of_le hm h1
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  omega

section
variable {t : Ty} {w m : Nat} (hb : t.bits = w) (hm : w < 2 ^ (m - 1)) (x : BitVec w)
  (y : BitVec m)
include hb hm

theorem shl_s_s (hs : t.signed = true) : Op.eval .shl t x.toInt y.toInt =
    if BitVec.ofNat m w ≤ y then none else some (x <<< y).toInt := by
  have hc := count_s (w := w) y hm
  by_cases h : BitVec.ofNat m w ≤ y
  · have : y.toInt < 0 ∨ (w : Int) ≤ y.toInt := hc.mpr h
    simp only [Op.eval, hb, ite_eq_left h]
    rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  · have : ¬(y.toInt < 0 ∨ (w : Int) ≤ y.toInt) := fun h' => h (hc.mp h')
    simp only [Op.eval, hb, ite_eq_right h]
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), wrap_s hb hs,
      count_s_toNat y (by omega), shl_val_s,
      BitVec.shiftLeft_eq']

theorem shl_s_u (hs : t.signed = true) : Op.eval .shl t x.toInt ↑y.toNat =
    if BitVec.ofNat m w ≤ y then none else some (x <<< y).toInt := by
  have hc := count_u (w := w) y hm
  by_cases h : BitVec.ofNat m w ≤ y
  · have : (w : Int) ≤ ↑y.toNat := hc.mpr h
    simp only [Op.eval, hb, ite_eq_left h]
    rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  · have : ¬((w : Int) ≤ ↑y.toNat) := fun h' => h (hc.mp h')
    simp only [Op.eval, hb, ite_eq_right h]
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), wrap_s hb hs,
      Int.toNat_natCast, shl_val_s,
      BitVec.shiftLeft_eq']

theorem shl_u_s (hs : t.signed = false) (hn : t ≠ .bool) : Op.eval .shl t ↑x.toNat y.toInt =
    if BitVec.ofNat m w ≤ y then none else some ↑(x <<< y).toNat := by
  have hc := count_s (w := w) y hm
  by_cases h : BitVec.ofNat m w ≤ y
  · have : y.toInt < 0 ∨ (w : Int) ≤ y.toInt := hc.mpr h
    simp only [Op.eval, hb, ite_eq_left h]
    rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  · have : ¬(y.toInt < 0 ∨ (w : Int) ≤ y.toInt) := fun h' => h (hc.mp h')
    simp only [Op.eval, hb, ite_eq_right h]
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), wrap_u hb hs hn,
      count_s_toNat y (by omega), shl_val_u,
      BitVec.shiftLeft_eq']

theorem shl_u_u (hs : t.signed = false) (hn : t ≠ .bool) : Op.eval .shl t ↑x.toNat ↑y.toNat =
    if BitVec.ofNat m w ≤ y then none else some ↑(x <<< y).toNat := by
  have hc := count_u (w := w) y hm
  by_cases h : BitVec.ofNat m w ≤ y
  · have : (w : Int) ≤ ↑y.toNat := hc.mpr h
    simp only [Op.eval, hb, ite_eq_left h]
    rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  · have : ¬((w : Int) ≤ ↑y.toNat) := fun h' => h (hc.mp h')
    simp only [Op.eval, hb, ite_eq_right h]
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), wrap_u hb hs hn,
      Int.toNat_natCast, shl_val_u,
      BitVec.shiftLeft_eq']

theorem shr_s_s (hs : t.signed = true) : Op.eval .shr t x.toInt y.toInt =
    if BitVec.ofNat m w ≤ y then none else some (x.sshiftRight' y).toInt := by
  have hc := count_s (w := w) y hm
  by_cases h : BitVec.ofNat m w ≤ y
  · have : y.toInt < 0 ∨ (w : Int) ≤ y.toInt := hc.mpr h
    simp only [Op.eval, hb, ite_eq_left h]
    rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  · have : ¬(y.toInt < 0 ∨ (w : Int) ≤ y.toInt) := fun h' => h (hc.mp h')
    simp only [Op.eval, hb, ite_eq_right h]
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), wrap_s hb hs,
      count_s_toNat y (by omega), shr_val_s,
      BitVec.sshiftRight_eq']

theorem shr_s_u (hs : t.signed = true) : Op.eval .shr t x.toInt ↑y.toNat =
    if BitVec.ofNat m w ≤ y then none else some (x.sshiftRight' y).toInt := by
  have hc := count_u (w := w) y hm
  by_cases h : BitVec.ofNat m w ≤ y
  · have : (w : Int) ≤ ↑y.toNat := hc.mpr h
    simp only [Op.eval, hb, ite_eq_left h]
    rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  · have : ¬((w : Int) ≤ ↑y.toNat) := fun h' => h (hc.mp h')
    simp only [Op.eval, hb, ite_eq_right h]
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), wrap_s hb hs,
      Int.toNat_natCast, shr_val_s,
      BitVec.sshiftRight_eq']

theorem shr_u_s (hs : t.signed = false) (hn : t ≠ .bool) : Op.eval .shr t ↑x.toNat y.toInt =
    if BitVec.ofNat m w ≤ y then none else some ↑(x >>> y).toNat := by
  have hc := count_s (w := w) y hm
  by_cases h : BitVec.ofNat m w ≤ y
  · have : y.toInt < 0 ∨ (w : Int) ≤ y.toInt := hc.mpr h
    simp only [Op.eval, hb, ite_eq_left h]
    rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  · have : ¬(y.toInt < 0 ∨ (w : Int) ≤ y.toInt) := fun h' => h (hc.mp h')
    simp only [Op.eval, hb, ite_eq_right h]
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), wrap_u hb hs hn,
      count_s_toNat y (by omega), shr_val_u,
      BitVec.ushiftRight_eq']

theorem shr_u_u (hs : t.signed = false) (hn : t ≠ .bool) : Op.eval .shr t ↑x.toNat ↑y.toNat =
    if BitVec.ofNat m w ≤ y then none else some ↑(x >>> y).toNat := by
  have hc := count_u (w := w) y hm
  by_cases h : BitVec.ofNat m w ≤ y
  · have : (w : Int) ≤ ↑y.toNat := hc.mpr h
    simp only [Op.eval, hb, ite_eq_left h]
    rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  · have : ¬((w : Int) ≤ ↑y.toNat) := fun h' => h (hc.mp h')
    simp only [Op.eval, hb, ite_eq_right h]
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega), wrap_u hb hs hn,
      Int.toNat_natCast, shr_val_u,
      BitVec.ushiftRight_eq']

end

/-! ### Comparisons, conditions and truth values -/

section
variable {w : Nat} (x y : BitVec w)

@[simp] theorem cmp_lt_s : Cmp.eval .lt x.toInt y.toInt = x.slt y := by
  simp only [Cmp.eval]; exact Bool.eq_iff_iff.mpr (by simp [BitVec.slt_iff_toInt_lt])
@[simp] theorem cmp_le_s : Cmp.eval .le x.toInt y.toInt = x.sle y := by
  simp only [Cmp.eval]; exact Bool.eq_iff_iff.mpr (by simp [BitVec.sle_iff_toInt_le])
@[simp] theorem cmp_gt_s : Cmp.eval .gt x.toInt y.toInt = y.slt x := by
  simp only [Cmp.eval]; exact Bool.eq_iff_iff.mpr (by simp [BitVec.slt_iff_toInt_lt])
@[simp] theorem cmp_ge_s : Cmp.eval .ge x.toInt y.toInt = y.sle x := by
  simp only [Cmp.eval]; exact Bool.eq_iff_iff.mpr (by simp [BitVec.sle_iff_toInt_le])
@[simp] theorem cmp_eq_s : Cmp.eval .eq x.toInt y.toInt = decide (x = y) := by
  simp only [Cmp.eval]; exact Bool.eq_iff_iff.mpr (by simp [BitVec.toInt_inj])
@[simp] theorem cmp_ne_s : Cmp.eval .ne x.toInt y.toInt = !decide (x = y) := by
  simp only [Cmp.eval]; exact Bool.eq_iff_iff.mpr (by simp [BitVec.toInt_inj])
@[simp] theorem cmp_lt_u : Cmp.eval .lt ↑x.toNat ↑y.toNat = decide (x < y) := by
  simp only [Cmp.eval]; exact Bool.eq_iff_iff.mpr (by simp [BitVec.lt_def])
@[simp] theorem cmp_le_u : Cmp.eval .le ↑x.toNat ↑y.toNat = decide (x ≤ y) := by
  simp only [Cmp.eval]; exact Bool.eq_iff_iff.mpr (by simp [BitVec.le_def])
@[simp] theorem cmp_gt_u : Cmp.eval .gt ↑x.toNat ↑y.toNat = decide (y < x) := by
  simp only [Cmp.eval]; exact Bool.eq_iff_iff.mpr (by simp [BitVec.lt_def])
@[simp] theorem cmp_ge_u : Cmp.eval .ge ↑x.toNat ↑y.toNat = decide (y ≤ x) := by
  simp only [Cmp.eval]; exact Bool.eq_iff_iff.mpr (by simp [BitVec.le_def])
@[simp] theorem cmp_eq_u : Cmp.eval .eq ↑x.toNat ↑y.toNat = decide (x = y) := by
  simp only [Cmp.eval]; exact Bool.eq_iff_iff.mpr (by simp [← BitVec.toNat_inj, Int.ofNat_inj])
@[simp] theorem cmp_ne_u : Cmp.eval .ne ↑x.toNat ↑y.toNat = !decide (x = y) := by
  simp only [Cmp.eval]; exact Bool.eq_iff_iff.mpr (by simp [← BitVec.toNat_inj, Int.ofNat_inj])

theorem ofBool_eq_zero (b : Bool) : BitVec.ofBool b = 0#1 ↔ b = false := by
  cases b <;> simp

@[simp] theorem toInt_eq_zero' : x.toInt = 0 ↔ x = 0#w := by
  rw [← BitVec.toInt_inj]; simp
@[simp] theorem natCast_toNat_eq_zero : (↑x.toNat : Int) = 0 ↔ x = 0#w := by
  rw [← BitVec.toNat_inj]; simp

/-- A truth value, `0` or `1`, as one bit. -/
theorem ite_one_zero (p : Prop) [Decidable p] :
    (if p then (1 : Int) else 0) = ↑(BitVec.ofBool (decide p)).toNat := by
  by_cases p <;> simp_all

theorem ite_zero_one (p : Prop) [Decidable p] :
    (if p then (0 : Int) else 1) = ↑(BitVec.ofBool (!decide p)).toNat := by
  by_cases p <;> simp_all

theorem ite_zero_toNat (p : Prop) [Decidable p] (x : BitVec w) :
    (if p then (0 : Int) else ↑x.toNat) = ↑(if p then 0#w else x).toNat := by
  by_cases p <;> simp_all

theorem ite_one_toNat (p : Prop) [Decidable p] (x : BitVec 1) :
    (if p then (1 : Int) else ↑x.toNat) = ↑(if p then 1#1 else x).toNat := by
  by_cases p <;> simp_all

theorem ite_toInt (p : Prop) [Decidable p] :
    (if p then x.toInt else y.toInt) = (if p then x else y).toInt := by
  by_cases p <;> simp_all

theorem ite_toNat (p : Prop) [Decidable p] :
    (if p then (↑x.toNat : Int) else ↑y.toNat) = ↑(if p then x else y).toNat := by
  by_cases p <;> simp_all

end

/-! ### Conversions and constants -/

section
variable {t : Ty} {w m : Nat} (hb : t.bits = w) (x : BitVec m)
include hb

theorem cast_s_s (hs : t.signed = true) : t.wrap x.toInt = (x.signExtend w).toInt := by
  rw [wrap_s hb hs]; congr 1

theorem cast_u_s (hs : t.signed = true) : t.wrap ↑x.toNat = (x.setWidth w).toInt := by
  rw [wrap_s hb hs, BitVec.ofInt_natCast, BitVec.ofNat_toNat]

theorem cast_s_u (hs : t.signed = false) (hn : t ≠ .bool) :
    t.wrap x.toInt = ↑(x.signExtend w).toNat := by
  rw [wrap_u hb hs hn]; congr 1

theorem cast_u_u (hs : t.signed = false) (hn : t ≠ .bool) :
    t.wrap ↑x.toNat = ↑(x.setWidth w).toNat := by
  rw [wrap_u hb hs hn, BitVec.ofInt_natCast, BitVec.ofNat_toNat]

end

theorem wrap_bool (v : Int) : Ty.bool.wrap v = ↑(BitVec.ofBool (!decide (v = 0))).toNat := by
  by_cases h : v = 0 <;> simp [Ty.wrap, h]

/-! Each type's values as bit vectors. -/

theorem wrap_i8 (v : Int) : Ty.i8.wrap v = (BitVec.ofInt 8 v).toInt := wrap_s rfl rfl v
theorem wrap_i16 (v : Int) : Ty.i16.wrap v = (BitVec.ofInt 16 v).toInt := wrap_s rfl rfl v
theorem wrap_i32 (v : Int) : Ty.i32.wrap v = (BitVec.ofInt 32 v).toInt := wrap_s rfl rfl v
theorem wrap_i64 (v : Int) : Ty.i64.wrap v = (BitVec.ofInt 64 v).toInt := wrap_s rfl rfl v
theorem wrap_ssize (v : Int) : Ty.ssize.wrap v = (BitVec.ofInt 64 v).toInt := wrap_s rfl rfl v
theorem wrap_u8 (v : Int) : Ty.u8.wrap v = ↑(BitVec.ofInt 8 v).toNat := wrap_u rfl rfl (by decide) v
theorem wrap_u16 (v : Int) : Ty.u16.wrap v = ↑(BitVec.ofInt 16 v).toNat :=
  wrap_u rfl rfl (by decide) v
theorem wrap_u32 (v : Int) : Ty.u32.wrap v = ↑(BitVec.ofInt 32 v).toNat :=
  wrap_u rfl rfl (by decide) v
theorem wrap_u64 (v : Int) : Ty.u64.wrap v = ↑(BitVec.ofInt 64 v).toNat :=
  wrap_u rfl rfl (by decide) v
theorem wrap_size (v : Int) : Ty.size.wrap v = ↑(BitVec.ofInt 64 v).toNat :=
  wrap_u rfl rfl (by decide) v
theorem wrap_ptr (v : Int) : (Ty.ptr c).wrap v = ↑(BitVec.ofInt 64 v).toNat :=
  wrap_u (t := .ptr c) rfl rfl (by simp) v

theorem ofInt_sub (a b : Int) : BitVec.ofInt w (a - b) = BitVec.ofInt w a - BitVec.ofInt w b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

-- Not proved by `rfl`: `simp` would apply it by definitional unfolding, which the kernel then
-- redoes on every term it rewrites.
theorem ofInt_toInt' (x : BitVec m) : BitVec.ofInt w x.toInt = x.signExtend w :=
  BitVec.eq_of_toNat_eq rfl

theorem ofInt_natCast_toNat' (x : BitVec m) : BitVec.ofInt w ↑x.toNat = x.setWidth w := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]

/-! An operator computes in a type at least as wide as `int`, which `decide` checks. Rewriting the
test in place instead makes the kernel recheck its `Decidable` instance against the whole run. -/

theorem E.arith_ok (h : arithOk t = true) :
    E.arith .wrapv op t x y = .ofOption (op.eval t x y) := by
  simp [E.arith, h]

/-- Under ISO C, an operation is undefined where its result overflows: `Op.overflows`, which the
lemmas below write on bit vectors. -/
theorem E.arith_iso (h : arithOk t = true) :
    E.arith .iso op t x y = if op.overflows t x y then .ub else .ofOption (op.eval t x y) := by
  simp [E.arith, h]

theorem E.neg_ok (h : arithOk t = true) : E.unary .wrapv false t v = .ok (t.wrap (-v)) := by
  simp [E.unary, h]

theorem E.neg_iso_u (h : arithOk t = true) (hs : t.signed = false) :
    E.unary .iso false t v = .ok (t.wrap (-v)) := by
  simp [E.unary, h, hs]

theorem E.neg_iso_s {t : Ty} (h : arithOk t = true) (hb : t.bits = w) (hs : t.signed = true)
    (x : BitVec w) :
    E.unary .iso false t x.toInt =
      if x = BitVec.intMin w then .ub else .ok (t.wrap (-x.toInt)) := by
  have hw : 0 < w := by subst hb; cases t <;> simp_all [arithOk, Ty.bits]
  have : x.toInt = -2 ^ (w - 1) ↔ x = BitVec.intMin w := by
    rw [← BitVec.toInt_inj, BitVec.toInt_intMin_of_pos hw]
  simp [E.unary, h, hs, Ty.min, hb, this]

theorem E.compl_ok (h : arithOk t = true) : E.unary d true t v = .ok (t.wrap (-v - 1)) := by
  simp [E.unary, h]

/-! What ISO C leaves undefined, on bit vectors: a signed result outside its type. -/

theorem Op.overflows_u (hs : t.signed = false) : Op.overflows op t x y = false := by
  simp [Op.overflows, hs]

section
variable {op : Op} {t : Ty}

@[simp] theorem Op.overflows_div : Op.overflows .div t x y = false := by simp [Op.overflows]
@[simp] theorem Op.overflows_mod : Op.overflows .mod t x y = false := by simp [Op.overflows]
@[simp] theorem Op.overflows_shr : Op.overflows .shr t x y = false := by simp [Op.overflows]
@[simp] theorem Op.overflows_and : Op.overflows .and t x y = false := by simp [Op.overflows]
@[simp] theorem Op.overflows_xor : Op.overflows .xor t x y = false := by simp [Op.overflows]
@[simp] theorem Op.overflows_or : Op.overflows .or t x y = false := by simp [Op.overflows]

end

section
variable {t : Ty} {w : Nat} (hb : t.bits = w) (hs : t.signed = true) (x y : BitVec w)
include hb hs

theorem Op.overflows_add_s : Op.overflows .add t x.toInt y.toInt = x.saddOverflow y := by
  simp only [Op.overflows, BitVec.saddOverflow, Ty.min, Ty.max, hs, hb]
  apply Bool.eq_iff_iff.mpr; simp; omega

theorem Op.overflows_sub_s : Op.overflows .sub t x.toInt y.toInt = x.ssubOverflow y := by
  simp only [Op.overflows, BitVec.ssubOverflow, Ty.min, Ty.max, hs, hb]
  apply Bool.eq_iff_iff.mpr; simp; omega

theorem Op.overflows_mul_s : Op.overflows .mul t x.toInt y.toInt = x.smulOverflow y := by
  simp only [Op.overflows, BitVec.smulOverflow, Ty.min, Ty.max, hs, hb]
  apply Bool.eq_iff_iff.mpr; simp; omega

end

/-- `x << n` of a signed `x` is undefined for a negative `x`, and for a count in range where the
product is outside the type. Only the upper bound is left: the product of a value that is not
negative is not negative. -/
theorem Op.overflows_shl_s {t : Ty} {w m : Nat} (hb : t.bits = w) (hs : t.signed = true)
    (hm : w < 2 ^ (m - 1)) (x : BitVec w) (y : BitVec m) :
    Op.overflows .shl t x.toInt y.toInt = (decide (x.toInt < 0) ||
      !decide (BitVec.ofNat m w ≤ y) && decide (2 ^ (w - 1) ≤ x.toInt * 2 ^ y.toNat)) := by
  have hc := count_s (w := w) y hm
  by_cases h : BitVec.ofNat m w ≤ y
  · have := hc.mpr h
    simp only [Op.overflows, Ty.min, Ty.max, hs, hb, h]
    apply Bool.eq_iff_iff.mpr; simp; omega
  · have : ¬(y.toInt < 0 ∨ (w : Int) ≤ y.toInt) := fun h' => h (hc.mp h')
    rw [← count_s_toNat y (by omega)]
    simp only [Op.overflows, Ty.min, Ty.max, hs, hb, h]
    apply Bool.eq_iff_iff.mpr
    have h2 : (0 : Int) ≤ 2 ^ y.toInt.toNat := Int.pow_nonneg (by omega)
    have : (0 : Int) ≤ 2 ^ (w - 1) := Int.pow_nonneg (by omega)
    by_cases hx : x.toInt < 0
    · simp [hx]
    · have : 0 ≤ x.toInt * 2 ^ y.toInt.toNat := Int.mul_nonneg (by omega) h2
      simp [hx]; omega

theorem Op.overflows_shl_s_u {t : Ty} {w m : Nat} (hb : t.bits = w) (hs : t.signed = true)
    (hm : w < 2 ^ (m - 1)) (x : BitVec w) (y : BitVec m) :
    Op.overflows .shl t x.toInt ↑y.toNat = (decide (x.toInt < 0) ||
      !decide (BitVec.ofNat m w ≤ y) && decide (2 ^ (w - 1) ≤ x.toInt * 2 ^ y.toNat)) := by
  have hc := count_u (w := w) y hm
  have h2 : (0 : Int) ≤ 2 ^ y.toNat := Int.pow_nonneg (by omega)
  have : (0 : Int) ≤ 2 ^ (w - 1) := Int.pow_nonneg (by omega)
  simp only [Op.overflows, Ty.min, Ty.max, hs, hb, Int.toNat_natCast]
  apply Bool.eq_iff_iff.mpr
  by_cases hx : x.toInt < 0
  · simp [hx]
  · have : 0 ≤ x.toInt * 2 ^ y.toNat := Int.mul_nonneg (by omega) h2
    have hc' : y < BitVec.ofNat m w ↔ y.toNat < w := by rw [← BitVec.not_le, ← hc]; omega
    simp [hx, hc']; omega

/-- A scalar's type passes `E.scalar`, which `decide` checks. -/
theorem E.scalar_ok (h : t.isAgg = false) : E.scalar t = .ok () := by
  simp [E.scalar, h]

/-- A well-typed operand passes `E.check`: the types are constants, which `simp` compares. -/
theorem E.check_true : E.check true = .ok () := rfl

/-- A constant within its type, which `decide` checks. -/
theorem E.const_ok (h : t.wrap v = v) : E.const t v = .ok (t.wrap v) := by
  simp [E.const, h]

/-- A constant of a signed type `t` of `w` bits, which C writes within the type. -/
theorem lit_s {t : Ty} (hb : t.bits = w) (hs : t.signed = true) (h : t.wrap v = v) :
    v = (BitVec.ofInt w v).toInt := by
  rw [← wrap_s hb hs, h]

theorem lit_u {t : Ty} (hb : t.bits = w) (hs : t.signed = false) (hn : t ≠ .bool)
    (h : t.wrap v = v) : v = ↑(BitVec.ofInt w v).toNat := by
  rw [← wrap_u hb hs hn, h]

/-! ### Tests the core does not need

Where C is undefined the printer tests first, and gives what the core's operation gives anyway:
these drop the test. -/

theorem toInt_neg_one (w : Nat) : (-1#(w+1)).toInt = -1 := by
  rw [BitVec.neg_one_eq_allOnes, BitVec.toInt_allOnes]; simp

theorem sdiv_neg_one' (x : BitVec w) : x.sdiv (-1#w) = -x := by
  rcases w with _ | w
  · simp [BitVec.of_length_zero]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, toInt_neg_one, Int.tdiv_neg, Int.tdiv_one, BitVec.toInt_neg]

theorem srem_neg_one' (x : BitVec w) : x.srem (-1#w) = 0#w := by
  rcases w with _ | w
  · simp [BitVec.of_length_zero]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, toInt_neg_one, Int.tmod_neg, Int.tmod_one]; simp

section
variable (x y : BitVec w)
theorem sdiv_guard_zero : (if y = 0#w then 0#w else x.sdiv y) = x.sdiv y := by
  split <;> simp_all [BitVec.sdiv_zero]
theorem srem_guard_zero : (if y = 0#w then x else x.srem y) = x.srem y := by
  split <;> simp_all
theorem sdiv_guard_neg_one : (if y = -1#w then -x else x.sdiv y) = x.sdiv y := by
  split <;> simp_all [sdiv_neg_one']
theorem srem_guard_neg_one : (if y = -1#w then 0#w else x.srem y) = x.srem y := by
  split <;> simp_all [srem_neg_one']
theorem udiv_guard_zero : (if y = 0#w then 0#w else x / y) = x / y := by
  split <;> simp_all
theorem umod_guard_zero : (if y = 0#w then x else x % y) = x % y := by
  split <;> simp_all
end

/-! ### The Lean side

CStyle writes a signed constant `7` as `{ toUInt32 := 7 }`: these make it Lean's `7`. -/

theorem Int8.ofUInt8_ofNat (n : Nat) :
    Int8.ofUInt8 (no_index (OfNat.ofNat n)) = OfNat.ofNat n := rfl
theorem Int16.ofUInt16_ofNat (n : Nat) :
    Int16.ofUInt16 (no_index (OfNat.ofNat n)) = OfNat.ofNat n := rfl
theorem Int32.ofUInt32_ofNat (n : Nat) :
    Int32.ofUInt32 (no_index (OfNat.ofNat n)) = OfNat.ofNat n := rfl
theorem Int64.ofUInt64_ofNat (n : Nat) :
    Int64.ofUInt64 (no_index (OfNat.ofNat n)) = OfNat.ofNat n := rfl

/-! Not proved by `rfl`: `simp` would apply them as definitional unfolding, and then reduce the
`Decidable` instance of a comparison it exposes, unfolding large constants one step at a time. -/

theorem run_pure' (x : α) : (pure x : Id α).run = x := id rfl

/-- A Lean function's branches return tuples: these take them apart. -/
theorem Id.run_ite (c : Prop) [Decidable c] (a b : Id α) :
    (if c then a else b).run = if c then a.run else b.run := by
  by_cases c <;> simp_all
theorem Prod.fst_ite' (c : Prop) [Decidable c] (a b : α × β) :
    (if c then a else b).1 = if c then a.1 else b.1 := by
  by_cases c <;> simp_all
theorem Prod.snd_ite' (c : Prop) [Decidable c] (a b : α × β) :
    (if c then a else b).2 = if c then a.2 else b.2 := by
  by_cases c <;> simp_all

/-! Shifts by a count of bits become shifts by a number, the count modulo the width: Lean's
shifts take the count modulo the width with `%` or `smod`, and the printer with a mask. -/

theorem smod_toNat {w d : Nat} (y : BitVec w) (hd : (BitVec.ofNat w d).toInt = d) (h0 : 0 < d)
    (hdvd : d ∣ 2 ^ w) : (y.smod (BitVec.ofNat w d)).toNat = y.toNat % d := by
  have hi := @BitVec.toInt_smod w y (BitVec.ofNat w d)
  rw [hd, Int.fmod_eq_emod_of_nonneg _ (by omega)] at hi
  have hnn : 0 ≤ (y.smod (BitVec.ofNat w d)).toInt := by
    rw [hi]; exact Int.emod_nonneg _ (by omega)
  rw [← count_s_toNat _ hnn, hi]
  have : y.toInt % (d : Int) = (y.toNat : Int) % d := by
    have hd2 : (d : Int) ∣ (2 ^ w : Int) := by exact_mod_cast hdvd
    rw [← Int.emod_emod_of_dvd y.toInt hd2]
    push_cast; rw [BitVec.toInt_emod_two_pow]
  rw [this]; omega

theorem smod_toNat' {w d : Nat} (y : BitVec w) (hd : (BitVec.ofNat w d).toInt = d) (h0 : 0 < d)
    (hdvd : d ∣ 2 ^ w) : (y.smod (no_index (OfNat.ofNat d))).toNat = y.toNat % d :=
  smod_toNat y hd h0 hdvd

theorem toNat_and_mask {w : Nat} (y : BitVec w) (k : Nat) (hk : 2 ^ k < 2 ^ w) :
    (y &&& BitVec.ofNat w (2 ^ k - 1)).toNat = y.toNat % 2 ^ k := by
  have := Nat.one_le_two_pow (n := k)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_and_1 (y : BitVec w) (hw : 2 ^ 1 < 2 ^ w) :
    (y &&& BitVec.ofNat w 1).toNat = y.toNat % 2 :=
  toNat_and_mask y 1 hw

theorem toNat_and_3 (y : BitVec w) (hw : 2 ^ 2 < 2 ^ w) :
    (y &&& BitVec.ofNat w 3).toNat = y.toNat % 4 :=
  toNat_and_mask y 2 hw

theorem toNat_and_7 (y : BitVec w) (hw : 2 ^ 3 < 2 ^ w) :
    (y &&& BitVec.ofNat w 7).toNat = y.toNat % 8 :=
  toNat_and_mask y 3 hw

theorem toNat_and_15 (y : BitVec w) (hw : 2 ^ 4 < 2 ^ w) :
    (y &&& BitVec.ofNat w 15).toNat = y.toNat % 16 :=
  toNat_and_mask y 4 hw

theorem toNat_and_31 (y : BitVec w) (hw : 2 ^ 5 < 2 ^ w) :
    (y &&& BitVec.ofNat w 31).toNat = y.toNat % 32 :=
  toNat_and_mask y 5 hw

theorem toNat_and_63 (y : BitVec w) (hw : 2 ^ 6 < 2 ^ w) :
    (y &&& BitVec.ofNat w 63).toNat = y.toNat % 64 :=
  toNat_and_mask y 6 hw

/-- A count's low bits, which a shift reads, are the same after it is widened. -/
theorem toNat_signExtend_mod (x : BitVec w) (hd : d ∣ 2 ^ w) (hv : w ≤ v) :
    (x.signExtend v).toNat % d = x.toNat % d := by
  have h3 : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt h3)]
  split
  · have h1 : d ∣ 2 ^ v := Nat.dvd_trans hd (Nat.pow_dvd_pow 2 hv)
    rw [Nat.add_mod, Nat.sub_mod_eq_zero_of_mod_eq
      (by rw [Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd hd])]
    simp
  · simp

theorem toNat_setWidth_mod (x : BitVec w) (hd : d ∣ 2 ^ v) :
    (x.setWidth v).toNat % d = x.toNat % d := by
  rw [BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ hd]

/-! C computes in `int` and stores the low bits; Lean computes in the narrow type. Truncation
goes into ring and bit operations, so the two meet. -/

theorem setWidth_sub' (x y : BitVec w) (h : i ≤ w) :
    (x - y).setWidth i = x.setWidth i - y.setWidth i := by
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ h, BitVec.setWidth_neg_of_le h,
    ← BitVec.sub_eq_add_neg]

theorem setWidth_signExtend (x : BitVec w) (hk : k ≤ w) (hv : w ≤ v) :
    (x.signExtend v).setWidth k = x.setWidth k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have h3 : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt h3)]
  split
  · have h1 : 2 ^ k ∣ 2 ^ v := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.add_mod, Nat.sub_mod_eq_zero_of_mod_eq
      (by rw [Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk)])]
    simp
  · rfl

/-- A zero-extended value, widened as signed, is zero-extended. -/
theorem signExtend_setWidth (x : BitVec w) (h : w < v) :
    (x.setWidth v).signExtend u = x.setWidth u := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · rw [BitVec.setWidth_setWidth (by omega)]
  · rw [BitVec.msb_eq_getLsbD_last]
    simp [BitVec.getLsbD_setWidth]
    intro h'
    exact BitVec.getLsbD_of_ge x _ (by omega)

/-- Zero-extended values compare as signed ones as they do unsigned. -/
theorem toInt_setWidth_lt (x : BitVec w) (h : w < v) : (x.setWidth v).toInt = x.toNat := by
  rw [BitVec.toInt_setWidth]
  have hx := x.isLt
  have h2 : 2 ^ w ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ v = 2 * 2 ^ (v - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  generalize 2 ^ v = N at *
  generalize 2 ^ (v - 1) = M at *
  generalize 2 ^ w = K at *
  rw [Int.bmod_def]
  have : (x.toNat : Int) % (N : Int) = x.toNat := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this]; split <;> omega
theorem slt_setWidth (x y : BitVec w) (h : w < v) :
    (x.setWidth v).slt (y.setWidth v) = decide (x.toNat < y.toNat) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, toInt_setWidth_lt _ h, toInt_setWidth_lt _ h]; simp
theorem sle_setWidth (x y : BitVec w) (h : w < v) :
    (x.setWidth v).sle (y.setWidth v) = decide (x.toNat ≤ y.toNat) := by
  rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, toInt_setWidth_lt _ h, toInt_setWidth_lt _ h]; simp

/-! The same against a constant: C's `x < 200` on a `uint8_t` is Lean's. The constant's value as
`int` is checked by `decide`. -/

theorem slt_setWidth_ofNat (x : BitVec w) (h : w < v) (hc : (BitVec.ofNat v c).toInt = c) :
    (x.setWidth v).slt (BitVec.ofNat v c) = decide (x.toNat < c) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, toInt_setWidth_lt _ h, hc]; simp
theorem sle_setWidth_ofNat (x : BitVec w) (h : w < v) (hc : (BitVec.ofNat v c).toInt = c) :
    (x.setWidth v).sle (BitVec.ofNat v c) = decide (x.toNat ≤ c) := by
  rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, toInt_setWidth_lt _ h, hc]; simp
theorem ofNat_slt_setWidth (x : BitVec w) (h : w < v) (hc : (BitVec.ofNat v c).toInt = c) :
    (BitVec.ofNat v c).slt (x.setWidth v) = decide (c < x.toNat) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, toInt_setWidth_lt _ h, hc]; simp
theorem ofNat_sle_setWidth (x : BitVec w) (h : w < v) (hc : (BitVec.ofNat v c).toInt = c) :
    (BitVec.ofNat v c).sle (x.setWidth v) = decide (c ≤ x.toNat) := by
  rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, toInt_setWidth_lt _ h, hc]; simp

/-! A sign-extended value compares with a constant as the narrow value does with the constant's
low bits, when they are the same number: C's `7 <= y` on an `int8_t` is Lean's. -/

theorem slt_signExtend_ofNat (x : BitVec w) (h : w ≤ v)
    (hc : (BitVec.ofNat v c).toInt = (BitVec.ofNat w c).toInt) :
    (x.signExtend v).slt (BitVec.ofNat v c) = x.slt (BitVec.ofNat w c) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, BitVec.slt_iff_toInt_lt,
    BitVec.toInt_signExtend_of_le h, hc]
theorem sle_signExtend_ofNat (x : BitVec w) (h : w ≤ v)
    (hc : (BitVec.ofNat v c).toInt = (BitVec.ofNat w c).toInt) :
    (x.signExtend v).sle (BitVec.ofNat v c) = x.sle (BitVec.ofNat w c) := by
  rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, BitVec.sle_iff_toInt_le,
    BitVec.toInt_signExtend_of_le h, hc]
theorem ofNat_slt_signExtend (x : BitVec w) (h : w ≤ v)
    (hc : (BitVec.ofNat v c).toInt = (BitVec.ofNat w c).toInt) :
    (BitVec.ofNat v c).slt (x.signExtend v) = (BitVec.ofNat w c).slt x := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, BitVec.slt_iff_toInt_lt,
    BitVec.toInt_signExtend_of_le h, hc]
theorem ofNat_sle_signExtend (x : BitVec w) (h : w ≤ v)
    (hc : (BitVec.ofNat v c).toInt = (BitVec.ofNat w c).toInt) :
    (BitVec.ofNat v c).sle (x.signExtend v) = (BitVec.ofNat w c).sle x := by
  rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, BitVec.sle_iff_toInt_le,
    BitVec.toInt_signExtend_of_le h, hc]

/-- C stores the low bits of the branch it took; Lean takes the branch of low bits. -/
theorem setWidth_ite (c : Prop) [Decidable c] (x y : BitVec w) :
    (if c then x else y).setWidth v = if c then x.setWidth v else y.setWidth v := by
  split <;> rfl

/-! A truth value the program computes is one bit; Lean's is a `Bool`. -/

theorem ofBool_ite (c : Prop) [Decidable c] (x y : Bool) :
    (if c then BitVec.ofBool x else BitVec.ofBool y) = BitVec.ofBool (if c then x else y) := by
  by_cases c <;> simp_all
theorem ite_zero_ofBool (c : Prop) [Decidable c] (y : Bool) :
    (if c then 0#1 else BitVec.ofBool y) = BitVec.ofBool (if c then false else y) := by
  by_cases c <;> simp_all
theorem ite_ofBool_zero (c : Prop) [Decidable c] (x : Bool) :
    (if c then BitVec.ofBool x else 0#1) = BitVec.ofBool (if c then x else false) := by
  by_cases c <;> simp_all
theorem ite_one_ofBool (c : Prop) [Decidable c] (y : Bool) :
    (if c then 1#1 else BitVec.ofBool y) = BitVec.ofBool (if c then true else y) := by
  by_cases c <;> simp_all
theorem ite_ofBool_one (c : Prop) [Decidable c] (x : Bool) :
    (if c then BitVec.ofBool x else 1#1) = BitVec.ofBool (if c then x else true) := by
  by_cases c <;> simp_all
theorem ofBool_eq_ofBool (a b : Bool) : BitVec.ofBool a = BitVec.ofBool b ↔ a = b := by
  cases a <;> cases b <;> simp
theorem ofBool_eq_one (b : Bool) : BitVec.ofBool b = 1#1 ↔ b = true := by
  cases b <;> simp

/-- A count the printer bounded by a mask, plus a constant, needs no reduction by the width. -/
theorem mod_mod_small (n : Nat) (ha : 0 < a) (h : a ≤ b) : n % a % b = n % a :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ ha) h)

theorem mod_add_mod_small (n : Nat) (ha : 0 < a) (h : a + c ≤ b) : (n % a + c) % b = n % a + c :=
  Nat.mod_eq_of_lt (by have := Nat.mod_lt n ha; omega)

/-- Lean's extreme constants, as bits. -/
theorem intMax_eq (w : Nat) : BitVec.intMax w = BitVec.ofNat w (2 ^ (w - 1) - 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_intMax]
  have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.one_le_two_pow (n := w - 1)
  rw [Nat.mod_eq_of_lt]; cases w <;> simp_all [Nat.pow_succ] <;> omega
theorem intMin_eq (w : Nat) : BitVec.intMin w = BitVec.ofNat w (2 ^ (w - 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_intMin]

/-- A negative constant as its bits. -/
theorem neg_ofNat (n : Nat) : -(BitVec.ofNat w n) = BitVec.ofNat w (2 ^ w - n % 2 ^ w) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]

theorem neg_sub_one (x : BitVec w) : -x - 1#w = ~~~x := by
  rw [BitVec.neg_eq_not_add, BitVec.add_sub_cancel]

/-- A Lean function's branches, as bits. -/
theorem UInt8.toBitVec_ite (c : Prop) [Decidable c] (a b : UInt8) :
    (if c then a else b).toBitVec = if c then a.toBitVec else b.toBitVec := by
  by_cases c <;> simp_all
theorem UInt16.toBitVec_ite (c : Prop) [Decidable c] (a b : UInt16) :
    (if c then a else b).toBitVec = if c then a.toBitVec else b.toBitVec := by
  by_cases c <;> simp_all
theorem UInt32.toBitVec_ite (c : Prop) [Decidable c] (a b : UInt32) :
    (if c then a else b).toBitVec = if c then a.toBitVec else b.toBitVec := by
  by_cases c <;> simp_all
theorem UInt64.toBitVec_ite (c : Prop) [Decidable c] (a b : UInt64) :
    (if c then a else b).toBitVec = if c then a.toBitVec else b.toBitVec := by
  by_cases c <;> simp_all
theorem Int8.toBitVec_ite (c : Prop) [Decidable c] (a b : Int8) :
    (if c then a else b).toBitVec = if c then a.toBitVec else b.toBitVec := by
  by_cases c <;> simp_all
theorem Int16.toBitVec_ite (c : Prop) [Decidable c] (a b : Int16) :
    (if c then a else b).toBitVec = if c then a.toBitVec else b.toBitVec := by
  by_cases c <;> simp_all
theorem Int32.toBitVec_ite (c : Prop) [Decidable c] (a b : Int32) :
    (if c then a else b).toBitVec = if c then a.toBitVec else b.toBitVec := by
  by_cases c <;> simp_all
theorem Int64.toBitVec_ite (c : Prop) [Decidable c] (a b : Int64) :
    (if c then a else b).toBitVec = if c then a.toBitVec else b.toBitVec := by
  by_cases c <;> simp_all

/-! ### Runs -/

/-- `r` is `a`, or ran out of fuel: a run that ends ends with `a`, and none is undefined. -/
def Res.agrees (r : Res α) (a : α) : Prop := r = .ok a ∨ r = .fuel

@[simp] theorem Res.agrees_ok : (Res.ok b).agrees a ↔ b = a := by simp [Res.agrees]
@[simp] theorem Res.agrees_ub : (Res.ub : Res α).agrees a ↔ False := by simp [Res.agrees]
@[simp] theorem Res.agrees_outside : (Res.outside : Res α).agrees a ↔ False := by simp [Res.agrees]
@[simp] theorem Res.agrees_fuel : (Res.fuel : Res α).agrees a := by simp [Res.agrees]
/-- A run that agrees with `a` under ISO C agrees with it with `-fwrapv` (see `Fn.run_iso_le`). -/
theorem Res.agrees_of_le {r s : Res α} (h : r.le s) (ha : r.agrees a) : s.agrees a := by
  rcases h with rfl | rfl
  · simp [Res.agrees] at ha
  · exact ha

@[simp] theorem Res.agrees_ite (c : Prop) [Decidable c] (r s : Res α) :
    (if c then r else s).agrees a ↔ (c → r.agrees a) ∧ (¬c → s.agrees a) := by
  by_cases c <;> simp_all

/-- Two values merge into one, an `if` between bit vectors. -/
theorem Res.ite_ok_ok (c : Prop) [Decidable c] (a b : Int) :
    (if c then Res.ok a else Res.ok b) = Res.ok (if c then a else b) := by
  by_cases c <;> simp_all
/-- Where control goes, what follows runs in each case. -/
theorem Res.ite_bind (c : Prop) [Decidable c] (r s : Res α) (f : α → Res β) :
    ((if c then r else s) >>= f) = if c then r >>= f else s >>= f := by
  by_cases c <;> simp_all
theorem Res.ite_ub_bind (c : Prop) [Decidable c] (r : Res α) (f : α → Res β) :
    ((if c then Res.ub else r) >>= f) = if c then .ub else r >>= f := by
  by_cases c <;> simp_all
theorem Res.ite_bind_ub (c : Prop) [Decidable c] (r : Res α) (f : α → Res β) :
    ((if c then r else Res.ub) >>= f) = if c then r >>= f else .ub := by
  by_cases c <;> simp_all
/-! A result in normal form is `if bad then .ub else .ok v`: undefined exactly when `bad`. -/

theorem Res.ite_ok_guard (p r : Prop) [Decidable p] [Decidable r] (a c : Int) :
    (if p then Res.ok a else if r then Res.ub else Res.ok c) =
      if ¬p ∧ r then Res.ub else Res.ok (if p then a else c) := by
  by_cases p <;> by_cases r <;> simp_all
theorem Res.ite_guard_ok (p r : Prop) [Decidable p] [Decidable r] (a c : Int) :
    (if p then (if r then Res.ub else Res.ok c) else Res.ok a) =
      if p ∧ r then Res.ub else Res.ok (if p then c else a) := by
  by_cases p <;> by_cases r <;> simp_all
theorem Res.ite_guard_guard (p r s : Prop) [Decidable p] [Decidable r] [Decidable s] (c d : Int) :
    (if p then (if r then Res.ub else Res.ok c) else if s then Res.ub else Res.ok d) =
      if p ∧ r ∨ ¬p ∧ s then Res.ub else Res.ok (if p then c else d) := by
  by_cases p <;> by_cases r <;> by_cases s <;> simp_all
theorem Res.guard_guard (r s : Prop) [Decidable r] [Decidable s] (c : Res α) :
    (if r then Res.ub else if s then Res.ub else c) = if r ∨ s then Res.ub else c := by
  by_cases r <;> by_cases s <;> simp_all
theorem Res.ite_ub_ok (p : Prop) [Decidable p] (a : α) :
    (if p then Res.ok a else Res.ub) = if ¬p then Res.ub else Res.ok a := by
  by_cases p <;> simp_all

theorem toInt_eq_iff (x : BitVec w) (h : c.bmod (2 ^ w) = c) :
    x.toInt = c ↔ x = BitVec.ofInt w c := by
  rw [← BitVec.toInt_inj, BitVec.toInt_ofInt, h]

theorem Res.ofOption_ite (c : Prop) [Decidable c] (a : α) :
    Res.ofOption (if c then none else some a) = if c then .ub else .ok a := by
  by_cases c <;> simp_all

/-! ### Lean values as the semantics has them -/

/-- A Lean scalar as the integer the semantics holds for it, written through its bits. -/
class CVal (α : Type) where
  val : α → Int

instance : CVal UInt8 := ⟨fun x => ↑x.toBitVec.toNat⟩
instance : CVal UInt16 := ⟨fun x => ↑x.toBitVec.toNat⟩
instance : CVal UInt32 := ⟨fun x => ↑x.toBitVec.toNat⟩
instance : CVal UInt64 := ⟨fun x => ↑x.toBitVec.toNat⟩
instance : CVal Int8 := ⟨fun x => x.toBitVec.toInt⟩
instance : CVal Int16 := ⟨fun x => x.toBitVec.toInt⟩
instance : CVal Int32 := ⟨fun x => x.toBitVec.toInt⟩
instance : CVal Int64 := ⟨fun x => x.toBitVec.toInt⟩
instance : CVal Bool := ⟨fun b => ↑(BitVec.ofBool b).toNat⟩

theorem CVal.val_u8 (x : UInt8) : CVal.val x = ↑x.toBitVec.toNat := rfl
theorem CVal.val_u16 (x : UInt16) : CVal.val x = ↑x.toBitVec.toNat := rfl
theorem CVal.val_u32 (x : UInt32) : CVal.val x = ↑x.toBitVec.toNat := rfl
theorem CVal.val_u64 (x : UInt64) : CVal.val x = ↑x.toBitVec.toNat := rfl
theorem CVal.val_i8 (x : Int8) : CVal.val x = x.toBitVec.toInt := rfl
theorem CVal.val_i16 (x : Int16) : CVal.val x = x.toBitVec.toInt := rfl
theorem CVal.val_i32 (x : Int32) : CVal.val x = x.toBitVec.toInt := rfl
theorem CVal.val_i64 (x : Int64) : CVal.val x = x.toBitVec.toInt := rfl
theorem CVal.val_bool (b : Bool) : CVal.val b = ↑(BitVec.ofBool b).toNat := rfl

theorem natCast_toNat_inj (x y : BitVec w) : (↑x.toNat : Int) = ↑y.toNat ↔ x = y := by
  rw [Int.ofNat_inj, BitVec.toNat_inj]

end CStyle.CAst

/-- Runs a loop-free printed program without calls symbolically, on bit vectors (see
`csem_prove`). -/
syntax "csem_run" : tactic

/-- Rewrites what `csem_run` leaves, with the Lean function's definition unfolded, into bit vectors
on both sides: Lean's operations, its shift counts and the printer's tests in one form. -/
syntax "csem_norm" : tactic

/-- Proves what `csem_run` leaves, with the Lean function's definition unfolded: `csem_norm`, then
`grind`, which the kernel checks. -/
syntax "csem_close" : tactic

/-- Proves that a run of a loop-free printed program, without calls, agrees with a Lean function:
runs the program on bit vectors, rewrites both sides into the same operations on them, and closes
what is left, that it is never undefined and gives the same results, with `grind`. Every step is
checked by the kernel; nothing is evaluated natively. The Lean function's definition must be
unfolded first. -/
syntax "csem_prove" : tactic

macro_rules
  | `(tactic| csem_prove) => `(tactic| (csem_run; csem_close))

open CStyle.CAst in
macro_rules
  | `(tactic| csem_run) => `(tactic| (
    simp (config := { maxSteps := 2000000 }) (disch := decide) only [
      CVal.val_u8, CVal.val_u16, CVal.val_u32, CVal.val_u64, CVal.val_i8, CVal.val_i16,
      CVal.val_i32, CVal.val_i64, CVal.val_bool,
      Fn.run, S.exec, E.eval, E.const_ok, E.check_true, E.scalar_ok, Ty.isAgg, List.any_cons,
      List.any_nil, Option.any_some,
      Option.any_none, Bool.or_false, Bool.false_or, E.ty, Store.getTyped, beq_self_eq_true,
      Bool.and_true, Bool.true_and, Bool.or_true, Bool.true_or, E.evalList, Arg.eval, Store.get,
      Store.set, Store.push,
      Store.close,
      valOf, setVal, arrOf, setArrOf, CStyle.CAst.cond, inBlock, writeBack, S.execCases,
      S.execSteps,
      List.length_cons, List.length_nil, List.length_append, List.zipWith_cons_cons,
      List.zipWith_nil_right, Option.map_map, BitVec.setWidth_eq, BitVec.signExtend_eq,
      List.mapM_cons, List.mapM_nil, List.drop_zero, List.drop_succ_cons, List.mem_cons,
      List.not_mem_nil, Nat.sub_self, Nat.add_sub_cancel,
      Option.some_or, Option.none_or, Option.map_some, Option.map_none, Option.map_eq_map,
      Res.pure_eq, Res.ok_bind, Res.ub_bind, Res.fuel_bind, Res.outside_bind, Res.ofOption_some,
      Res.ofOption_none,
      Res.ite_ok_ok, Res.ite_ub_bind, Res.ite_bind_ub, Res.ite_bind, Res.ofOption_ite,
      Res.ite_ok_guard,
      Res.ite_guard_ok, Res.ite_guard_guard, Res.guard_guard, Res.ite_ub_ok,
      Res.agrees_ite, Res.agrees_ok, Res.agrees_ub, Res.agrees_fuel, Res.agrees_outside,
      E.arith_ok, E.neg_ok, E.compl_ok, Ty.bits, Ty.signed, Ty.min,
      E.arith_iso, E.neg_iso_u, E.neg_iso_s, Op.overflows_u, Op.overflows_div, Op.overflows_mod,
      Op.overflows_shr, Op.overflows_and, Op.overflows_xor, Op.overflows_or, Op.overflows_add_s,
      Op.overflows_sub_s, Op.overflows_mul_s, Op.overflows_shl_s, Op.overflows_shl_s_u,
      Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      wrap_i8, wrap_i16, wrap_i32, wrap_i64, wrap_u8, wrap_u16, wrap_u32, wrap_u64, wrap_bool,
      BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_neg, ofInt_sub, BitVec.ofInt_toInt,
      ofInt_natCast_toNat, ofInt_toInt', ofInt_natCast_toNat',
      add_s, sub_s, mul_s, div_s, mod_s, and_s, xor_s, or_s,
      add_u, sub_u, mul_u, div_u, mod_u, and_u, xor_u, or_u,
      shl_s_s, shl_s_u, shl_u_s, shl_u_u, shr_s_s, shr_s_u, shr_u_s, shr_u_u,
      cmp_lt_s, cmp_le_s, cmp_gt_s, cmp_ge_s, cmp_eq_s, cmp_ne_s,
      cmp_lt_u, cmp_le_u, cmp_gt_u, cmp_ge_u, cmp_eq_u, cmp_ne_u,
      toInt_eq_zero', natCast_toNat_eq_zero, toInt_eq_iff, ofBool_eq_zero,
      ite_toInt, ite_toNat, ite_one_zero, ite_zero_one, ite_zero_toNat, ite_one_toNat,
      Prod.mk.injEq, Option.some.injEq, List.cons.injEq, Globals.mk.injEq, Store.mk.injEq,
      BitVec.toInt_inj, natCast_toNat_inj,
      ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, not_false_eq_true,
      not_true_eq_false, Bool.false_eq_true, Bool.not_eq_true, decide_not, Bool.not_not,
      decide_true,
      decide_false, Bool.not_true, Bool.not_false,
      Decidable.not_not, beq_iff_eq, bne_iff_ne, reduceCtorEq, and_true, true_and, and_self,
      String.reduceBEq, String.reduceEq, Nat.reducePow, Nat.reduceSub, Nat.reduceLT,
      Nat.reduceLeDiff, eq_self_iff_true, Nat.le_refl]))

open CStyle.CAst in
macro_rules
  | `(tactic| csem_close) => `(tactic| (csem_norm; first
    | done
    -- A bound, so that a goal `grind` cannot close fails rather than taking the machine's memory.
    | set_option maxHeartbeats 100000 in grind [BitVec.toInt_lt, BitVec.le_toInt, BitVec.isLt]))

open CStyle.CAst in
macro_rules
  | `(tactic| csem_norm) => `(tactic| (
    try simp only [run_pure', CStyle.CCast.cast, CStyle.CCond.isTrue_bool, id_eq,
      bne, dite_eq_ite, Id.run_ite, Prod.fst_ite', Prod.snd_ite', cond_eq_ite,
      Int8.ofUInt8_ofNat, Int16.ofUInt16_ofNat, Int32.ofUInt32_ofNat, Int64.ofUInt64_ofNat]
    try simp only [int_toBitVec_meta, UInt8.toBitVec_ite, UInt16.toBitVec_ite, UInt32.toBitVec_ite,
      UInt64.toBitVec_ite, Int8.toBitVec_ite, Int16.toBitVec_ite, Int32.toBitVec_ite,
      Int64.toBitVec_ite]
    -- The tests before `-1` becomes its bits.
    try simp only [BitVec.ofInt_ofNat, sdiv_guard_zero, srem_guard_zero, sdiv_guard_neg_one,
      srem_guard_neg_one, udiv_guard_zero, umod_guard_zero]
    try simp (disch := decide) only [BitVec.ofInt_ofNat, BitVec.shiftLeft_eq',
      BitVec.ushiftRight_eq', BitVec.sshiftRight_eq', BitVec.toNat_umod, BitVec.toNat_ofNat,
      smod_toNat, smod_toNat', BitVec.ofNat_eq_ofNat, UInt8.toBitVec_ofNat, UInt16.toBitVec_ofNat,
      UInt32.toBitVec_ofNat, UInt64.toBitVec_ofNat, Int8.toBitVec_ofNat, Int16.toBitVec_ofNat,
      Int32.toBitVec_ofNat, Int64.toBitVec_ofNat, BitVec.le_def, BitVec.lt_def,
      toNat_and_1, toNat_and_3, toNat_and_7, toNat_and_15, Nat.mod_mod_of_dvd, BitVec.toNat_add,
      mod_mod_small, mod_add_mod_small,
      ofBool_ite, ite_zero_ofBool, ite_ofBool_zero, ite_one_ofBool, ite_ofBool_one,
      ofBool_eq_ofBool,
      ofBool_eq_zero, ofBool_eq_one, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff, Bool.ite_eq_true_distrib, Bool.ite_eq_false_distrib,
      Bool.decide_eq_false, Bool.decide_eq_true, toNat_and_31, toNat_and_63, neg_sub_one,
      sdiv_guard_zero, srem_guard_zero, sdiv_guard_neg_one, srem_guard_neg_one, udiv_guard_zero,
      umod_guard_zero, BitVec.toInt_inj, natCast_toNat_inj, Nat.reducePow, Nat.reduceMod,
      toNat_signExtend_mod, toNat_setWidth_mod, neg_ofNat, Int.reducePow, Nat.reduceSub,
      BitVec.or_eq_zero_iff, BitVec.reduceEq, BitVec.reduceNeg, Nat.reduceLeDiff, and_true,
      true_and,
      BitVec.signExtend_eq_setWidth_of_le, BitVec.reduceSetWidth, BitVec.reduceSignExtend,
      BitVec.setWidth_add, BitVec.setWidth_mul, setWidth_sub', BitVec.setWidth_neg_of_le,
      BitVec.setWidth_or, BitVec.setWidth_and, BitVec.setWidth_xor, BitVec.setWidth_not,
      BitVec.setWidth_setWidth_of_le, setWidth_signExtend, BitVec.setWidth_eq, signExtend_setWidth,
      slt_setWidth, sle_setWidth, slt_setWidth_ofNat, sle_setWidth_ofNat, ofNat_slt_setWidth,
      ofNat_sle_setWidth, slt_signExtend_ofNat, sle_signExtend_ofNat, ofNat_slt_signExtend,
      ofNat_sle_signExtend, setWidth_ite, intMax_eq, intMin_eq, BitVec.shiftLeft_zero,
      BitVec.ushiftRight_zero, BitVec.sshiftRight_zero,
      Bool.not_eq_eq_eq_not, Bool.not_false, Bool.not_true, decide_eq_false_iff_not,
      decide_eq_true_eq, Bool.not_eq_true, Bool.not_eq_false, decide_not, Bool.not_not,
      Decidable.not_not, ne_eq,
      and_false, false_and, or_false, false_or]
    -- What ISO C leaves undefined, as bounds on the operands' values, which `grind` compares
    -- with the bounds of their types, and which constants decide.
    try simp (disch := decide) only [BitVec.saddOverflow, BitVec.ssubOverflow, BitVec.smulOverflow,
      BitVec.toInt_signExtend_of_le, toInt_setWidth_lt, BitVec.reduceToInt, BitVec.reduceAdd,
      BitVec.reduceSub, BitVec.reduceMul, BitVec.reduceNeg, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceNeg, Int.reducePow,
      Int.reduceLT, Int.reduceLE, Nat.reduceSub, Nat.reducePow, ge_iff_le, or_false, false_or,
      and_false, false_and, or_self]))

end
