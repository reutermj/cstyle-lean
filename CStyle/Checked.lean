module

public import CStyle
public import CStyle.CSemLaws

/-!
# Checked operations

The meanings the core gives to what C leaves undefined, as ordinary functions whose C is defined
everywhere in ISO C: division by zero is 0, the remainder by zero is the dividend, a shift count is
taken modulo the width, and signed arithmetic wraps. Code that wants one of these meanings calls the
function, and the printed C is the call, not a guard the printer adds.

Each function's body makes the test the printer makes for the operation today, with the signed
cases computed in unsigned arithmetic, where C wraps, and converted back, which keeps the low bits
on the targets of the core. The theorems below say what each computes: the core's operator. The printed C
is proved free of undefined behaviour under ISO C in `CStyleTest/Checked.lean`, which also compares
it, compiled without `-fwrapv`, with these operators on the edge cases.

They are for `int32_t`, `int64_t`, `uint32_t` and `uint64_t`; narrower operands convert to these.
Shift counts are `uint32_t`.

An index out of bounds is not among them: the source cannot name the length of an array parameter,
so a function cannot test an index against it.
-/

public section

-- Their C is what the source says: `c_source%` refuses any of them it would add a test to.
set_option printed.strict true

/-! ## Division by zero is 0, `INT_MIN / -1` wraps -/

uint32_t div_or_zero_u32(uint32_t a, uint32_t b) { return b == 0 ? 0 : a / b; }
uint64_t div_or_zero_u64(uint64_t a, uint64_t b) { return b == 0 ? 0 : a / b; }

-- Each divisor is outside 0 and -1 as an interval the printer follows, so it prints no test of
-- its own.
int32_t div_or_zero_i32(int32_t a, int32_t b) {
  return b > 0 ? a / b : b < -1 ? a / b : b == 0 ? 0 : (int32_t)(0u - (uint32_t)a);
}
int64_t div_or_zero_i64(int64_t a, int64_t b) {
  return b > 0 ? a / b : b < -1 ? a / b : b == 0 ? 0 : (int64_t)(0u - (uint64_t)a);
}

/-! ## The remainder by zero is the dividend, `INT_MIN % -1` is 0 -/

uint32_t rem_or_dividend_u32(uint32_t a, uint32_t b) { return b == 0 ? a : a % b; }
uint64_t rem_or_dividend_u64(uint64_t a, uint64_t b) { return b == 0 ? a : a % b; }

int32_t rem_or_dividend_i32(int32_t a, int32_t b) {
  return b > 0 ? a % b : b < -1 ? a % b : b == 0 ? a : 0;
}
int64_t rem_or_dividend_i64(int64_t a, int64_t b) {
  return b > 0 ? a % b : b < -1 ? a % b : b == 0 ? a : 0;
}

/-! ## Shift counts modulo the width

`>>` of a negative value is arithmetic, which C leaves to the implementation and the core pins. -/

uint32_t shl_mod_u32(uint32_t a, uint32_t n) { return a << (n & 31); }
uint64_t shl_mod_u64(uint64_t a, uint32_t n) { return a << (n & 63); }
uint32_t shr_mod_u32(uint32_t a, uint32_t n) { return a >> (n & 31); }
uint64_t shr_mod_u64(uint64_t a, uint32_t n) { return a >> (n & 63); }
int32_t shr_mod_i32(int32_t a, uint32_t n) { return a >> (n & 31); }
int64_t shr_mod_i64(int64_t a, uint32_t n) { return a >> (n & 63); }

/-! ## Signed arithmetic that wraps

The core's `+`, `-`, `*`, unary `-` and `<<` on signed operands, which overflow in C: computed on
the unsigned type of the same width and converted back. The left shift also takes its count modulo
the width. -/

int32_t wrap_add_i32(int32_t a, int32_t b) { return (int32_t)((uint32_t)a + (uint32_t)b); }
int32_t wrap_sub_i32(int32_t a, int32_t b) { return (int32_t)((uint32_t)a - (uint32_t)b); }
int32_t wrap_mul_i32(int32_t a, int32_t b) { return (int32_t)((uint32_t)a * (uint32_t)b); }
int32_t wrap_neg_i32(int32_t a) { return (int32_t)(0u - (uint32_t)a); }
int32_t wrap_shl_i32(int32_t a, uint32_t n) { return (int32_t)((uint32_t)a << (n & 31)); }

int64_t wrap_add_i64(int64_t a, int64_t b) { return (int64_t)((uint64_t)a + (uint64_t)b); }
int64_t wrap_sub_i64(int64_t a, int64_t b) { return (int64_t)((uint64_t)a - (uint64_t)b); }
int64_t wrap_mul_i64(int64_t a, int64_t b) { return (int64_t)((uint64_t)a * (uint64_t)b); }
int64_t wrap_neg_i64(int64_t a) { return (int64_t)(0u - (uint64_t)a); }
int64_t wrap_shl_i64(int64_t a, uint32_t n) { return (int64_t)((uint64_t)a << (n & 63)); }

/-! ## What each computes

Each function is the core's operator. -/

namespace CStyle.Checked

open CStyle.CAst

/-- A count masked to the low bits that `smod` keeps: the same count. -/
private theorem smod_mask {w k : Nat} (x : BitVec w) (hk : k < w) (hw : 2 ^ k ∣ 2 ^ w)
    (hd : (BitVec.ofNat w (2 ^ k)).toInt = 2 ^ k) :
    (x &&& BitVec.ofNat w (2 ^ k - 1)).smod (BitVec.ofNat w (2 ^ k)) =
      x.smod (BitVec.ofNat w (2 ^ k)) := by
  apply BitVec.eq_of_toNat_eq
  rw [smod_toNat _ hd (Nat.two_pow_pos k) hw, smod_toNat _ hd (Nat.two_pow_pos k) hw,
    toNat_and_mask _ _ (Nat.pow_lt_pow_right (by omega) hk), Nat.mod_mod]

theorem div_or_zero_u32_eq (a b : uint32_t) : div_or_zero_u32 a b = a / b := by
  simp [div_or_zero_u32]; intro h; simp [h]

theorem div_or_zero_u64_eq (a b : uint64_t) : div_or_zero_u64 a b = a / b := by
  simp [div_or_zero_u64]; intro h; simp [h]

theorem div_or_zero_i32_eq (a b : int32_t) : div_or_zero_i32 a b = a / b := by
  simp [div_or_zero_i32]
  rw [show ({ toUInt32 := 0 } : Int32) = 0 from rfl,
    show ({ toUInt32 := 4294967295 } : Int32) = -1 from rfl]
  intro h1 h2
  have : b = 0 ∨ b = -1 := by
    simp [Int32.le_iff_toInt_le] at h1 h2
    rw [← Int32.toInt_inj, ← Int32.toInt_inj]; simp; omega
  rcases this with rfl | rfl <;> simp
  apply Int32.toBitVec_inj.1
  have hm : (4294967295#32).msb = true := by decide
  simp [CStyle.CCast.cast]; rw [BitVec.sdiv_eq]; cases a.toBitVec.msb <;> simp [hm]

theorem div_or_zero_i64_eq (a b : int64_t) : div_or_zero_i64 a b = a / b := by
  simp [div_or_zero_i64]
  rw [show ({ toUInt64 := 0 } : Int64) = 0 from rfl,
    show ({ toUInt64 := 18446744073709551615 } : Int64) = -1 from rfl]
  intro h1 h2
  have : b = 0 ∨ b = -1 := by
    simp [Int64.le_iff_toInt_le] at h1 h2
    rw [← Int64.toInt_inj, ← Int64.toInt_inj]; simp; omega
  rcases this with rfl | rfl <;> simp
  apply Int64.toBitVec_inj.1
  have hm : (18446744073709551615#64).msb = true := by decide
  simp [CStyle.CCast.cast]; rw [BitVec.sdiv_eq]; cases a.toBitVec.msb <;> simp [hm]

theorem rem_or_dividend_u32_eq (a b : uint32_t) : rem_or_dividend_u32 a b = a % b := by
  simp [rem_or_dividend_u32]; intro h; simp [h]

theorem rem_or_dividend_u64_eq (a b : uint64_t) : rem_or_dividend_u64 a b = a % b := by
  simp [rem_or_dividend_u64]; intro h; simp [h]

theorem rem_or_dividend_i32_eq (a b : int32_t) : rem_or_dividend_i32 a b = a % b := by
  simp [rem_or_dividend_i32]
  rw [show ({ toUInt32 := 0 } : Int32) = 0 from rfl,
    show ({ toUInt32 := 4294967295 } : Int32) = -1 from rfl]
  intro h1 h2
  have : b = 0 ∨ b = -1 := by
    simp [Int32.le_iff_toInt_le] at h1 h2
    rw [← Int32.toInt_inj, ← Int32.toInt_inj]; simp; omega
  rcases this with rfl | rfl <;> simp
  apply Int32.toBitVec_inj.1
  have hm : (4294967295#32).msb = true := by decide
  simp; rw [BitVec.srem_eq]; cases a.toBitVec.msb <;> simp [hm]

theorem rem_or_dividend_i64_eq (a b : int64_t) : rem_or_dividend_i64 a b = a % b := by
  simp [rem_or_dividend_i64]
  rw [show ({ toUInt64 := 0 } : Int64) = 0 from rfl,
    show ({ toUInt64 := 18446744073709551615 } : Int64) = -1 from rfl]
  intro h1 h2
  have : b = 0 ∨ b = -1 := by
    simp [Int64.le_iff_toInt_le] at h1 h2
    rw [← Int64.toInt_inj, ← Int64.toInt_inj]; simp; omega
  rcases this with rfl | rfl <;> simp
  apply Int64.toBitVec_inj.1
  have hm : (18446744073709551615#64).msb = true := by decide
  simp; rw [BitVec.srem_eq]; cases a.toBitVec.msb <;> simp [hm]

theorem shl_mod_u32_eq (a n : uint32_t) : shl_mod_u32 a n = a <<< n := by
  apply UInt32.toBitVec_inj.1; simp [shl_mod_u32]

theorem shl_mod_u64_eq (a : uint64_t) (n : uint32_t) : shl_mod_u64 a n = a <<< n.toUInt64 := by
  apply UInt64.toBitVec_inj.1; simp [shl_mod_u64, CStyle.CCast.cast]

theorem shr_mod_u32_eq (a n : uint32_t) : shr_mod_u32 a n = a >>> n := by
  apply UInt32.toBitVec_inj.1; simp [shr_mod_u32]

theorem shr_mod_u64_eq (a : uint64_t) (n : uint32_t) : shr_mod_u64 a n = a >>> n.toUInt64 := by
  apply UInt64.toBitVec_inj.1; simp [shr_mod_u64, CStyle.CCast.cast]

theorem shr_mod_i32_eq (a : int32_t) (n : uint32_t) : shr_mod_i32 a n = a >>> n.toInt32 := by
  apply Int32.toBitVec_inj.1; simp [shr_mod_i32, CStyle.CCast.cast]
  rw [smod_mask (k := 5) _ (by decide) (by decide) (by decide)]

theorem shr_mod_i64_eq (a : int64_t) (n : uint32_t) :
    shr_mod_i64 a n = a >>> n.toUInt64.toInt64 := by
  apply Int64.toBitVec_inj.1; simp [shr_mod_i64, CStyle.CCast.cast]
  rw [smod_mask (k := 6) _ (by decide) (by decide) (by decide)]

theorem wrap_add_i32_eq (a b : int32_t) : wrap_add_i32 a b = a + b := by
  simp [wrap_add_i32, CStyle.CCast.cast]

theorem wrap_sub_i32_eq (a b : int32_t) : wrap_sub_i32 a b = a - b := by
  simp [wrap_sub_i32, CStyle.CCast.cast]

theorem wrap_mul_i32_eq (a b : int32_t) : wrap_mul_i32 a b = a * b := by
  simp [wrap_mul_i32, CStyle.CCast.cast]

theorem wrap_neg_i32_eq (a : int32_t) : wrap_neg_i32 a = -a := by
  simp [wrap_neg_i32, CStyle.CCast.cast]

theorem wrap_shl_i32_eq (a : int32_t) (n : uint32_t) : wrap_shl_i32 a n = a <<< n.toInt32 := by
  apply Int32.toBitVec_inj.1; simp [wrap_shl_i32, CStyle.CCast.cast]
  congr 1
  rw [smod_toNat (d := 32) _ (by decide) (by decide) (by decide)]
  rfl

theorem wrap_add_i64_eq (a b : int64_t) : wrap_add_i64 a b = a + b := by
  simp [wrap_add_i64, CStyle.CCast.cast]

theorem wrap_sub_i64_eq (a b : int64_t) : wrap_sub_i64 a b = a - b := by
  simp [wrap_sub_i64, CStyle.CCast.cast]

theorem wrap_mul_i64_eq (a b : int64_t) : wrap_mul_i64 a b = a * b := by
  simp [wrap_mul_i64, CStyle.CCast.cast]

theorem wrap_neg_i64_eq (a : int64_t) : wrap_neg_i64 a = -a := by
  simp [wrap_neg_i64, CStyle.CCast.cast]

theorem wrap_shl_i64_eq (a : int64_t) (n : uint32_t) :
    wrap_shl_i64 a n = a <<< n.toUInt64.toInt64 := by
  apply Int64.toBitVec_inj.1; simp [wrap_shl_i64, CStyle.CCast.cast]
  congr 1
  rw [smod_toNat (d := 64) _ (by decide) (by decide) (by decide)]
  simp

end CStyle.Checked
