module

public import CStyle.Runtime

/-!
Laws of struct storage, from which each struct's member lemmas follow.

* `LawfulCStorage`: reading a bit range after writing it gives the written bits, and writing a
  range leaves the ranges around it unchanged.
* `CValue.Framed`: a member's `read` depends only on its own bits, and its `write` changes only its
  own bits. Together with `LawfulCStorage` this gives `read_write_disjoint`: writing one member
  leaves every other member unchanged.
* `CValue.RoundTrip`: reading a member back gives the value written.
-/

@[expose] public section

namespace CStyle

/-! ## Bits of a `UInt64` -/

@[simp] theorem getLsbD_lowBits (w : UInt64) (i : Nat) (h : w.toNat ≤ 64) :
    (lowBits w).toBitVec.getLsbD i = decide (i < w.toNat) := by
  unfold lowBits
  by_cases hw : w = 0
  · subst hw; simp
  · have hw' : w.toNat ≠ 0 := fun h' => hw (UInt64.toNat_inj.mp (by simpa using h'))
    simp only [hw, ite_false]
    have h1 : (18446744073709551615#64) = BitVec.allOnes 64 := by decide
    simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_not, UInt64.toBitVec_ofNat,
      UInt64.toBitVec_sub]
    simp [BitVec.getLsbD_ushiftRight]
    rw [h1, BitVec.getLsbD_allOnes]
    simp only [decide_eq_decide]
    omega

theorem toNat_toUInt64_of_le (n : Nat) (h : n ≤ 64) : n.toUInt64.toNat = n := by
  simp [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem getLsbD_lowBits_ofNat (w i : Nat) (h : w ≤ 64) :
    (lowBits (UInt64.ofNat w)).toBitVec.getLsbD i = decide (i < w) := by
  have := getLsbD_lowBits w.toUInt64 i (by rw [toNat_toUInt64_of_le w h]; exact h)
  rw [toNat_toUInt64_of_le w h] at this
  exact this

theorem getBits_setBits_same (raw v : UInt64) (o w : Nat) (hw : 0 < w) (h : o + w ≤ 64) :
    getBits (setBits raw o.toUInt64 w.toUInt64 v) o.toUInt64 w.toUInt64 =
      v &&& lowBits w.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hwn := getLsbD_lowBits_ofNat w
  simp [getBits, setBits, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hwn _ (by omega)]
  rw [Nat.mod_eq_of_lt (show o < 64 by omega)]
  by_cases hiw : i < w
  · have : o + i < 64 := by omega
    have : ¬ o + i < o := by omega
    simp [*]
  · simp [hiw]

theorem getBits_setBits_disjoint (raw v : UInt64) (o w o' w' : Nat) (hw : 0 < w) (hw' : 0 < w')
    (h : o + w ≤ 64) (h' : o' + w' ≤ 64) (hd : o + w ≤ o' ∨ o' + w' ≤ o) :
    getBits (setBits raw o.toUInt64 w.toUInt64 v) o'.toUInt64 w'.toUInt64 =
      getBits raw o'.toUInt64 w'.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hwn := getLsbD_lowBits_ofNat w
  have hwn' := getLsbD_lowBits_ofNat w'
  simp [getBits, setBits, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hwn _ (by omega), hwn' _ (by omega)]
  rw [Nat.mod_eq_of_lt (show o < 64 by omega), Nat.mod_eq_of_lt (show o' < 64 by omega)]
  by_cases hiw : i < w'
  · have : o' + i < 64 := by omega
    have : ¬ (o ≤ o' + i ∧ o' + i < o + w) := by omega
    simp [*]
    by_cases h2 : o' + i < o
    · simp [h2]
    · have h3 : ¬ (o' + i - o < w) := by omega
      simp [h2, h3]
  · simp [hiw]

theorem getLsbD_mod_pow (x : UInt64) (k i : Nat) (hk : k < 64) :
    (x.toBitVec % (BitVec.ofNat 64 (2 ^ k))).getLsbD i = (decide (i < k) && x.toBitVec.getLsbD i) := by
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, BitVec.toNat_umod, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ k < 2 ^ 64 from Nat.pow_lt_pow_right (by omega) hk)]
  simp [Nat.testBit_mod_two_pow]

/-- Bits below `2 ^ k` survive truncation to `k` bits. -/
theorem getBits_mod_pow (x : UInt64) (k o w : Nat) (hk : k < 64) (h : o + w ≤ k) :
    getBits (UInt64.ofBitVec (x.toBitVec % BitVec.ofNat 64 (2 ^ k))) o.toUInt64 w.toUInt64 =
      getBits x o.toUInt64 w.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hwn := getLsbD_lowBits_ofNat w
  simp [getBits, UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight, hwn _ (by omega),
    getLsbD_mod_pow x k _ hk]
  rw [Nat.mod_eq_of_lt (show o < 64 by omega)]
  by_cases hiw : i < w
  · have : o + i < k := by omega
    simp [*]
  · simp [hiw]

theorem getBits_one (x : UInt64) (j : Nat) (hj : j < 64) :
    (getBits x j.toUInt64 (1 : Nat).toUInt64).toBitVec.getLsbD 0 = x.toBitVec.getLsbD j := by
  have h1 := getLsbD_lowBits 1 0 (by decide)
  simp only [show (1 : Nat).toUInt64 = 1 from rfl]
  simp [getBits, UInt64.toBitVec_shiftRight, Nat.mod_eq_of_lt hj, h1]

theorem getBits_setBits_inner (raw v : UInt64) (o w o' w' : Nat) (hw' : 0 < w')
    (h : o + w ≤ 64) (h1 : o ≤ o') (h2 : o' + w' ≤ o + w) :
    getBits (setBits raw o.toUInt64 w.toUInt64 v) o'.toUInt64 w'.toUInt64 =
      (v >>> (o' - o).toUInt64) &&& lowBits w'.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [getBits, setBits, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, getLsbD_lowBits_ofNat w _ (by omega),
    getLsbD_lowBits_ofNat w' _ (by omega)]
  rw [Nat.mod_eq_of_lt (show o < 64 by omega), Nat.mod_eq_of_lt (show o' < 64 by omega),
    Nat.mod_eq_of_lt (show o' - o < 64 by omega)]
  by_cases hiw : i < w'
  · have : o' + i < 64 := by omega
    have : ¬ o' + i < o := by omega
    have : o' + i - o < w := by omega
    have : o' - o + i = o' + i - o := by omega
    simp [*]
  · simp [hiw]

/-! ## Storage -/

/-- `CStorage` operations behave as bit ranges of a `capacity`-bit string. -/
class LawfulCStorage (σ : Type) [CStorage σ] where
  capacity : σ → Nat
  capacity_writeBits : ∀ (st : σ) o w v, capacity (CStorage.writeBits st o w v) = capacity st
  readBits_writeBits_same : ∀ (st : σ) o w v, 0 < w → w ≤ 64 → o + w ≤ capacity st →
    CStorage.readBits (CStorage.writeBits st o w v) o w = v &&& lowBits w.toUInt64
  readBits_writeBits_disjoint : ∀ (st : σ) o w v o' w', 0 < w → 0 < w' → w ≤ 64 → w' ≤ 64 →
    o + w ≤ capacity st → o' + w' ≤ capacity st → (o + w ≤ o' ∨ o' + w' ≤ o) →
    CStorage.readBits (CStorage.writeBits st o w v) o' w' = CStorage.readBits st o' w'
  /-- Inside a written range, a read sees the written bits, whatever was there before. -/
  readBits_writeBits_inner : ∀ (st : σ) o w v o' w', 0 < w' → w ≤ 64 → o ≤ o' →
    o' + w' ≤ o + w → o + w ≤ capacity st →
    CStorage.readBits (CStorage.writeBits st o w v) o' w' = (v >>> (o' - o).toUInt64) &&& lowBits w'.toUInt64
  /-- A read of several bits is the bits read one at a time. -/
  readBits_bit : ∀ (st : σ) o w i, w ≤ 64 → o + w ≤ capacity st →
    (CStorage.readBits st o w).toBitVec.getLsbD i =
      (decide (i < w) && (CStorage.readBits st (o + i) 1).toBitVec.getLsbD 0)
  /-- Storage is determined by its capacity and bits. -/
  ext : ∀ st st' : σ, capacity st = capacity st' →
    (∀ j, j < capacity st → CStorage.readBits st j 1 = CStorage.readBits st' j 1) → st = st'

export LawfulCStorage (capacity)

instance : LawfulCStorage UInt64 where
  capacity _ := 64
  capacity_writeBits _ _ _ _ := rfl
  readBits_writeBits_same st o w v hw hw' h :=
    getBits_setBits_same st v o w hw h
  readBits_writeBits_disjoint st o w v o' w' hw hw0 _ _ h h' hd :=
    getBits_setBits_disjoint st v o w o' w' hw hw0 h h' hd
  readBits_writeBits_inner st o w v o' w' hw' _ h1 h2 h :=
    getBits_setBits_inner st v o w o' w' hw' h h1 h2
  readBits_bit st o w i hw h := by
    change (getBits st _ _).toBitVec.getLsbD i = (decide (i < w) && (getBits st _ _).toBitVec.getLsbD 0)
    rw [show ((o + i).toUInt64) = (o + i).toUInt64 from rfl]
    by_cases hi : i < w
    · have := getBits_one st (o + i) (by change o + w ≤ 64 at h; omega)
      rw [this]
      simp [getBits, UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight,
        getLsbD_lowBits_ofNat w _ hw, hi, Nat.mod_eq_of_lt (show o < 64 by change o + w ≤ 64 at h; omega)]
    · simp [getBits, getLsbD_lowBits_ofNat w _ hw, hi]
  ext st st' _ h := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [← getBits_one st i hi, ← getBits_one st' i hi]
    exact congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0) (h i hi)

theorem toUInt8_toUInt64_eq (y : UInt64) :
    y.toUInt8.toUInt64 = UInt64.ofBitVec (y.toBitVec % BitVec.ofNat 64 (2 ^ 8)) := by
  apply UInt64.toBitVec_inj.mp; simp

theorem toUInt16_toUInt64_eq (y : UInt64) :
    y.toUInt16.toUInt64 = UInt64.ofBitVec (y.toBitVec % BitVec.ofNat 64 (2 ^ 16)) := by
  apply UInt64.toBitVec_inj.mp; simp

theorem toUInt32_toUInt64_eq (y : UInt64) :
    y.toUInt32.toUInt64 = UInt64.ofBitVec (y.toBitVec % BitVec.ofNat 64 (2 ^ 32)) := by
  apply UInt64.toBitVec_inj.mp; simp

/- The narrower storages truncate the 64-bit result, which keeps every bit they can hold. -/

instance : LawfulCStorage UInt8 where
  capacity _ := 8
  capacity_writeBits _ _ _ _ := rfl
  readBits_writeBits_same st o w v hw _ h := by
    change getBits (setBits st.toUInt64 o.toUInt64 w.toUInt64 v).toUInt8.toUInt64 _ _ = _
    rw [toUInt8_toUInt64_eq, getBits_mod_pow _ 8 o w (by omega) h]
    exact getBits_setBits_same _ v o w hw (by omega)
  readBits_writeBits_disjoint st o w v o' w' hw hw0 _ _ h h' hd := by
    change getBits (setBits st.toUInt64 o.toUInt64 w.toUInt64 v).toUInt8.toUInt64 _ _ = _
    rw [toUInt8_toUInt64_eq, getBits_mod_pow _ 8 o' w' (by omega) h']
    exact getBits_setBits_disjoint _ v o w o' w' hw hw0 (by omega) (by omega) hd
  readBits_writeBits_inner st o w v o' w' hw' _ h1 h2 h := by
    change getBits (setBits st.toUInt64 o.toUInt64 w.toUInt64 v).toUInt8.toUInt64 _ _ = _
    rw [toUInt8_toUInt64_eq, getBits_mod_pow _ 8 o' w' (by omega) (by change o + w ≤ 8 at h; omega)]
    exact getBits_setBits_inner _ v o w o' w' hw' (by change o + w ≤ 8 at h; omega) h1 h2
  readBits_bit st o w i hw h := by
    change (getBits st.toUInt64 _ _).toBitVec.getLsbD i =
      (decide (i < w) && (getBits st.toUInt64 _ _).toBitVec.getLsbD 0)
    by_cases hi : i < w
    · rw [getBits_one _ (o + i) (by change o + w ≤ 8 at h; omega)]
      simp [getBits, UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight,
        getLsbD_lowBits_ofNat w _ hw, hi, Nat.mod_eq_of_lt (show o < 64 by change o + w ≤ 8 at h; omega)]
    · simp [getBits, getLsbD_lowBits_ofNat w _ hw, hi]
  ext st st' _ h := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0) (h i hi)
    change (getBits st.toUInt64 _ _).toBitVec.getLsbD 0 = (getBits st'.toUInt64 _ _).toBitVec.getLsbD 0 at this
    rw [getBits_one _ i (by omega), getBits_one _ i (by omega)] at this
    have h64 : i < 64 := by omega
    simpa [UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth, hi, h64] using this

instance : LawfulCStorage UInt16 where
  capacity _ := 16
  capacity_writeBits _ _ _ _ := rfl
  readBits_writeBits_same st o w v hw _ h := by
    change getBits (setBits st.toUInt64 o.toUInt64 w.toUInt64 v).toUInt16.toUInt64 _ _ = _
    rw [toUInt16_toUInt64_eq, getBits_mod_pow _ 16 o w (by omega) h]
    exact getBits_setBits_same _ v o w hw (by omega)
  readBits_writeBits_disjoint st o w v o' w' hw hw0 _ _ h h' hd := by
    change getBits (setBits st.toUInt64 o.toUInt64 w.toUInt64 v).toUInt16.toUInt64 _ _ = _
    rw [toUInt16_toUInt64_eq, getBits_mod_pow _ 16 o' w' (by omega) h']
    exact getBits_setBits_disjoint _ v o w o' w' hw hw0 (by omega) (by omega) hd
  readBits_writeBits_inner st o w v o' w' hw' _ h1 h2 h := by
    change getBits (setBits st.toUInt64 o.toUInt64 w.toUInt64 v).toUInt16.toUInt64 _ _ = _
    rw [toUInt16_toUInt64_eq, getBits_mod_pow _ 16 o' w' (by omega) (by change o + w ≤ 16 at h; omega)]
    exact getBits_setBits_inner _ v o w o' w' hw' (by change o + w ≤ 16 at h; omega) h1 h2
  readBits_bit st o w i hw h := by
    change (getBits st.toUInt64 _ _).toBitVec.getLsbD i =
      (decide (i < w) && (getBits st.toUInt64 _ _).toBitVec.getLsbD 0)
    by_cases hi : i < w
    · rw [getBits_one _ (o + i) (by change o + w ≤ 16 at h; omega)]
      simp [getBits, UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight,
        getLsbD_lowBits_ofNat w _ hw, hi, Nat.mod_eq_of_lt (show o < 64 by change o + w ≤ 16 at h; omega)]
    · simp [getBits, getLsbD_lowBits_ofNat w _ hw, hi]
  ext st st' _ h := by
    apply UInt16.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0) (h i hi)
    change (getBits st.toUInt64 _ _).toBitVec.getLsbD 0 = (getBits st'.toUInt64 _ _).toBitVec.getLsbD 0 at this
    rw [getBits_one _ i (by omega), getBits_one _ i (by omega)] at this
    have h64 : i < 64 := by omega
    simpa [UInt16.toBitVec_toUInt64, BitVec.getLsbD_setWidth, hi, h64] using this

instance : LawfulCStorage UInt32 where
  capacity _ := 32
  capacity_writeBits _ _ _ _ := rfl
  readBits_writeBits_same st o w v hw _ h := by
    change getBits (setBits st.toUInt64 o.toUInt64 w.toUInt64 v).toUInt32.toUInt64 _ _ = _
    rw [toUInt32_toUInt64_eq, getBits_mod_pow _ 32 o w (by omega) h]
    exact getBits_setBits_same _ v o w hw (by omega)
  readBits_writeBits_disjoint st o w v o' w' hw hw0 _ _ h h' hd := by
    change getBits (setBits st.toUInt64 o.toUInt64 w.toUInt64 v).toUInt32.toUInt64 _ _ = _
    rw [toUInt32_toUInt64_eq, getBits_mod_pow _ 32 o' w' (by omega) h']
    exact getBits_setBits_disjoint _ v o w o' w' hw hw0 (by omega) (by omega) hd
  readBits_writeBits_inner st o w v o' w' hw' _ h1 h2 h := by
    change getBits (setBits st.toUInt64 o.toUInt64 w.toUInt64 v).toUInt32.toUInt64 _ _ = _
    rw [toUInt32_toUInt64_eq, getBits_mod_pow _ 32 o' w' (by omega) (by change o + w ≤ 32 at h; omega)]
    exact getBits_setBits_inner _ v o w o' w' hw' (by change o + w ≤ 32 at h; omega) h1 h2
  readBits_bit st o w i hw h := by
    change (getBits st.toUInt64 _ _).toBitVec.getLsbD i =
      (decide (i < w) && (getBits st.toUInt64 _ _).toBitVec.getLsbD 0)
    by_cases hi : i < w
    · rw [getBits_one _ (o + i) (by change o + w ≤ 32 at h; omega)]
      simp [getBits, UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight,
        getLsbD_lowBits_ofNat w _ hw, hi, Nat.mod_eq_of_lt (show o < 64 by change o + w ≤ 32 at h; omega)]
    · simp [getBits, getLsbD_lowBits_ofNat w _ hw, hi]
  ext st st' _ h := by
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0) (h i hi)
    change (getBits st.toUInt64 _ _).toBitVec.getLsbD 0 = (getBits st'.toUInt64 _ _).toBitVec.getLsbD 0 at this
    rw [getBits_one _ i (by omega), getBits_one _ i (by omega)] at this
    have h64 : i < 64 := by omega
    simpa [UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth, hi, h64] using this

/-! ## Bytes -/

theorem byteAt_set (b : ByteArray) (i j : Nat) (v : UInt8) :
    byteAt (b.set! i v) j = if i = j ∧ j < b.size then v else byteAt b j := by
  unfold byteAt
  simp only [ByteArray.size_set!]
  by_cases hj : j < b.size
  · simp only [hj, dite_true]
    show (b.data.setIfInBounds i v)[j]'(by simpa using hj) = _
    rw [Array.getElem_setIfInBounds]
    by_cases hij : i = j <;> simp [hij] <;> rfl
  · simp [hj]

/-- Bit `j` of the bytes, `false` past the end. -/
def bitAt (b : ByteArray) (j : Nat) : Bool := (byteAt b (j / 8)).toBitVec.getLsbD (j % 8)

theorem getLsbD_getByteBits (b : ByteArray) (w : Nat) :
    ∀ o i, w ≤ 64 → (getByteBits b o w).toBitVec.getLsbD i = (decide (i < w) && bitAt b (o + i)) := by
  induction w using Nat.strongRecOn with
  | _ w ih =>
  intro o i hw
  rw [getByteBits]
  by_cases h0 : w = 0
  · subst h0; simp
  simp only [h0, dite_false]
  have hm : min (8 - o % 8) w ≤ 8 := by omega
  have hm0 : 0 < min (8 - o % 8) w := by omega
  have ihr := ih (w - min (8 - o % 8) w) (by omega) (o + min (8 - o % 8) w)
    (i - min (8 - o % 8) w) (by omega)
  simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, getLsbD_lowBits_ofNat _ _ (show min (8 - o % 8) w ≤ 64 by omega),
    UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  generalize hmdef : min (8 - o % 8) w = m at *
  have hm64 : m % 64 = m := Nat.mod_eq_of_lt (by omega)
  have hk64 : o % 8 % 64 = o % 8 := Nat.mod_eq_of_lt (by omega)
  rw [hm64, hk64, ihr]
  unfold bitAt
  by_cases him : i < m
  · have e1 : (o + i) / 8 = o / 8 := by omega
    have e2 : (o + i) % 8 = o % 8 + i := by omega
    have : o % 8 + i < 64 := by omega
    have : i < w := by omega
    simp [*]
  · have e3 : o + m + (i - m) = o + i := by omega
    rw [e3]
    by_cases hi64 : i < 64
    · have : i - m < w - m ↔ i < w := by omega
      simp [*]
    · have : ¬ i < w := by omega
      simp [*]

theorem getLsbD_setBits (raw v : UInt64) (o w i : Nat) (h : o + w ≤ 64) :
    (setBits raw o.toUInt64 w.toUInt64 v).toBitVec.getLsbD i =
      if o ≤ i ∧ i < o + w then v.toBitVec.getLsbD (i - o) else raw.toBitVec.getLsbD i := by
  simp [setBits, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft,
    getLsbD_lowBits_ofNat w _ (by omega)]
  by_cases hw0 : w = 0
  · subst hw0
    have : ¬ (o ≤ i ∧ i < o) := by omega
    by_cases hi : i < 64
    · simp [*]
    · simp [*, BitVec.getLsbD_of_ge raw.toBitVec i (by omega)]
  rw [Nat.mod_eq_of_lt (show o < 64 by omega)]
  by_cases hin : o ≤ i ∧ i < o + w
  · have : i < 64 := by omega
    have : ¬ i < o := by omega
    have : i - o < w := by omega
    simp [*]
  · simp only [hin, ite_false]
    by_cases hi : i < 64
    · by_cases hio : i < o
      · simp [*]
      · have : ¬ i - o < w := by omega
        simp [*]
    · have : raw.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [*]

theorem size_setByteBits (b : ByteArray) (w : Nat) :
    ∀ o v, (setByteBits b o w v).size = b.size := by
  induction w using Nat.strongRecOn generalizing b with
  | _ w ih =>
  intro o v
  rw [setByteBits]
  by_cases h0 : w = 0
  · simp [h0]
  simp only [h0, dite_false]
  rw [ih _ (by omega), ByteArray.size_set!]

theorem bitAt_setByteBits (b : ByteArray) (w : Nat) :
    ∀ o v j, w ≤ 64 → j < 8 * b.size →
      bitAt (setByteBits b o w v) j =
        if o ≤ j ∧ j < o + w then v.toBitVec.getLsbD (j - o) else bitAt b j := by
  induction w using Nat.strongRecOn generalizing b with
  | _ w ih =>
  intro o v j hw hj
  rw [setByteBits]
  by_cases h0 : w = 0
  · subst h0; simp; intro h1 h2; omega
  simp only [h0, dite_false]
  generalize hmdef : min (8 - o % 8) w = m
  have hm : m ≤ 8 := by omega
  have hm0 : 0 < m := by omega
  rw [ih (w - m) (by omega) _ (o + m) _ j (by omega) (by rw [ByteArray.size_set!]; exact hj)]
  by_cases hrest : o + m ≤ j ∧ j < o + m + (w - m)
  · have : o ≤ j ∧ j < o + w := by omega
    simp only [hrest, this, and_self, ite_true]
    simp [UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight]
    rw [Nat.mod_eq_of_lt (show m < 64 by omega)]
    congr 1
    omega
  · simp only [hrest, ite_false]
    unfold bitAt
    rw [byteAt_set]
    by_cases hsame : o / 8 = j / 8
    · have hb : j / 8 < b.size := by omega
      simp only [hsame, hb, and_self, ite_true]
      simp [UInt64.toBitVec_toUInt8, Nat.mod_lt j (by omega : 8 > 0)]
      rw [getLsbD_setBits _ _ _ _ _ (by omega)]
      simp only [UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
      by_cases hin : o ≤ j ∧ j < o + w
      · have : o % 8 ≤ j % 8 ∧ j % 8 < o % 8 + m := by omega
        simp only [hin, this, and_self, ite_true]
        congr 1
        omega
      · have : ¬ (o % 8 ≤ j % 8 ∧ j % 8 < o % 8 + m) := by omega
        simp only [hin, this, ite_false]
        rw [← hsame]
        simp [Nat.mod_lt j (by omega : 8 > 0)]
        intro; omega
    · have : ¬ (o ≤ j ∧ j < o + w) := by omega
      simp [hsame, this]

instance : LawfulCStorage ByteArray where
  capacity b := 8 * b.size
  capacity_writeBits st o w v := by
    show 8 * (setByteBits st o w v).size = 8 * st.size
    rw [size_setByteBits]
  readBits_writeBits_same st o w v hw0 hw h := by
    show getByteBits (setByteBits st o w v) o w = _
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_getByteBits _ _ _ _ hw]
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
    rw [getLsbD_lowBits _ _ (by rw [toNat_toUInt64_of_le w hw]; exact hw),
      toNat_toUInt64_of_le w hw]
    by_cases hiw : i < w
    · have h8 : o + i < 8 * st.size := by change o + w ≤ 8 * st.size at h; omega
      rw [bitAt_setByteBits _ _ _ _ _ hw h8]
      have : o ≤ o + i ∧ o + i < o + w := by omega
      simp [hiw, this]
    · simp [hiw]
  readBits_writeBits_disjoint st o w v o' w' hw0 hw0' hw hw' h h' hd := by
    show getByteBits (setByteBits st o w v) o' w' = getByteBits st o' w'
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_getByteBits _ _ _ _ hw', getLsbD_getByteBits _ _ _ _ hw']
    by_cases hiw : i < w'
    · have h8 : o' + i < 8 * st.size := by change o' + w' ≤ 8 * st.size at h'; omega
      rw [bitAt_setByteBits _ _ _ _ _ hw h8]
      have : ¬ (o ≤ o' + i ∧ o' + i < o + w) := by omega
      simp [this]
    · simp [hiw]
  readBits_writeBits_inner st o w v o' w' hw' hw h1 h2 h := by
    show getByteBits (setByteBits st o w v) o' w' = _
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_getByteBits _ _ _ _ (by omega)]
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_shiftRight]
    rw [getLsbD_lowBits _ _ (by rw [toNat_toUInt64_of_le w' (by omega)]; omega),
      toNat_toUInt64_of_le w' (by omega)]
    by_cases hiw : i < w'
    · have h8 : o' + i < 8 * st.size := by change o + w ≤ 8 * st.size at h; omega
      rw [bitAt_setByteBits _ _ _ _ _ hw h8]
      have : o ≤ o' + i ∧ o' + i < o + w := by omega
      simp only [this, and_self, ite_true, hiw, decide_true, Bool.true_and, Bool.and_true]
      simp [Nat.mod_eq_of_lt (show o' - o < 64 by omega)]
      congr 1; omega
    · simp [hiw]
  readBits_bit st o w i hw h := by
    change (getByteBits st o w).toBitVec.getLsbD i =
      (decide (i < w) && (getByteBits st (o + i) 1).toBitVec.getLsbD 0)
    rw [getLsbD_getByteBits _ _ _ _ hw, getLsbD_getByteBits _ _ _ _ (by omega)]
    simp
  ext st st' hcap h := by
    have hsize : st.size = st'.size := by change 8 * st.size = 8 * st'.size at hcap; omega
    have hbyte : ∀ k, k < st.size → byteAt st k = byteAt st' k := by
      intro k hk
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0)
        (h (8 * k + i) (by change _ < 8 * st.size; omega))
      change (getByteBits st _ 1).toBitVec.getLsbD 0 = (getByteBits st' _ 1).toBitVec.getLsbD 0 at this
      rw [getLsbD_getByteBits _ _ _ _ (by omega), getLsbD_getByteBits _ _ _ _ (by omega)] at this
      simp only [bitAt, Nat.add_zero] at this
      rwa [show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega] at this
    cases st; cases st'
    congr
    apply Array.ext (by simpa [ByteArray.size] using hsize)
    intro k h1 h2
    have := hbyte k (by simpa [ByteArray.size] using h1)
    unfold byteAt at this
    rw [dite_eq_left_of_eq_true (eq_true (by simpa [ByteArray.size] using h1)),
      dite_eq_left_of_eq_true (eq_true (by simpa [ByteArray.size] using h2))] at this
    exact this

/-! ## Zero storage -/

theorem readBits_zero_uint (o w : Nat) : getBits 0 o.toUInt64 w.toUInt64 = 0 := by
  simp [getBits]

theorem byteAt_zeroBytes (n i : Nat) : byteAt (zeroBytes n) i = 0 := by
  unfold byteAt zeroBytes
  by_cases h : i < n
  · simp only [ByteArray.size, Array.size_replicate, h, dite_true]
    show (Array.replicate n (0 : UInt8))[i]'(by simpa using h) = 0
    simp
  · have : ¬ i < (ByteArray.mk (Array.replicate n (0 : UInt8))).size := by
      simpa [ByteArray.size] using h
    simp [this]

theorem readBits_zeroBytes (n o w : Nat) (hw : w ≤ 64) : getByteBits (zeroBytes n) o w = 0 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_getByteBits _ _ _ _ hw]
  simp [bitAt, byteAt_zeroBytes]

/-! ## Members -/

/-- Storages that agree bit for bit on two ranges, even of different types and at different
offsets, read them the same. -/
theorem readBits_shift {σ τ : Type} [CStorage σ] [LawfulCStorage σ] [CStorage τ] [LawfulCStorage τ]
    (X : σ) (Y : τ) (o o' w : Nat) (hw : w ≤ 64) (hX : o + w ≤ capacity X)
    (hY : o' + w ≤ capacity Y)
    (h : ∀ i, i < w → CStorage.readBits X (o + i) 1 = CStorage.readBits Y (o' + i) 1) :
    CStorage.readBits X o w = CStorage.readBits Y o' w := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [LawfulCStorage.readBits_bit X o w i hw hX, LawfulCStorage.readBits_bit Y o' w i hw hY]
  by_cases hiw : i < w
  · simp [hiw, h i hiw]
  · simp [hiw]

/-- `c` reads only its own `c.bits` bits and writes only them. -/
structure CValue.Framed (c : CValue α) : Prop where
  bits_pos : 0 < c.bits
  read_congr : ∀ {σ : Type} [CStorage σ] [LawfulCStorage σ] (st st' : σ) (o : Nat),
    (∀ o' w', o ≤ o' → o' + w' ≤ o + c.bits → 0 < w' → w' ≤ 64 →
      CStorage.readBits st o' w' = CStorage.readBits st' o' w') →
    c.read st o = c.read st' o
  /-- A read depends only on the bits it covers, wherever they lie and whatever holds them: a
  member of a struct reads the same from the struct's raw form as from where the struct lies in
  other storage. -/
  read_shift : ∀ {σ τ : Type} [CStorage σ] [LawfulCStorage σ] [CStorage τ] [LawfulCStorage τ]
    (X : σ) (Y : τ) (o o' : Nat), o + c.bits ≤ capacity X → o' + c.bits ≤ capacity Y →
    (∀ i, i < c.bits → CStorage.readBits X (o + i) 1 = CStorage.readBits Y (o' + i) 1) →
    c.read X o = c.read Y o'
  write_frame : ∀ {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o : Nat) (v : α)
    (o' w' : Nat), o + c.bits ≤ capacity st → o' + w' ≤ capacity st → 0 < w' → w' ≤ 64 →
    (o' + w' ≤ o ∨ o + c.bits ≤ o') →
    CStorage.readBits (c.write st o v) o' w' = CStorage.readBits st o' w'
  capacity_write : ∀ {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o : Nat) (v : α),
    capacity (c.write st o v) = capacity st
  /-- A write determines its own bits, whatever was there before. -/
  write_overwrite : ∀ {σ : Type} [CStorage σ] [LawfulCStorage σ] (st st' : σ) (o : Nat) (v : α)
    (j : Nat), o ≤ j → j < o + c.bits → o + c.bits ≤ capacity st → o + c.bits ≤ capacity st' →
    CStorage.readBits (c.write st o v) j 1 = CStorage.readBits (c.write st' o v) j 1

/-- Reading `c` back gives the value written. -/
def CValue.RoundTrip (c : CValue α) : Prop :=
  ∀ {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o : Nat) (v : α),
    o + c.bits ≤ capacity st → c.read (c.write st o v) o = v

/-- Writing one member leaves a member in other bits unchanged. -/
theorem read_write_disjoint {c : CValue α} {d : CValue β} (hc : c.Framed) (hd : d.Framed)
    {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o o' : Nat) (v : α)
    (hdisj : o + c.bits ≤ o' ∨ o' + d.bits ≤ o)
    (h : o + c.bits ≤ capacity st) (h' : o' + d.bits ≤ capacity st) :
    d.read (c.write st o v) o' = d.read st o' :=
  hd.read_congr _ _ _ fun o'' w'' h1 h2 h3 h4 =>
    hc.write_frame st o v o'' w'' h (by omega) h3 h4 (by omega)

/-- `FramedCValue α`: the `CValue α` instance reads and writes only its own bits. -/
class FramedCValue (α : Type) [c : CValue α] : Prop where
  framed : c.Framed

/-- `LawfulCValue α`: besides, reading back gives the value written. -/
class LawfulCValue (α : Type) [c : CValue α] : Prop extends FramedCValue α where
  roundTrip : c.RoundTrip

theorem bitsValue_framed (w : Nat) (enc : α → UInt64) (dec : UInt64 → α) (h0 : 0 < w)
    (h : w ≤ 64) : (bitsValue w enc dec).Framed where
  bits_pos := h0
  read_congr st st' o hagree := by
    show dec _ = dec _
    rw [hagree o w (Nat.le_refl _) (Nat.le_refl _) h0 h]
  read_shift X Y o o' hX hY hagree := by
    show dec _ = dec _
    rw [readBits_shift X Y o o' w h hX hY hagree]
  write_frame st o v o' w' hb hb' hw0 hw hd :=
    LawfulCStorage.readBits_writeBits_disjoint st o w (enc v) o' w' h0 hw0 h hw hb hb'
      (hd.elim Or.inr Or.inl)
  capacity_write st o v := LawfulCStorage.capacity_writeBits st o w (enc v)
  write_overwrite st st' o v j h1 h2 hb hb' := by
    show CStorage.readBits (CStorage.writeBits st o w (enc v)) j 1 =
      CStorage.readBits (CStorage.writeBits st' o w (enc v)) j 1
    rw [LawfulCStorage.readBits_writeBits_inner st o w (enc v) j 1 (by omega) h (by omega)
        (by exact h2) hb,
      LawfulCStorage.readBits_writeBits_inner st' o w (enc v) j 1 (by omega) h (by omega)
        (by exact h2) hb']

theorem bitsValue_read_write (w : Nat) (enc : α → UInt64) (dec : UInt64 → α) (h0 : 0 < w)
    (h : w ≤ 64) {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o : Nat) (v : α)
    (hb : o + w ≤ capacity st) :
    (bitsValue w enc dec).read ((bitsValue w enc dec).write st o v) o =
      dec (enc v &&& lowBits w.toUInt64) := by
  show dec (CStorage.readBits (CStorage.writeBits st o w (enc v)) o w) = _
  rw [LawfulCStorage.readBits_writeBits_same st o w (enc v) h0 h hb]

/-! ## Scalars -/

theorem roundTrip_of (c : CValue α) (w : Nat) (enc : α → UInt64) (dec : UInt64 → α)
    (hc : c = bitsValue w enc dec) (h0 : 0 < w) (h : w ≤ 64)
    (hrt : ∀ v, dec (enc v &&& lowBits w.toUInt64) = v) : c.RoundTrip := by
  subst hc
  intro σ _ _ st o v hb
  rw [bitsValue_read_write w enc dec h0 h st o v hb, hrt]

/-- The scalar types whose `CValue` reads back what it writes. -/
macro "lawful_scalar" ty:ident w:num proof:tacticSeq : command =>
  `(instance : LawfulCValue $ty where
      framed := bitsValue_framed $w _ _ (by decide) (by decide)
      roundTrip := roundTrip_of _ $w _ _ rfl (by decide) (by decide) fun v => by $proof)

lawful_scalar UInt8 8
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [CBitField.toBits, CBitField.ofBits]; omega
lawful_scalar UInt16 16
  apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [CBitField.toBits, CBitField.ofBits]; omega
lawful_scalar UInt32 32
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [CBitField.toBits, CBitField.ofBits]; omega
lawful_scalar UInt64 64
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [CBitField.toBits, CBitField.ofBits]; omega
instance : LawfulCValue Bool where
  framed := bitsValue_framed 8 _ _ (by decide) (by decide)
  roundTrip := roundTrip_of _ 8 _ _ rfl (by decide) (by decide) fun v => by cases v <;> decide

/-- Sign extension restores a signed value from its low bits. -/
macro "lawful_signed" ty:ident w:num shift:num : command =>
  `(lawful_scalar $ty $w
      apply $(Lean.mkIdent (ty.getId ++ `toBitVec_inj)).mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [CBitField.toBits, CBitField.ofBits, signExtend, BitVec.getLsbD_signExtend,
        BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft]
      have : $shift + i < 64 := by omega
      have : ¬ 64 ≤ i := by omega
      have : ¬ $shift + i < $shift := by omega
      have : i < 64 := by omega
      simp [*])

lawful_signed Int8 8 56
lawful_signed Int16 16 48
lawful_signed Int32 32 32
lawful_signed Int64 64 0

lawful_scalar USize 64
  simp [CBitField.toBits, CBitField.ofBits, lowBits]
lawful_scalar ISize 64
  simp [CBitField.toBits, CBitField.ofBits, lowBits]

/-! ### Floats

Lean models a `Float` as its IEEE 754 bits, with every `NaN` the one canonical `NaN`
(`Float.Model`). Decoding the bits of a modeled float gives it back, so floats read back what was
written. A `NaN` with another payload decodes to the canonical one, so a float member is canonical
only by the struct's invariant, like a `bool`. Lean's runtime canonicalizes `NaN`s in the same
conversions, so compiled code behaves as the model does. -/

section Floats

open Float.Model UnpackedFloat

theorem sign_ofBitVec_toBitVec (v : BitVec 1) : (Sign.ofBitVec v).toBitVec = v := by
  revert v; decide

theorem packComponents_unpack (spec : Format) (b : BitVec spec.numBits) :
    packComponents spec (Sign.ofBitVec (unpackSign b)) (unpackExponent b) (unpackMantissa b) = b := by
  rw [packComponents, sign_ofBitVec_toBitVec]
  ext i hi
  simp [unpackSign, unpackExponent, unpackMantissa, BitVec.getElem_append]
  rw [← BitVec.getLsbD_eq_getElem]
  split
  · rfl
  · split <;> congr 1 <;> omega

/-- Packing the unpacked bits of a float gives them back, unless they are a non-canonical `NaN`. -/
theorem pack_unpack (spec : Format) (b : BitVec spec.numBits) (hv : spec.Valid b) :
    UnpackedFloat.pack spec (UnpackedFloat.unpack spec b) = b := by
  have he := spec.he
  have hm := spec.hm
  have h4 : 4 ≤ 2 ^ spec.exponentBits :=
    Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) he)
  have hE := (unpackExponent b).isLt
  have hM := (unpackMantissa b).isLt
  unfold UnpackedFloat.unpack
  simp only
  by_cases hn : unpackExponent b = -1#_
  · rw [ite_eq_left_iff.mpr (fun h => absurd hn h)]
    split
    · conv => rhs; rw [← packComponents_unpack spec b]
      simp [UnpackedFloat.pack, packedInfinity, *]
    · rw [UnpackedFloat.pack, hv.eq_packedNaN hn ‹_›]
  rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]
  by_cases h0 : unpackExponent b = 0#_
  · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]
    have hz : (unpackExponent b).toNat = 0 := by simp [h0]
    split
    · conv => rhs; rw [← packComponents_unpack spec b]
      simp [UnpackedFloat.pack, packedZero, *]
    · -- Subnormal: the exponent field stays zero and the mantissa is stored as is.
      rename_i hm0
      conv => rhs; rw [← packComponents_unpack spec b]
      have hpos : (unpackMantissa b).toNat ≠ 0 := by
        intro h; apply hm0; exact BitVec.eq_of_toNat_eq (by simpa using h)
      have hlog : (unpackMantissa b).toNat.log2 < spec.mantissaBitsWithoutImplicit :=
        (Nat.log2_lt hpos).mpr hM
      simp only [UnpackedFloat.pack, Format.mantissaBits,
        show ¬ (unpackMantissa b).toNat.log2 + 1 = 1 + spec.mantissaBitsWithoutImplicit by omega,
        ite_false, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by simp [h0]; omega)), h0]
  rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
  -- Normal: the mantissa has its implicit leading bit, which packing drops again.
  conv => rhs; rw [← packComponents_unpack spec b]
  have hne : (unpackExponent b).toNat + 1 < 2 ^ spec.exponentBits := by
    have : (unpackExponent b).toNat ≠ 2 ^ spec.exponentBits - 1 := by
      intro h; apply hn; apply BitVec.eq_of_toNat_eq
      simp [h, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
    omega
  have hval : (1#1 ++ unpackMantissa b).toNat =
      2 ^ spec.mantissaBitsWithoutImplicit + (unpackMantissa b).toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt hM, Nat.shiftLeft_eq]
    simp
  have hlog : (1#1 ++ unpackMantissa b).toNat.log2 = spec.mantissaBitsWithoutImplicit := by
    rw [hval]
    have hp : 0 < 2 ^ spec.mantissaBitsWithoutImplicit := Nat.two_pow_pos _
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).mpr (by rw [Nat.pow_succ]; omega))
    · exact (Nat.le_log2 (by omega)).mpr (by omega)
  have hex : ((↑(unpackExponent b).toNat - (↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit) : Int) +
      ↑spec.exponentBias + ↑spec.mantissaBitsWithoutImplicit).toNat = (unpackExponent b).toNat := by
    omega
  have hmod : BitVec.ofNat spec.mantissaBitsWithoutImplicit (1#1 ++ unpackMantissa b).toNat =
      unpackMantissa b := by
    apply BitVec.eq_of_toNat_eq; simp [hval]
  simp only [UnpackedFloat.pack, Format.mantissaBits, hex, hlog, hmod,
    show ¬ 2 ^ spec.exponentBits ≤ (unpackExponent b).toNat + 1 by omega,
    Nat.add_comm spec.mantissaBitsWithoutImplicit 1, ite_true, ite_false, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem Float.ofBits_toBits (f : Float) : Float.ofBits f.toBits = f := by
  rcases f with ⟨⟨bits, valid⟩⟩
  simp only [_root_.Float.ofBits, _root_.Float.toBits, Float.Model.ofBits, Float.Model.pack,
    _root_.Float.ofModel.injEq, Float.Model.mk.injEq]
  apply UInt64.toBitVec_inj.mp
  simpa using pack_unpack _ _ valid

theorem Float32.ofBits_toBits (f : Float32) : Float32.ofBits f.toBits = f := by
  rcases f with ⟨⟨bits, valid⟩⟩
  simp only [_root_.Float32.ofBits, _root_.Float32.toBits, Float32.Model.ofBits, Float32.Model.pack,
    _root_.Float32.ofModel.injEq, Float32.Model.mk.injEq]
  apply UInt32.toBitVec_inj.mp
  simpa using pack_unpack _ _ valid

end Floats

lawful_scalar Float 64
  simp [CBitField.toBits, CBitField.ofBits, lowBits, Float.ofBits_toBits]
lawful_scalar Float32 32
  have : ∀ x : UInt32, x &&& (lowBits 32).toUInt32 = x := by
    intro x
    rw [show (lowBits 32).toUInt32 = 4294967295 by decide]
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [show (4294967295 : UInt32) = -1 by decide, hi]
  simp [CBitField.toBits, CBitField.ofBits, this, Float32.ofBits_toBits]

/-! ## Arrays -/

section Arrays

variable {c : CValue α} {σ : Type} [CStorage σ] [LawfulCStorage σ]

theorem elem_le (n b : Nat) (i : Nat) (hi : i < n) : i * b + b ≤ n * b := by
  have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hi)
  rwa [Nat.succ_mul] at this

/-- Writing elements at indices below `n` keeps the capacity and every range outside the array. -/
theorem foldl_write_frame (hc : c.Framed) (o n : Nat) (g : Nat → α) (l : List Nat)
    (hl : ∀ i ∈ l, i < n) (st : σ) (hb : o + n * c.bits ≤ capacity st) :
    capacity (l.foldl (fun st i => c.write st (o + i * c.bits) (g i)) st) = capacity st ∧
    ∀ o' w', o' + w' ≤ capacity st → 0 < w' → w' ≤ 64 → (o' + w' ≤ o ∨ o + n * c.bits ≤ o') →
      CStorage.readBits (l.foldl (fun st i => c.write st (o + i * c.bits) (g i)) st) o' w' =
        CStorage.readBits st o' w' := by
  induction l generalizing st with
  | nil => exact ⟨rfl, fun _ _ _ _ _ _ => rfl⟩
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    have hei := elem_le n c.bits i hi
    have hcap := hc.capacity_write st (o + i * c.bits) (g i)
    obtain ⟨ihcap, ihread⟩ :=
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (c.write st (o + i * c.bits) (g i))
        (by rw [hcap]; exact hb)
    refine ⟨by simp only [List.foldl_cons]; rw [ihcap, hcap], ?_⟩
    intro o' w' hb' hw0 hw hd
    simp only [List.foldl_cons]
    rw [ihread o' w' (by rw [hcap]; exact hb') hw0 hw hd]
    exact hc.write_frame st (o + i * c.bits) (g i) o' w' (by omega) hb' hw0 hw (by omega)

theorem foldl_write_capacity (hc : c.Framed) (o : Nat) (g : Nat → α) (l : List Nat) (st : σ) :
    capacity (l.foldl (fun st i => c.write st (o + i * c.bits) (g i)) st) = capacity st := by
  induction l generalizing st with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons]; rw [ih, hc.capacity_write]

/-- Writing elements whose ranges avoid bit `j` leaves bit `j` unchanged. -/
theorem foldl_write_frame_at (hc : c.Framed) (o : Nat) (g : Nat → α) (l : List Nat) (st : σ)
    (j : Nat) (hl : ∀ i ∈ l, j + 1 ≤ o + i * c.bits ∨ o + i * c.bits + c.bits ≤ j)
    (hb : ∀ i ∈ l, o + i * c.bits + c.bits ≤ capacity st) (hj : j + 1 ≤ capacity st) :
    CStorage.readBits (l.foldl (fun st i => c.write st (o + i * c.bits) (g i)) st) j 1 =
      CStorage.readBits st j 1 := by
  induction l generalizing st with
  | nil => rfl
  | cons i l ih =>
    have hcap := hc.capacity_write st (o + i * c.bits) (g i)
    simp only [List.foldl_cons]
    rw [ih _ (fun i' hi' => hl i' (List.mem_cons_of_mem _ hi'))
      (fun i' hi' => by rw [hcap]; exact hb i' (List.mem_cons_of_mem _ hi')) (by rw [hcap]; exact hj)]
    have := hl i (List.mem_cons_self ..)
    exact hc.write_frame st (o + i * c.bits) (g i) j 1 (hb i (List.mem_cons_self ..)) hj
      (by omega) (by omega) (by omega)

/-- After writing elements `0..k-1`, element `j < k` reads what was written. -/
theorem foldl_range_read (hc : c.Framed) (hrt : c.RoundTrip) (o n : Nat) (g : Nat → α) (st : σ)
    (hb : o + n * c.bits ≤ capacity st) :
    ∀ k, k ≤ n → ∀ j, j < k →
      c.read ((List.range k).foldl (fun st i => c.write st (o + i * c.bits) (g i)) st)
        (o + j * c.bits) = g j := by
  intro k
  induction k with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro hk j hj
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hkn : k < n := by omega
    have hek := elem_le n c.bits k hkn
    have hcap := (foldl_write_frame hc o n g (List.range k)
      (fun i hi => by simp at hi; omega) st hb).1
    by_cases hjk : j = k
    · subst hjk
      exact hrt _ _ _ (by rw [hcap]; omega)
    · have hjk' : j < k := by omega
      have hej := elem_le k c.bits j hjk'
      rw [read_write_disjoint hc hc _ _ _ _ (by omega) (by rw [hcap]; omega)
        (by rw [hcap]; have := elem_le n c.bits j (by omega); omega)]
      exact ih (by omega) j hjk'

/-- Bit `j`, in element `k`, after writing all `n` elements is as after writing element `k`. -/
theorem fold_bit_eq (hc : c.Framed) (o n : Nat) (g : Nat → α) (st : σ) (j k : Nat) (hk : k < n)
    (_hlo : o + k * c.bits ≤ j) (hhi : j < o + k * c.bits + c.bits)
    (hb : o + n * c.bits ≤ capacity st) :
    CStorage.readBits ((List.range n).foldl (fun st i => c.write st (o + i * c.bits) (g i)) st) j 1 =
      CStorage.readBits (c.write ((List.range k).foldl (fun st i => c.write st (o + i * c.bits) (g i)) st)
        (o + k * c.bits) (g k)) j 1 := by
  have hsplit : List.range n = List.range (k + 1) ++ (List.range (n - (k + 1))).map (k + 1 + ·) := by
    rw [← List.range_add]; congr 1; omega
  rw [hsplit, List.foldl_append, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hcap : capacity (c.write ((List.range k).foldl (fun st i => c.write st (o + i * c.bits) (g i)) st)
      (o + k * c.bits) (g k)) = capacity st := by
    rw [hc.capacity_write, foldl_write_capacity hc]
  apply foldl_write_frame_at hc o g _ _ j
  · intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨t, _, rfl⟩ := hi
    left
    have : (k + 1) * c.bits ≤ (k + 1 + t) * c.bits := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega
  · intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨t, _, rfl⟩ := hi
    rw [hcap]; have := elem_le n c.bits (k + 1 + t) (by omega); omega
  · rw [hcap]; have := elem_le n c.bits k hk; omega

end Arrays

theorem arrayValue_framed [Inhabited α] (c : CValue α) (hc : c.Framed) (n : Nat) (hn : 0 < n) :
    (arrayValue c n).Framed where
  bits_pos := Nat.mul_pos hn hc.bits_pos
  read_congr st st' o hagree := by
    show Array.ofFn _ = Array.ofFn _
    congr 1
    funext i
    apply hc.read_congr
    intro o' w' h1 h2 h3 h4
    have := elem_le n c.bits i.val i.isLt
    exact hagree o' w' (by omega) (by show _ ≤ o + n * c.bits; omega) h3 h4
  read_shift X Y o o' hX hY hagree := by
    change o + n * c.bits ≤ _ at hX
    change o' + n * c.bits ≤ _ at hY
    change ∀ i, i < n * c.bits → _ at hagree
    show Array.ofFn _ = Array.ofFn _
    congr 1
    funext i
    have := elem_le n c.bits i.val i.isLt
    exact hc.read_shift X Y _ _ (by omega) (by omega) fun k hk => by
      rw [Nat.add_assoc, Nat.add_assoc]; exact hagree _ (by omega)
  write_frame st o v o' w' hb hb' hw0 hw hd :=
    (foldl_write_frame hc o n _ (List.range n) (fun i hi => by simp at hi; omega) st hb).2
      o' w' hb' hw0 hw hd
  capacity_write st o v := foldl_write_capacity hc o _ (List.range n) st
  write_overwrite st st' o v j h1 h2 hb hb' := by
    have hb0 := hc.bits_pos
    have hk : (j - o) / c.bits < n := by
      have : j - o < n * c.bits := by change j < o + n * c.bits at h2; omega
      exact (Nat.div_lt_iff_lt_mul hb0).mpr this
    have hlo : (j - o) / c.bits * c.bits ≤ j - o := Nat.div_mul_le_self _ _
    have hhi : j - o < (j - o) / c.bits * c.bits + c.bits := by
      have := Nat.lt_div_mul_add (a := j - o) hb0; omega
    show CStorage.readBits ((List.range n).foldl _ st) j 1 =
      CStorage.readBits ((List.range n).foldl _ st') j 1
    rw [fold_bit_eq hc o n _ st j _ hk (by omega) (by omega) hb,
      fold_bit_eq hc o n _ st' j _ hk (by omega) (by omega) hb']
    have hen := elem_le n c.bits _ hk
    exact hc.write_overwrite _ _ _ _ j (by omega) (by omega)
      (by rw [foldl_write_capacity hc]; change o + n * c.bits ≤ capacity st at hb; omega)
      (by rw [foldl_write_capacity hc]; change o + n * c.bits ≤ capacity st' at hb'; omega)

/-- An array of `n` elements reads back as written. -/
theorem arrayValue_read_write [Inhabited α] (c : CValue α) (hc : c.Framed) (hrt : c.RoundTrip)
    (n : Nat) {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o : Nat) (xs : Array α)
    (hxs : xs.size = n) (hb : o + n * c.bits ≤ capacity st) :
    (arrayValue c n).read ((arrayValue c n).write st o xs) o = xs := by
  let g := fun (k : Nat) => xs[k]?.getD default
  show (Array.ofFn (n := n) fun j =>
    c.read ((List.range n).foldl (fun st k => c.write st (o + k * c.bits) (g k)) st)
      (o + j.val * c.bits)) = xs
  apply Array.ext
  · simp [hxs]
  · intro i h1 h2
    rw [Array.getElem_ofFn]
    rw [foldl_range_read hc hrt o n g st hb n (Nat.le_refl _) i (by simp at h1; omega)]
    simp [g, h2]

/-- Writing element `i` of an array changes that element of the array as read, and only it. -/
theorem arrayValue_read_writeElem [Inhabited α] (c : CValue α) (hc : c.Framed) (hrt : c.RoundTrip)
    (n : Nat) {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o i : Nat) (hi : i < n)
    (f : α → α) (hb : o + n * c.bits ≤ capacity st) :
    (arrayValue c n).read (c.write st (o + i * c.bits) (f (c.read st (o + i * c.bits)))) o =
      ((arrayValue c n).read st o).modify i f := by
  have hi' := elem_le n c.bits i hi
  let w := c.write st (o + i * c.bits) (f (c.read st (o + i * c.bits)))
  show (Array.ofFn (n := n) fun j => c.read w (o + j.val * c.bits)) =
    (Array.ofFn (n := n) fun j => c.read st (o + j.val * c.bits)).modify i f
  apply Array.ext
  · simp
  · intro e h1 _
    have he : e < n := by simpa using h1
    have he' := elem_le n c.bits e he
    rw [Array.getElem_ofFn, Array.getElem_modify, Array.getElem_ofFn]
    by_cases hei : i = e
    · subst hei
      simp only [if_true]
      exact hrt st _ _ (by omega)
    · simp only [hei, if_false]
      have hdisj : o + i * c.bits + c.bits ≤ o + e * c.bits ∨
          o + e * c.bits + c.bits ≤ o + i * c.bits := by
        rcases Nat.lt_or_gt_of_ne hei with h | h
        · have : (i + 1) * c.bits ≤ e * c.bits := Nat.mul_le_mul_right _ h
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · have : (e + 1) * c.bits ≤ i * c.bits := Nat.mul_le_mul_right _ h
          rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact read_write_disjoint hc hc st _ _ _ hdisj (by omega) (by omega)

/-- Writing element `i` of an array leaves a value outside the array unchanged. -/
theorem read_writeElem_disjoint {c : CValue α} {d : CValue β} (hc : c.Framed) (hd : d.Framed)
    {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o o' n i : Nat) (hi : i < n) (v : α)
    (hdisj : o + n * c.bits ≤ o' ∨ o' + d.bits ≤ o)
    (hb : o + n * c.bits ≤ capacity st) (h' : o' + d.bits ≤ capacity st) :
    d.read (c.write st (o + i * c.bits) v) o' = d.read st o' := by
  have := elem_le n c.bits i hi
  exact read_write_disjoint hc hd st _ _ v (by omega) (by omega) h'

/-- Element `i` of an array, as read, is the element's own read. -/
theorem arrayValue_getElem! [Inhabited α] (c : CValue α) (n : Nat) {σ : Type} [CStorage σ]
    (st : σ) (o i : Nat) (hi : i < n) :
    ((arrayValue c n).read st o)[i]! = c.read st (o + i * c.bits) := by
  show (Array.ofFn (n := n) fun j => c.read st (o + j.val * c.bits))[i]! = _
  simp [hi]

/-- `modify` past the end of an array changes nothing. -/
theorem modify_of_not_lt (a : Array α) (i : Nat) (f : α → α) (h : ¬ i < a.size) :
    a.modify i f = a := by
  apply Array.ext
  · simp
  · intro j _ _
    simp [Array.getElem_modify]
    omega

theorem arrayValue_size [Inhabited α] (c : CValue α) (n : Nat) {σ : Type} [CStorage σ] (st : σ)
    (o : Nat) : ((arrayValue c n).read st o).size = n :=
  Array.size_ofFn

/-! ## Well-formed structs -/

theorem mapValue_framed (c : CValue β) (hc : c.Framed) (to : α → β) (of : β → α) :
    (mapValue c to of).Framed where
  bits_pos := hc.bits_pos
  read_congr st st' o h := by
    show of (c.read st o) = of (c.read st' o)
    rw [hc.read_congr st st' o h]
  read_shift X Y o o' hX hY h := congrArg of (hc.read_shift X Y o o' hX hY h)
  write_frame st o v o' w' := hc.write_frame st o (to v) o' w'
  capacity_write st o v := hc.capacity_write st o (to v)
  write_overwrite st st' o v j := hc.write_overwrite st st' o (to v) j

/-! ## Canonical members

A member is canonical when writing back what it reads changes nothing: a `bool` byte is 0 or 1,
a bit field has no bits beyond its width, a nested struct has zero padding. Members of a
well-formed struct are canonical, so members with equal values have equal bits. -/

section Canon

variable {σ : Type} [CStorage σ] [LawfulCStorage σ]

def CValue.Canon (c : CValue α) (st : σ) (o : Nat) : Prop := c.write st o (c.read st o) = st

/-- Re-encoding what was written writes the same bits. -/
def CValue.Stable (c : CValue α) : Prop :=
  ∀ {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o : Nat) (v : α),
    o + c.bits ≤ capacity st → c.write st o (c.read (c.write st o v) o) = c.write st o v

theorem stable_of_roundTrip {c : CValue α} (h : c.RoundTrip) : c.Stable :=
  fun st o v hb => by rw [h st o v hb]

/-- Storage is equal when its bits are, range by range. -/
theorem storage_eq {st st' : σ} (hcap : capacity st = capacity st')
    (h : ∀ j, j < capacity st → CStorage.readBits st j 1 = CStorage.readBits st' j 1) : st = st' :=
  LawfulCStorage.ext st st' hcap h

theorem write_write {c : CValue α} (hc : c.Framed) (st : σ) (o : Nat) (v v' : α)
    (hb : o + c.bits ≤ capacity st) : c.write (c.write st o v) o v' = c.write st o v' := by
  apply storage_eq (by rw [hc.capacity_write, hc.capacity_write, hc.capacity_write])
  intro j hj
  rw [hc.capacity_write, hc.capacity_write] at hj
  by_cases hin : o ≤ j ∧ j < o + c.bits
  · exact hc.write_overwrite _ _ o v' j hin.1 hin.2 (by rw [hc.capacity_write]; exact hb) hb
  · rw [hc.write_frame _ o v' j 1 (by rw [hc.capacity_write]; exact hb)
        (by rw [hc.capacity_write]; omega) (by omega) (by omega) (by omega),
      hc.write_frame _ o v j 1 hb (by omega) (by omega) (by omega) (by omega),
      hc.write_frame _ o v' j 1 hb (by omega) (by omega) (by omega) (by omega)]

/-- A member is canonical after it is written, if its encoding is stable. -/
theorem canon_write {c : CValue α} (hc : c.Framed) (hs : c.Stable) (st : σ) (o : Nat) (v : α)
    (hb : o + c.bits ≤ capacity st) : c.Canon (c.write st o v) o := by
  unfold CValue.Canon
  rw [write_write hc st o v _ hb, hs st o v hb]

/-- Writing elsewhere keeps a member canonical. -/
theorem canon_write_disjoint {c : CValue α} {d : CValue β} (hc : c.Framed) (hd : d.Framed)
    {st : σ} {o : Nat} (h : c.Canon st o) (o' : Nat) (v : β)
    (hdisj : o + c.bits ≤ o' ∨ o' + d.bits ≤ o)
    (hb : o + c.bits ≤ capacity st) (hb' : o' + d.bits ≤ capacity st) :
    c.Canon (d.write st o' v) o := by
  unfold CValue.Canon at *
  rw [read_write_disjoint hd hc st o' o v (by omega) hb' hb]
  have hcap : capacity (d.write st o' v) = capacity st := hd.capacity_write st o' v
  apply storage_eq (by rw [hc.capacity_write])
  intro j hj
  rw [hc.capacity_write, hcap] at hj
  by_cases hin : o ≤ j ∧ j < o + c.bits
  · rw [hc.write_overwrite _ st o _ j hin.1 hin.2 (by rw [hcap]; exact hb) hb, h,
      hd.write_frame st o' v j 1 hb' (by omega) (by omega) (by omega) (by omega)]
  · exact hc.write_frame _ o _ j 1 (by rw [hcap]; exact hb) (by rw [hcap]; omega) (by omega)
      (by omega) (by omega)

/-- Canonical members with equal values have equal bits. -/
theorem bits_eq_of_canon {c : CValue α} (hc : c.Framed) {st st' : σ} {o : Nat}
    (h : c.Canon st o) (h' : c.Canon st' o) (hv : c.read st o = c.read st' o)
    (hb : o + c.bits ≤ capacity st) (hb' : o + c.bits ≤ capacity st') (j : Nat) (hj1 : o ≤ j)
    (hj2 : j < o + c.bits) : CStorage.readBits st j 1 = CStorage.readBits st' j 1 := by
  unfold CValue.Canon at h h'
  rw [← h, ← h', hv]
  exact hc.write_overwrite _ _ o _ j hj1 hj2 hb hb'

end Canon

/-! ## Bit fields -/

/-- Writing depends only on the low `w` bits of the value. -/
theorem writeBits_low {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o w : Nat) (x y : UInt64)
    (hw0 : 0 < w) (hw : w ≤ 64) (hb : o + w ≤ capacity st) (h : x &&& lowBits w.toUInt64 = y &&& lowBits w.toUInt64) :
    CStorage.writeBits st o w x = CStorage.writeBits st o w y := by
  apply LawfulCStorage.ext _ _ (by rw [LawfulCStorage.capacity_writeBits, LawfulCStorage.capacity_writeBits])
  intro j hj
  rw [LawfulCStorage.capacity_writeBits] at hj
  by_cases hin : o ≤ j ∧ j < o + w
  · rw [LawfulCStorage.readBits_writeBits_inner st o w x j 1 (by omega) hw hin.1 (by omega) hb,
      LawfulCStorage.readBits_writeBits_inner st o w y j 1 (by omega) hw hin.1 (by omega) hb]
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit := congrArg (fun z : UInt64 => z.toBitVec.getLsbD (j - o + i)) h
    simp [getLsbD_lowBits_ofNat w _ hw] at hbit
    simp [UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight,
      Nat.mod_eq_of_lt (show j - o < 64 by omega)]
    by_cases hi0 : i = 0
    · subst hi0
      have : j - o + 0 < w := by omega
      have hjw : j - o < w := by omega
      simp only [Nat.add_zero, hjw, decide_true, Bool.and_true] at hbit
      simp only [decide_true, Bool.and_true, Nat.add_zero]
      exact hbit
    · simp [hi0]
  · rw [LawfulCStorage.readBits_writeBits_disjoint st o w x j 1 hw0 (by omega) hw (by omega) hb
        (by omega) (by omega),
      LawfulCStorage.readBits_writeBits_disjoint st o w y j 1 hw0 (by omega) hw (by omega) hb
        (by omega) (by omega)]

/-- Bit fields of a type: decoding the low `w` bits and encoding them again restores them. -/
class LawfulCBitField (α : Type) [CBitField α] where
  width : Nat
  dual : ∀ (w : Nat) (x : UInt64), 0 < w → w ≤ width →
    CBitField.toBits (CBitField.ofBits w.toUInt64 (x &&& lowBits w.toUInt64) : α) &&& lowBits w.toUInt64 =
      x &&& lowBits w.toUInt64

theorem scalarValue_stable [CBitField α] [LawfulCBitField α] (w : Nat) (hw0 : 0 < w)
    (hw : w ≤ LawfulCBitField.width α) (hw64 : w ≤ 64) : (scalarValue w : CValue α).Stable := by
  intro σ _ _ st o v hb
  show CStorage.writeBits st o w (CBitField.toBits (CBitField.ofBits w.toUInt64
      (CStorage.readBits (CStorage.writeBits st o w (CBitField.toBits v)) o w) : α)) =
    CStorage.writeBits st o w (CBitField.toBits v)
  rw [LawfulCStorage.readBits_writeBits_same st o w _ hw0 hw64 hb]
  exact writeBits_low st o w _ _ hw0 hw64 hb (LawfulCBitField.dual w _ hw0 hw)

instance : LawfulCBitField UInt8 where
  width := 8
  dual w x hw0 hw := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [CBitField.toBits, CBitField.ofBits, getLsbD_lowBits_ofNat w _ (by omega)]
    rw [show (256#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8) from rfl,
      getLsbD_mod_pow _ 8 _ (by omega), getLsbD_mod_pow _ 8 _ (by omega),
      getLsbD_lowBits_ofNat w _ (by omega)]
    by_cases h : i < w
    · have : i < 8 := by omega
      simp [h, this]
    · simp [h]

instance : LawfulCBitField UInt16 where
  width := 16
  dual w x hw0 hw := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [CBitField.toBits, CBitField.ofBits, getLsbD_lowBits_ofNat w _ (by omega)]
    rw [show (65536#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 16) from rfl,
      getLsbD_mod_pow _ 16 _ (by omega), getLsbD_mod_pow _ 16 _ (by omega),
      getLsbD_lowBits_ofNat w _ (by omega)]
    by_cases h : i < w
    · have : i < 16 := by omega
      simp [h, this]
    · simp [h]

instance : LawfulCBitField UInt32 where
  width := 32
  dual w x hw0 hw := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [CBitField.toBits, CBitField.ofBits, getLsbD_lowBits_ofNat w _ (by omega)]
    rw [show (4294967296#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32) from rfl,
      getLsbD_mod_pow _ 32 _ (by omega), getLsbD_mod_pow _ 32 _ (by omega),
      getLsbD_lowBits_ofNat w _ (by omega)]
    by_cases h : i < w
    · have : i < 32 := by omega
      simp [h, this]
    · simp [h]

instance : LawfulCBitField UInt64 where
  width := 64
  dual w x hw0 hw := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [CBitField.toBits, CBitField.ofBits, getLsbD_lowBits_ofNat w _ (by omega)]

theorem smod_shift (w : Nat) (h0 : 0 < w) (h : w ≤ 64) :
    ((64#64 - BitVec.ofNat 64 w).smod 64#64).toNat = 64 - w := by
  have : ∀ w, w < 65 → 0 < w → ((64#64 - BitVec.ofNat 64 w).smod 64#64).toNat = 64 - w := by
    decide
  exact this w (by omega) h0

macro "lawful_signed_bits" ty:ident k:num : command =>
  `(instance : LawfulCBitField $ty where
      width := $k
      dual w x hw0 hw := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [CBitField.toBits, CBitField.ofBits, signExtend, getLsbD_lowBits_ofNat w _ (by omega),
          BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft,
          smod_shift w hw0 (by omega), Nat.mod_eq_of_lt (show w < 18446744073709551616 by omega)]
        by_cases h : i < w
        · have : i < $k := by omega
          have : 64 - w + i < 64 := by omega
          have : ¬ 64 - w + i < (18446744073709551616 - w) % 64 := by omega
          have : 64 - w + i - (18446744073709551616 - w) % 64 = i := by omega
          simp [*]
        · simp [h])

lawful_signed_bits Int8 8
lawful_signed_bits Int16 16
lawful_signed_bits Int32 32
lawful_signed_bits Int64 64

instance : LawfulCBitField Bool where
  width := 1
  dual w x hw0 hw := by
    have hw1 : w = 1 := by omega
    subst hw1
    by_cases hx : x.toBitVec.getLsbD 0
    · have : x &&& lowBits (Nat.toUInt64 1) = 1 := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp
        by_cases hj0 : j = 0 <;> simp [hj0, hx]
      rw [this]; decide
    · have : x &&& lowBits (Nat.toUInt64 1) = 0 := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp
        intro h hj0; subst hj0; exact hx h
      rw [this]; decide

/-! ## Zero storage and arrays are canonical -/

section Canon2

variable {σ : Type} [CStorage σ] [LawfulCStorage σ]

/-- Bits `[o, o + n)` are zero. -/
def AllZero (st : σ) (o n : Nat) : Prop := ∀ j, o ≤ j → j < o + n → CStorage.readBits st j 1 = 0

theorem readBits_eq_zero (st : σ) (o w : Nat) (hw : w ≤ 64) (hb : o + w ≤ capacity st)
    (h : AllZero st o w) : CStorage.readBits st o w = 0 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [LawfulCStorage.readBits_bit st o w i hw hb]
  by_cases hiw : i < w
  · rw [h (o + i) (by omega) (by omega)]; simp
  · simp [hiw]

theorem writeBits_of_allZero (st : σ) (o w : Nat) (x : UInt64) (hw0 : 0 < w) (hw : w ≤ 64)
    (hb : o + w ≤ capacity st) (hx : x &&& lowBits w.toUInt64 = 0) (h : AllZero st o w) :
    CStorage.writeBits st o w x = st := by
  rw [writeBits_low st o w x 0 hw0 hw hb (by rw [hx]; simp)]
  apply LawfulCStorage.ext _ _ (LawfulCStorage.capacity_writeBits st o w 0)
  intro j hj
  rw [LawfulCStorage.capacity_writeBits] at hj
  by_cases hin : o ≤ j ∧ j < o + w
  · rw [LawfulCStorage.readBits_writeBits_inner st o w 0 j 1 (by omega) hw hin.1 (by omega) hb,
      h j hin.1 hin.2]
    simp
  · exact LawfulCStorage.readBits_writeBits_disjoint st o w 0 j 1 hw0 (by omega) hw (by omega) hb
      (by omega) (by omega)

/-- `c` is canonical wherever its bits are zero. -/
def CValue.ZeroCanon (c : CValue α) : Prop :=
  ∀ {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o : Nat),
    o + c.bits ≤ capacity st → AllZero st o c.bits → c.Canon st o

theorem bitsValue_zeroCanon (w : Nat) (enc : α → UInt64) (dec : UInt64 → α) (h0 : 0 < w)
    (h64 : w ≤ 64) (hz : enc (dec 0) &&& lowBits w.toUInt64 = 0) : (bitsValue w enc dec).ZeroCanon := by
  intro σ _ _ st o hb h
  show CStorage.writeBits st o w (enc (dec (CStorage.readBits st o w))) = st
  rw [readBits_eq_zero st o w h64 hb h]
  exact writeBits_of_allZero st o w _ h0 h64 hb hz h

theorem scalarValue_zeroCanon [CBitField α] [LawfulCBitField α] (w : Nat) (h0 : 0 < w)
    (hw : w ≤ LawfulCBitField.width α) (h64 : w ≤ 64) : (scalarValue w : CValue α).ZeroCanon :=
  bitsValue_zeroCanon w _ _ h0 h64 (by
    have := LawfulCBitField.dual (α := α) w 0 h0 hw
    simpa using this)

theorem bool_zeroCanon : (scalarValue 8 : CValue Bool).ZeroCanon :=
  bitsValue_zeroCanon 8 _ _ (by decide) (by decide) (by decide)

variable {c : CValue α}

/-- Writes avoiding a member's bits keep it canonical. -/
theorem foldl_canon_frame (hc : c.Framed) {d : CValue β} (hd : d.Framed) (o : Nat) (g : Nat → α)
    (l : List Nat) (st : σ) (p : Nat) (h : d.Canon st p)
    (hl : ∀ i ∈ l, p + d.bits ≤ o + i * c.bits ∨ o + i * c.bits + c.bits ≤ p)
    (hb : ∀ i ∈ l, o + i * c.bits + c.bits ≤ capacity st) (hp : p + d.bits ≤ capacity st) :
    d.Canon (l.foldl (fun st i => c.write st (o + i * c.bits) (g i)) st) p := by
  induction l generalizing st with
  | nil => exact h
  | cons i l ih =>
    have hcap := hc.capacity_write st (o + i * c.bits) (g i)
    simp only [List.foldl_cons]
    apply ih _ (canon_write_disjoint hd hc h _ _ (hl i (List.mem_cons_self ..)) hp
      (hb i (List.mem_cons_self ..)))
      (fun i' hi' => hl i' (List.mem_cons_of_mem _ hi'))
      (fun i' hi' => by rw [hcap]; exact hb i' (List.mem_cons_of_mem _ hi'))
      (by rw [hcap]; exact hp)

/-- After writing a whole array of stable elements, each element is canonical. -/
theorem array_write_canon [Inhabited α] (hc : c.Framed) (hs : c.Stable) (n : Nat) (st : σ)
    (o : Nat) (xs : Array α) (hb : o + n * c.bits ≤ capacity st) (e : Nat) (he : e < n) :
    c.Canon ((arrayValue c n).write st o xs) (o + e * c.bits) := by
  show c.Canon ((List.range n).foldl _ st) _
  have hsplit : List.range n = List.range (e + 1) ++ (List.range (n - (e + 1))).map (e + 1 + ·) := by
    rw [← List.range_add]; congr 1; omega
  rw [hsplit, List.foldl_append, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hee := elem_le n c.bits e he
  have hcap0 := foldl_write_capacity hc o (fun i => xs[i]?.getD default) (List.range e) st
  have hcap : capacity (c.write ((List.range e).foldl (fun st i => c.write st (o + i * c.bits)
      (xs[i]?.getD default)) st) (o + e * c.bits) (xs[e]?.getD default)) = capacity st := by
    rw [hc.capacity_write, hcap0]
  apply foldl_canon_frame hc hc o _ _ _ _ (canon_write hc hs _ _ _ (by rw [hcap0]; omega))
  · intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨t, _, rfl⟩ := hi
    left
    have : (e + 1) * c.bits ≤ (e + 1 + t) * c.bits := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega
  · intro i hi
    simp only [List.mem_map, List.mem_range] at hi
    obtain ⟨t, _, rfl⟩ := hi
    rw [hcap]; have := elem_le n c.bits (e + 1 + t) (by omega); omega
  · rw [hcap]; omega

/-- An array whose elements are canonical is canonical. -/
theorem array_canon [Inhabited α] (_hc : c.Framed) (n : Nat) (st : σ) (o : Nat)
    (_hb : o + n * c.bits ≤ capacity st) (h : ∀ e, e < n → c.Canon st (o + e * c.bits)) :
    (arrayValue c n).Canon st o := by
  show (List.range n).foldl (fun st' i => c.write st' (o + i * c.bits)
    ((Array.ofFn (n := n) fun j => c.read st (o + j.val * c.bits))[i]?.getD default)) st = st
  have : ∀ k, k ≤ n → (List.range k).foldl (fun st' i => c.write st' (o + i * c.bits)
      ((Array.ofFn (n := n) fun j => c.read st (o + j.val * c.bits))[i]?.getD default)) st = st := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have : (Array.ofFn (n := n) fun j => c.read st (o + j.val * c.bits))[k]?.getD default =
          c.read st (o + k * c.bits) := by simp [show k < n by omega]
      rw [this]
      exact h k (by omega)
  exact this n (Nat.le_refl _)

end Canon2


/-! ## Faithful members -/

/-- `FaithfulCValue α`: a `α` member reads back what was written and is canonical when its bits are
zero. Structs whose members are all faithful get extensionality. -/
class FaithfulCValue (α : Type) [c : CValue α] : Prop extends LawfulCValue α where
  zeroCanon : c.ZeroCanon

instance : FaithfulCValue Bool := { zeroCanon := bool_zeroCanon }
instance : FaithfulCValue UInt8 := { zeroCanon := scalarValue_zeroCanon 8 (by decide) (by decide) (by decide) }
instance : FaithfulCValue UInt16 := { zeroCanon := scalarValue_zeroCanon 16 (by decide) (by decide) (by decide) }
instance : FaithfulCValue UInt32 := { zeroCanon := scalarValue_zeroCanon 32 (by decide) (by decide) (by decide) }
instance : FaithfulCValue UInt64 := { zeroCanon := scalarValue_zeroCanon 64 (by decide) (by decide) (by decide) }
instance : FaithfulCValue Int8 := { zeroCanon := scalarValue_zeroCanon 8 (by decide) (by decide) (by decide) }
instance : FaithfulCValue Int16 := { zeroCanon := scalarValue_zeroCanon 16 (by decide) (by decide) (by decide) }
instance : FaithfulCValue Int32 := { zeroCanon := scalarValue_zeroCanon 32 (by decide) (by decide) (by decide) }
instance : FaithfulCValue Int64 := { zeroCanon := scalarValue_zeroCanon 64 (by decide) (by decide) (by decide) }
instance : FaithfulCValue USize :=
  { zeroCanon := bitsValue_zeroCanon 64 _ _ (by decide) (by decide) (by simp [CBitField.toBits, CBitField.ofBits]) }
instance : FaithfulCValue ISize :=
  { zeroCanon := bitsValue_zeroCanon 64 _ _ (by decide) (by decide) (by simp [CBitField.toBits, CBitField.ofBits]; rfl) }
instance : FaithfulCValue Float := { zeroCanon := bitsValue_zeroCanon 64 _ _ (by decide) (by decide) (by decide) }
instance : FaithfulCValue Float32 := { zeroCanon := bitsValue_zeroCanon 32 _ _ (by decide) (by decide) (by decide) }

/-- Bits read back are already masked to their width. -/
theorem readBits_masked {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o w : Nat) (hw : w ≤ 64)
    (hb : o + w ≤ capacity st) :
    CStorage.readBits st o w &&& lowBits w.toUInt64 = CStorage.readBits st o w := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, getLsbD_lowBits_ofNat w _ hw]
  rw [LawfulCStorage.readBits_bit st o w i hw hb]
  by_cases h : i < w <;> simp [h]

/-- Writing back the bits just read changes nothing. -/
theorem writeBits_readBits {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o w : Nat)
    (hw0 : 0 < w) (hw : w ≤ 64) (hb : o + w ≤ capacity st) :
    CStorage.writeBits st o w (CStorage.readBits st o w) = st := by
  apply LawfulCStorage.ext _ _ (LawfulCStorage.capacity_writeBits ..)
  intro j hj
  rw [LawfulCStorage.capacity_writeBits] at hj
  by_cases hin : o ≤ j ∧ j < o + w
  · rw [LawfulCStorage.readBits_writeBits_inner st o w _ j 1 (by decide) hw hin.1 (by omega) hb]
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [LawfulCStorage.readBits_bit st j 1 i (by decide) (by omega)]
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, getLsbD_lowBits_ofNat 1 _ (by decide),
      UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
    have hs : (UInt64.toBitVec (j - o).toUInt64 % 64).toNat = j - o := by
      have : j - o < 64 := by omega
      simp [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (Nat.lt_trans this (by decide : 64 < 2 ^ 64))]
    rw [hs, LawfulCStorage.readBits_bit st o w _ hw hb]
    by_cases h0 : i = 0
    · subst h0; simp [show j - o < w by omega, show o + (j - o) = j by omega]
    · simp [show ¬ i < 1 by omega]
  · exact LawfulCStorage.readBits_writeBits_disjoint st o w _ j 1 hw0 (by decide) hw (by decide) hb
      (by omega) (by omega)

/-- `c` is canonical whatever its bits: every bit pattern is a value that writes back as itself.
True of integers and bit fields; not of a `bool` byte, which reads 2 as `true` and writes 1. -/
def CValue.AlwaysCanon (c : CValue α) : Prop :=
  ∀ {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o : Nat),
    o + c.bits ≤ capacity st → c.Canon st o

theorem scalarValue_alwaysCanon [CBitField α] [LawfulCBitField α] (w : Nat) (hw0 : 0 < w)
    (hw : w ≤ LawfulCBitField.width α) (hw64 : w ≤ 64) : (scalarValue w : CValue α).AlwaysCanon := by
  intro σ _ _ st o hb
  show CStorage.writeBits st o w (CBitField.toBits (CBitField.ofBits w.toUInt64
    (CStorage.readBits st o w) : α)) = st
  have hm := readBits_masked st o w hw64 hb
  have hd := LawfulCBitField.dual (α := α) w (CStorage.readBits st o w) hw0 hw
  rw [hm] at hd
  rw [writeBits_low st o w _ (CStorage.readBits st o w) hw0 hw64 hb (by rw [hd, hm])]
  exact writeBits_readBits st o w hw0 hw64 hb

/-- A member stored as bits it decodes and encodes back unchanged is canonical whatever its bits. -/
theorem bitsValue_alwaysCanon (w : Nat) (enc : α → UInt64) (dec : UInt64 → α) (hw0 : 0 < w)
    (hw64 : w ≤ 64) (h : ∀ x, enc (dec (x &&& lowBits w.toUInt64)) &&& lowBits w.toUInt64 =
      x &&& lowBits w.toUInt64) : (bitsValue w enc dec).AlwaysCanon := by
  intro σ _ _ st o hb
  show CStorage.writeBits st o w (enc (dec (CStorage.readBits st o w))) = st
  have hm := readBits_masked st o w hw64 hb
  have hd := h (CStorage.readBits st o w)
  rw [hm] at hd
  rw [writeBits_low st o w _ (CStorage.readBits st o w) hw0 hw64 hb (by rw [hd, hm])]
  exact writeBits_readBits st o w hw0 hw64 hb

/-- `AlwaysCanonCValue α`: every bit pattern of a `α` member is canonical, so a struct's invariant
need not mention it. -/
class AlwaysCanonCValue (α : Type) [c : CValue α] : Prop where
  always : c.AlwaysCanon

instance : AlwaysCanonCValue UInt8 := ⟨scalarValue_alwaysCanon 8 (by decide) (by decide) (by decide)⟩
instance : AlwaysCanonCValue UInt16 := ⟨scalarValue_alwaysCanon 16 (by decide) (by decide) (by decide)⟩
instance : AlwaysCanonCValue UInt32 := ⟨scalarValue_alwaysCanon 32 (by decide) (by decide) (by decide)⟩
instance : AlwaysCanonCValue UInt64 := ⟨scalarValue_alwaysCanon 64 (by decide) (by decide) (by decide)⟩
instance : AlwaysCanonCValue Int8 := ⟨scalarValue_alwaysCanon 8 (by decide) (by decide) (by decide)⟩
instance : AlwaysCanonCValue Int16 := ⟨scalarValue_alwaysCanon 16 (by decide) (by decide) (by decide)⟩
instance : AlwaysCanonCValue Int32 := ⟨scalarValue_alwaysCanon 32 (by decide) (by decide) (by decide)⟩
instance : AlwaysCanonCValue Int64 := ⟨scalarValue_alwaysCanon 64 (by decide) (by decide) (by decide)⟩

/-- A bit field written with what another one read reads that back. -/
theorem scalarValue_reread [CBitField α] [LawfulCBitField α] (w : Nat) (hw0 : 0 < w)
    (hw : w ≤ LawfulCBitField.width α) (hw64 : w ≤ 64) {σ : Type} [CStorage σ] [LawfulCStorage σ]
    (st st' : σ) (o : Nat) (hb : o + w ≤ capacity st) (hb' : o + w ≤ capacity st') :
    (scalarValue w : CValue α).read ((scalarValue w : CValue α).write st o
      ((scalarValue w : CValue α).read st' o)) o = (scalarValue w : CValue α).read st' o := by
  show CBitField.ofBits w.toUInt64 (CStorage.readBits (CStorage.writeBits st o w
      (CBitField.toBits (CBitField.ofBits w.toUInt64 (CStorage.readBits st' o w) : α))) o w) =
    (CBitField.ofBits w.toUInt64 (CStorage.readBits st' o w) : α)
  rw [LawfulCStorage.readBits_writeBits_same st o w _ hw0 hw64 hb]
  have hm := readBits_masked st' o w hw64 hb'
  have := LawfulCBitField.dual (α := α) w (CStorage.readBits st' o w) hw0 hw
  rw [hm] at this
  rw [this]

/-- A faithful member written with what another one read reads that back. -/
theorem reread_of_roundTrip {c : CValue α} (h : c.RoundTrip) {σ : Type} [CStorage σ]
    [LawfulCStorage σ] (st st' : σ) (o : Nat) (hb : o + c.bits ≤ capacity st) :
    c.read (c.write st o (c.read st' o)) o = c.read st' o := h st o _ hb

/-- Zero storage. -/
theorem allZero_uint8 (o n : Nat) : AllZero (0 : UInt8) o n := fun j _ _ => readBits_zero_uint j 1
theorem allZero_uint16 (o n : Nat) : AllZero (0 : UInt16) o n := fun j _ _ => readBits_zero_uint j 1
theorem allZero_uint32 (o n : Nat) : AllZero (0 : UInt32) o n := fun j _ _ => readBits_zero_uint j 1
theorem allZero_uint64 (o n : Nat) : AllZero (0 : UInt64) o n := fun j _ _ => readBits_zero_uint j 1
/-- Stated once so struct proofs need not evaluate `zeroBytes n`, which recurses `n` deep. -/
theorem capacity_zeroBytes (n : Nat) : capacity (zeroBytes n) = 8 * n := by
  show 8 * (zeroBytes n).size = 8 * n; simp [zeroBytes, ByteArray.size]

theorem allZero_bytes (k o n : Nat) : AllZero (zeroBytes k) o n :=
  fun j _ _ => readBits_zeroBytes k j 1 (by omega)

/-- Equal arrays have equal elements. -/
theorem array_elem_eq [Inhabited α] (c : CValue α) (n : Nat) {σ : Type} [CStorage σ] {st st' : σ}
    {o : Nat} (h : (arrayValue c n).read st o = (arrayValue c n).read st' o) (e : Nat) (he : e < n) :
    c.read st (o + e * c.bits) = c.read st' (o + e * c.bits) := by
  have := congrArg (fun a : Array α => a[e]?) h
  change (Array.ofFn (n := n) fun i => c.read st (o + i.val * c.bits))[e]? =
    (Array.ofFn (n := n) fun i => c.read st' (o + i.val * c.bits))[e]? at this
  simpa [he] using this

/-- A bit field's value, truncated to its width again, is unchanged. -/
theorem scalarValue_trunc [CBitField α] [LawfulCBitField α] (w : Nat) (hw0 : 0 < w)
    (hw : w ≤ LawfulCBitField.width α) (hw64 : w ≤ 64) {σ : Type} [CStorage σ] [LawfulCStorage σ]
    (st : σ) (o : Nat) (hb : o + w ≤ capacity st) :
    CBitField.ofBits w.toUInt64 (CBitField.toBits ((scalarValue w : CValue α).read st o) &&&
      lowBits w.toUInt64) = (scalarValue w : CValue α).read st o := by
  show CBitField.ofBits w.toUInt64 (CBitField.toBits (CBitField.ofBits w.toUInt64
      (CStorage.readBits st o w) : α) &&& lowBits w.toUInt64) =
    (CBitField.ofBits w.toUInt64 (CStorage.readBits st o w) : α)
  have hm := readBits_masked st o w hw64 hb
  have := LawfulCBitField.dual (α := α) w (CStorage.readBits st o w) hw0 hw
  rw [hm] at this
  rw [this]

/-- The bits of a `uint8_t`..`uint64_t` storage above `b` are its padding. -/
macro "uint_low" ty:ident k:num : command =>
  `(theorem $(Lean.mkIdent (.mkSimple s!"{ty.getId}_low_of_padding")) (st : $ty) (b : Nat) (hb : b ≤ $k)
      (hpad : ∀ j, b ≤ j → j < $k → CStorage.readBits st j 1 = 0) :
      CBitField.toBits st &&& lowBits b.toUInt64 = CBitField.toBits st := by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, getLsbD_lowBits_ofNat b _ (by omega)]
    by_cases h : i < b
    · simp [h]
    · simp only [h, decide_false, Bool.and_false]
      by_cases hk : i < $k
      · have := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0) (hpad i (by omega) hk)
        change (getBits _ _ _).toBitVec.getLsbD 0 = _ at this
        rw [getBits_one _ i (by omega)] at this
        simpa [CBitField.toBits] using this.symm
      · simp [CBitField.toBits, $(Lean.mkIdent (ty.getId ++ `toBitVec_toUInt64)):ident,
          BitVec.getLsbD_setWidth, hk]
        intro _
        exact BitVec.getLsbD_of_ge _ _ (by omega))

uint_low UInt8 8
uint_low UInt16 16
uint_low UInt32 32
theorem UInt64_low_of_padding (st : UInt64) (b : Nat) (hb : b ≤ 64)
    (hpad : ∀ j, b ≤ j → j < 64 → CStorage.readBits st j 1 = 0) :
    CBitField.toBits st &&& lowBits b.toUInt64 = CBitField.toBits st := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, getLsbD_lowBits_ofNat b _ (by omega)]
  by_cases h : i < b
  · simp [h]
  · simp only [h, decide_false, Bool.and_false]
    have := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0) (hpad i (by omega) hi)
    change (getBits _ _ _).toBitVec.getLsbD 0 = _ at this
    rw [getBits_one _ i (by omega)] at this
    simpa [CBitField.toBits] using this.symm

/-- An all-zero region reads as zero bytes. -/
theorem bytes_read_zero {σ : Type} [CStorage σ] [LawfulCStorage σ] (st : σ) (o n : Nat)
    (hb : o + n * 8 ≤ capacity st) (hz : AllZero st o (n * 8)) :
    (arrayValue (inferInstance : CValue UInt8) n).read st o = (zeroBytes n).data := by
  change (Array.ofFn (n := n) fun j => (scalarValue 8 : CValue UInt8).read st (o + j.val * 8)) = _
  apply Array.ext
  · simp [zeroBytes]
  · intro i h1 h2
    rw [Array.getElem_ofFn]
    have hi : i < n := by simpa using h1
    have := elem_le n 8 i hi
    show CBitField.ofBits (8 : Nat).toUInt64 (CStorage.readBits st (o + i * 8) 8) = _
    rw [readBits_eq_zero st (o + i * 8) 8 (by decide) (by omega)
      (fun j h1 h2 => hz j (by omega) (by omega))]
    simp [zeroBytes, CBitField.ofBits]

/-! ## Members at known offsets

A struct's members have literal offsets and widths, so the side conditions of the lemmas above are
closed facts about numbers. These forms take them as `Nat.ble a b = true`, which the kernel checks
by evaluation when the generated proofs pass `rfl`. That is far cheaper than running `omega` for
every pair of members. -/

section Known

variable {σ : Type} [CStorage σ] [LawfulCStorage σ]

theorem bnd {c : CValue α} {st : σ} {cap w : Nat} (hcap : capacity st = cap) (hw : c.bits = w)
    {o : Nat} (h : Nat.ble (o + w) cap = true) : o + c.bits ≤ capacity st := by
  have := Nat.le_of_ble_eq_true h; omega

theorem arr_bnd {c : CValue α} {st : σ} {cap w : Nat} (hcap : capacity st = cap) (hw : c.bits = w)
    {o n : Nat} (h : Nat.ble (o + n * w) cap = true) : o + n * c.bits ≤ capacity st := by
  have := Nat.le_of_ble_eq_true h; subst hw; omega

theorem elem_bnd {c : CValue α} {st : σ} {cap w : Nat} (hcap : capacity st = cap)
    (hw : c.bits = w) {o n e : Nat} (he : e < n) (h : Nat.ble (o + n * w) cap = true) :
    o + e * w + c.bits ≤ capacity st := by
  have := Nat.le_of_ble_eq_true h; have := elem_le n w e he; omega

theorem disj_lt {c : CValue α} {d : CValue β} {wc wd : Nat} (hwc : c.bits = wc) (_hwd : d.bits = wd)
    {o o' : Nat} (h : Nat.ble (o + wc) o' = true) : o + c.bits ≤ o' ∨ o' + d.bits ≤ o :=
  Or.inl (hwc ▸ Nat.le_of_ble_eq_true h)

theorem disj_gt {c : CValue α} {d : CValue β} {wc wd : Nat} (_hwc : c.bits = wc) (hwd : d.bits = wd)
    {o o' : Nat} (h : Nat.ble (o' + wd) o = true) : o + c.bits ≤ o' ∨ o' + d.bits ≤ o :=
  Or.inr (hwd ▸ Nat.le_of_ble_eq_true h)

/-- Element `e` of an array at `o` and a value at `o'`. -/
theorem elem_disj {c : CValue α} {d : CValue β} {wc wd : Nat} (hwc : c.bits = wc)
    (hwd : d.bits = wd) {o o' n e : Nat} (he : e < n)
    (h : Nat.ble (o + n * wc) o' = true ∨ Nat.ble (o' + wd) o = true) :
    o + e * wc + c.bits ≤ o' ∨ o' + d.bits ≤ o + e * wc := by
  have := elem_le n wc e he
  rcases h with h | h <;> have := Nat.le_of_ble_eq_true h <;> omega

/-- A value at `o` and element `i` of an array at `o'`. -/
theorem disj_elem {c : CValue α} {d : CValue β} {wc wd : Nat} (hwc : c.bits = wc)
    (hwd : d.bits = wd) {o o' m i : Nat} (hi : i < m)
    (h : Nat.ble (o + wc) o' = true ∨ Nat.ble (o' + m * wd) o = true) :
    o + c.bits ≤ o' + i * wd ∨ o' + i * wd + d.bits ≤ o := by
  have := elem_le m wd i hi
  rcases h with h | h <;> have := Nat.le_of_ble_eq_true h <;> omega

/-- Element `e` of an array at `o` and element `i` of another at `o'`. -/
theorem elem_disj_elem {c : CValue α} {d : CValue β} {wc wd : Nat} (hwc : c.bits = wc)
    (hwd : d.bits = wd) {o o' n m e i : Nat} (he : e < n) (hi : i < m)
    (h : Nat.ble (o + n * wc) o' = true ∨ Nat.ble (o' + m * wd) o = true) :
    o + e * wc + c.bits ≤ o' + i * wd ∨ o' + i * wd + d.bits ≤ o + e * wc := by
  have := elem_le n wc e he
  have := elem_le m wd i hi
  rcases h with h | h <;> have := Nat.le_of_ble_eq_true h <;> omega

/-- Two different elements of one array. -/
theorem elem_disj_ne {c : CValue α} {w : Nat} (hw : c.bits = w) {o e i : Nat} (hne : e ≠ i) :
    o + e * w + c.bits ≤ o + i * w ∨ o + i * w + c.bits ≤ o + e * w := by
  subst hw
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : (e + 1) * c.bits ≤ i * c.bits := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · have : (i + 1) * c.bits ≤ e * c.bits := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- Writing a value at `o` keeps the bits outside every member zero. -/
theorem pad_write {c : CValue α} (hc : c.Framed) {st : σ} {cap o w : Nat} {P : Nat → Prop}
    (hcap : capacity st = cap) (hw : c.bits = w) (hb : Nat.ble (o + w) cap = true)
    (hP : ∀ j, o ≤ j → j < o + w → P j)
    (hpad : ∀ j, j < cap → ¬ P j → CStorage.readBits st j 1 = 0) (v : α) :
    ∀ j, j < cap → ¬ P j → CStorage.readBits (c.write st o v) j 1 = 0 := by
  intro j hj hn
  have hb := Nat.le_of_ble_eq_true hb
  have hout : ¬ (o ≤ j ∧ j < o + w) := fun h => hn (hP j h.1 h.2)
  rw [hc.write_frame st o v j 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact hpad j hj hn

/-- Writing element `i` of an array at `o` keeps the bits outside every member zero. -/
theorem pad_write_elem {c : CValue α} (hc : c.Framed) {st : σ} {cap o w n i : Nat}
    {P : Nat → Prop} (hcap : capacity st = cap) (hw : c.bits = w) (hi : i < n)
    (hb : Nat.ble (o + n * w) cap = true) (hP : ∀ j, o ≤ j → j < o + n * w → P j)
    (hpad : ∀ j, j < cap → ¬ P j → CStorage.readBits st j 1 = 0) (v : α) :
    ∀ j, j < cap → ¬ P j → CStorage.readBits (c.write st (o + i * w) v) j 1 = 0 := by
  intro j hj hn
  have hb := Nat.le_of_ble_eq_true hb
  have := elem_le n w i hi
  have hout : ¬ (o ≤ j ∧ j < o + n * w) := fun h => hn (hP j h.1 h.2)
  rw [hc.write_frame st _ v j 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact hpad j hj hn

/-- Writing element `i` keeps every element of the array canonical. -/
theorem canon_write_elem {c : CValue α} (hc : c.Framed) (hs : c.Stable) {st : σ} {cap w : Nat}
    (hcap : capacity st = cap) (hw : c.bits = w) {o n : Nat} (hb : Nat.ble (o + n * w) cap = true)
    (h : ∀ e, e < n → c.Canon st (o + e * w)) (i : Nat) (hi : i < n) (v : α) :
    ∀ e, e < n → c.Canon (c.write st (o + i * w) v) (o + e * w) := by
  intro e he
  by_cases heq : e = i
  · subst heq; exact canon_write hc hs st _ v (elem_bnd hcap hw he hb)
  · exact canon_write_disjoint hc hc (h e he) _ v (elem_disj_ne hw heq) (elem_bnd hcap hw he hb)
      (elem_bnd hcap hw hi hb)

/-- Bit `j` of two well-formed storages agrees when it lies in a member with equal values. -/
theorem bits_eq_known {c : CValue α} (hc : c.Framed) {st st' : σ} {cap w o : Nat}
    (hcap : capacity st = cap) (hcap' : capacity st' = cap) (hw : c.bits = w)
    (hb : Nat.ble (o + w) cap = true) (h : c.Canon st o) (h' : c.Canon st' o)
    (hv : c.read st o = c.read st' o) (j : Nat) (hj : o ≤ j ∧ j < o + w) :
    CStorage.readBits st j 1 = CStorage.readBits st' j 1 :=
  bits_eq_of_canon hc h h' hv (bnd hcap hw hb) (bnd hcap' hw hb) j hj.1 (hw ▸ hj.2)

/-- The same, for a bit in an array member. -/
theorem bits_eq_known_elem [Inhabited α] {c : CValue α} (hc : c.Framed) {st st' : σ}
    {cap w o n : Nat} (hcap : capacity st = cap) (hcap' : capacity st' = cap) (hw : c.bits = w)
    (hb : Nat.ble (o + n * w) cap = true) (h : ∀ e, e < n → c.Canon st (o + e * w))
    (h' : ∀ e, e < n → c.Canon st' (o + e * w))
    (hv : (arrayValue c n).read st o = (arrayValue c n).read st' o) (j : Nat)
    (hj : o ≤ j ∧ j < o + n * w) : CStorage.readBits st j 1 = CStorage.readBits st' j 1 := by
  subst hw
  have hpos := hc.bits_pos
  have hq : (j - o) / c.bits < n := by
    apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm]; omega
  have hlo : (j - o) / c.bits * c.bits ≤ j - o := Nat.div_mul_le_self _ _
  have hhi : j - o < (j - o) / c.bits * c.bits + c.bits := by
    have := Nat.lt_div_mul_add (a := j - o) hpos; omega
  exact bits_eq_of_canon hc (h _ hq) (h' _ hq) (array_elem_eq c n hv _ hq)
    (elem_bnd hcap rfl hq hb) (elem_bnd hcap' rfl hq hb) j (by omega) (by omega)

/-! Facts about members, with their side conditions as closed `Nat.ble` facts. -/

theorem scalarValue_framed' [CBitField α] (w : Nat) (h0 : Nat.ble 1 w = true)
    (h64 : Nat.ble w 64 = true) : (scalarValue w : CValue α).Framed :=
  bitsValue_framed w _ _ (Nat.le_of_ble_eq_true h0) (Nat.le_of_ble_eq_true h64)

theorem scalarValue_stable' [CBitField α] [LawfulCBitField α] (w : Nat) (h0 : Nat.ble 1 w = true)
    (hw : Nat.ble w (LawfulCBitField.width α) = true) (h64 : Nat.ble w 64 = true) :
    (scalarValue w : CValue α).Stable :=
  scalarValue_stable w (Nat.le_of_ble_eq_true h0) (Nat.le_of_ble_eq_true hw)
    (Nat.le_of_ble_eq_true h64)

theorem scalarValue_zeroCanon' [CBitField α] [LawfulCBitField α] (w : Nat)
    (h0 : Nat.ble 1 w = true) (hw : Nat.ble w (LawfulCBitField.width α) = true)
    (h64 : Nat.ble w 64 = true) : (scalarValue w : CValue α).ZeroCanon :=
  scalarValue_zeroCanon w (Nat.le_of_ble_eq_true h0) (Nat.le_of_ble_eq_true hw)
    (Nat.le_of_ble_eq_true h64)

theorem scalarValue_alwaysCanon' [CBitField α] [LawfulCBitField α] (w : Nat)
    (h0 : Nat.ble 1 w = true) (hw : Nat.ble w (LawfulCBitField.width α) = true)
    (h64 : Nat.ble w 64 = true) : (scalarValue w : CValue α).AlwaysCanon :=
  scalarValue_alwaysCanon w (Nat.le_of_ble_eq_true h0) (Nat.le_of_ble_eq_true hw)
    (Nat.le_of_ble_eq_true h64)

theorem arrayValue_framed' [Inhabited α] (c : CValue α) (hc : c.Framed) (n : Nat)
    (hn : Nat.ble 1 n = true) : (arrayValue c n).Framed :=
  arrayValue_framed c hc n (Nat.le_of_ble_eq_true hn)

theorem canon_known {c : CValue α} (h : c.AlwaysCanon) {st : σ} {cap w : Nat}
    (hcap : capacity st = cap) (hw : c.bits = w) {o : Nat} (hb : Nat.ble (o + w) cap = true) :
    c.Canon st o :=
  h st o (bnd hcap hw hb)

theorem canon_known_elem {c : CValue α} (h : c.AlwaysCanon) {st : σ} {cap w : Nat}
    (hcap : capacity st = cap) (hw : c.bits = w) {o n : Nat} (hb : Nat.ble (o + n * w) cap = true) :
    ∀ e, e < n → c.Canon st (o + e * w) :=
  fun _ he => h st _ (elem_bnd hcap hw he hb)

end Known


/-! A struct over 8 bytes is a `ByteArray` of `n` bytes, stored as `mapValue` of its bytes. These
prove its `FaithfulCValue` instance once, from the struct's own `storage_size` and `cast_self`. -/

theorem bytes_framed {S : Type} (n : Nat) (hn : Nat.ble 1 n = true) (to : S → Array UInt8)
    (of : Array UInt8 → S) : (mapValue (arrayValue (inferInstance : CValue UInt8) n) to of).Framed :=
  mapValue_framed _ (arrayValue_framed _ FramedCValue.framed n (Nat.le_of_ble_eq_true hn)) _ _

theorem bytes_roundTrip {S : Type} (n : Nat) (to : S → Array UInt8) (of : Array UInt8 → S)
    (hsize : ∀ s, (to s).size = n) (hof : ∀ s, of (to s) = s) :
    (mapValue (arrayValue (inferInstance : CValue UInt8) n) to of).RoundTrip := by
  intro σ _ _ st o v hb
  show of ((arrayValue (inferInstance : CValue UInt8) n).read
    ((arrayValue (inferInstance : CValue UInt8) n).write st o (to v)) o) = v
  rw [arrayValue_read_write _ FramedCValue.framed LawfulCValue.roundTrip n st o _ (hsize v) hb]
  exact hof v

theorem bytes_zeroCanon {S : Type} (n : Nat) (to : S → Array UInt8) (of : Array UInt8 → S)
    (hzero : to (of (zeroBytes n).data) = (zeroBytes n).data) :
    (mapValue (arrayValue (inferInstance : CValue UInt8) n) to of).ZeroCanon := by
  intro σ _ _ st o hb hz
  have hb' : o + n * 8 ≤ capacity st := hb
  have hz' : AllZero st o (n * 8) := hz
  have hread := bytes_read_zero st o n hb' hz'
  show (arrayValue (inferInstance : CValue UInt8) n).write st o
    (to (of ((arrayValue (inferInstance : CValue UInt8) n).read st o))) = st
  rw [hread, hzero, ← hread]
  exact array_canon FramedCValue.framed n st o (by have : CValue.bits UInt8 = 8 := rfl; omega)
    fun e he =>
      have := elem_le n 8 e he
      FaithfulCValue.zeroCanon st (o + e * 8) (by have : CValue.bits UInt8 = 8 := rfl; omega)
        (fun j h1 h2 => hz' j (by omega) (by have : CValue.bits UInt8 = 8 := rfl; omega))


/-! A fixed array (`cstyle_fixed_array%`) of `n` elements of `α` is stored as `mapValue` of its
`Array`. These prove its `FaithfulCValue` instance from its size. -/

theorem fixed_framed {S α : Type} [Inhabited α] [CValue α] [FramedCValue α] (n : Nat)
    (hn : Nat.ble 1 n = true) (to : S → Array α) (of : Array α → S) :
    (mapValue (arrayValue (inferInstance : CValue α) n) to of).Framed :=
  mapValue_framed _ (arrayValue_framed _ FramedCValue.framed n (Nat.le_of_ble_eq_true hn)) _ _

theorem fixed_roundTrip {S α : Type} [Inhabited α] [CValue α] [LawfulCValue α] (n : Nat)
    (to : S → Array α) (of : Array α → S) (hsize : ∀ s, (to s).size = n)
    (hof : ∀ s, of (to s) = s) :
    (mapValue (arrayValue (inferInstance : CValue α) n) to of).RoundTrip := by
  intro σ _ _ st o v hb
  show of ((arrayValue (inferInstance : CValue α) n).read
    ((arrayValue (inferInstance : CValue α) n).write st o (to v)) o) = v
  rw [arrayValue_read_write _ FramedCValue.framed LawfulCValue.roundTrip n st o _ (hsize v) hb]
  exact hof v

theorem fixed_zeroCanon {S α : Type} [Inhabited α] [CValue α] [FaithfulCValue α] (n : Nat)
    (to : S → Array α) (of : Array α → S) (hto : ∀ xs : Array α, xs.size = n → to (of xs) = xs) :
    (mapValue (arrayValue (inferInstance : CValue α) n) to of).ZeroCanon := by
  intro σ _ _ st o hb hz
  have hb' : o + n * (inferInstance : CValue α).bits ≤ capacity st := hb
  have hz' : AllZero st o (n * (inferInstance : CValue α).bits) := hz
  show (arrayValue (inferInstance : CValue α) n).write st o
    (to (of ((arrayValue (inferInstance : CValue α) n).read st o))) = st
  rw [hto _ (arrayValue_size _ n st o)]
  exact array_canon FramedCValue.framed n st o hb' fun e he =>
    have := elem_le n (inferInstance : CValue α).bits e he
    FaithfulCValue.zeroCanon st (o + e * (inferInstance : CValue α).bits) (by omega)
      (fun j h1 h2 => hz' j (by omega) (by omega))

/-! A struct of up to 8 bytes is a `uint8_t`..`uint64_t` `τ`, stored as `bitsValue` of its bits.
These prove its `FaithfulCValue` instance once. -/

theorem ofBits_toBits_UInt8 (x : UInt8) : (CBitField.ofBits 64 (CBitField.toBits x) : UInt8) = x := by
  simp [CBitField.toBits, CBitField.ofBits]
theorem ofBits_toBits_UInt16 (x : UInt16) : (CBitField.ofBits 64 (CBitField.toBits x) : UInt16) = x := by
  simp [CBitField.toBits, CBitField.ofBits]
theorem ofBits_toBits_UInt32 (x : UInt32) : (CBitField.ofBits 64 (CBitField.toBits x) : UInt32) = x := by
  simp [CBitField.toBits, CBitField.ofBits]
theorem ofBits_toBits_UInt64 (x : UInt64) : (CBitField.ofBits 64 (CBitField.toBits x) : UInt64) = x := by
  simp [CBitField.toBits, CBitField.ofBits]

/-- Bit `j` at or past `b` is outside a member that ends by `b`. -/
theorem not_in_of_ge {b j o w : Nat} (hj : b ≤ j) (h : Nat.ble (o + w) b = true)
    (hm : o ≤ j ∧ j < o + w) : False := by
  have := Nat.le_of_ble_eq_true h; omega

theorem word_roundTrip {S τ : Type} [CBitField τ] (b : Nat) (h0 : Nat.ble 1 b = true)
    (h64 : Nat.ble b 64 = true) (get : S → τ) (of : τ → S)
    (hlow : ∀ s, CBitField.toBits (get s) &&& lowBits b.toUInt64 = CBitField.toBits (get s))
    (hbits : ∀ x : τ, (CBitField.ofBits 64 (CBitField.toBits x) : τ) = x)
    (hof : ∀ s, of (get s) = s) :
    (bitsValue b (fun s => CBitField.toBits (get s)) (fun x => of (CBitField.ofBits 64 x))).RoundTrip := by
  intro σ _ _ st o v hb
  show of (CBitField.ofBits 64 (CStorage.readBits (CStorage.writeBits st o b
    (CBitField.toBits (get v))) o b)) = v
  rw [LawfulCStorage.readBits_writeBits_same st o b _ (Nat.le_of_ble_eq_true h0)
    (Nat.le_of_ble_eq_true h64) hb, hlow v, hbits]
  exact hof v

theorem word_zeroCanon {S τ : Type} [CBitField τ] (b : Nat) (h0 : Nat.ble 1 b = true)
    (h64 : Nat.ble b 64 = true) (get : S → τ) (of : τ → S)
    (hzero : CBitField.toBits (get (of (CBitField.ofBits 64 0))) = 0) :
    (bitsValue b (fun s => CBitField.toBits (get s)) (fun x => of (CBitField.ofBits 64 x))).ZeroCanon := by
  intro σ _ _ st o hb hz
  show CStorage.writeBits st o b (CBitField.toBits (get (of (CBitField.ofBits 64
    (CStorage.readBits st o b))))) = st
  rw [readBits_eq_zero st o b (Nat.le_of_ble_eq_true h64) hb hz, hzero]
  exact writeBits_of_allZero st o b 0 (Nat.le_of_ble_eq_true h0) (Nat.le_of_ble_eq_true h64) hb
    (by simp) hz

/-! ## Unions

A union's members all start at bit 0, so they overlap and need not all be canonical at once. Its
invariant is only its capacity and that the bits past its largest member are zero, and converting
raw storage copies the bytes up to there. -/

/-- Copying the first `n` bytes of storage onto storage that is zero outside the bits `P` covers
keeps it so, when those bytes lie within `P`. -/
theorem bytes_copy_wf {σ : Type} [CStorage σ] [LawfulCStorage σ] (n : Nat) (hn : Nat.ble 1 n = true)
    {P : Nat → Prop} {cap : Nat} (z x : σ) (hz : capacity z = cap)
    (hb : Nat.ble (0 + n * 8) cap = true) (hP : ∀ j, 0 ≤ j → j < 0 + n * 8 → P j)
    (hzpad : ∀ j, j < cap → ¬ P j → CStorage.readBits z j 1 = 0) :
    capacity ((arrayValue (inferInstance : CValue UInt8) n).write z 0
        ((arrayValue (inferInstance : CValue UInt8) n).read x 0)) = cap ∧
      ∀ j, j < cap → ¬ P j → CStorage.readBits ((arrayValue (inferInstance : CValue UInt8) n).write
        z 0 ((arrayValue (inferInstance : CValue UInt8) n).read x 0)) j 1 = 0 :=
  have hc := arrayValue_framed (inferInstance : CValue UInt8) FramedCValue.framed n
    (Nat.le_of_ble_eq_true hn)
  ⟨by rw [hc.capacity_write, hz], pad_write hc hz rfl hb hP hzpad _⟩

/-- Copying the first `n` bytes of storage onto zero storage gives it back, when both are zero
outside the bits `P` covers and `P` lies within those bytes. -/
theorem bytes_copy_self {σ : Type} [CStorage σ] [LawfulCStorage σ] (n : Nat) (hn : Nat.ble 1 n = true)
    {P : Nat → Prop} {cap : Nat} (z x : σ) (hz : capacity z = cap) (hx : capacity x = cap)
    (hb : Nat.ble (n * 8) cap = true) (hP : ∀ j, P j → j < n * 8)
    (hzpad : ∀ j, j < cap → ¬ P j → CStorage.readBits z j 1 = 0)
    (hxpad : ∀ j, j < cap → ¬ P j → CStorage.readBits x j 1 = 0) :
    (arrayValue (inferInstance : CValue UInt8) n).write z 0
      ((arrayValue (inferInstance : CValue UInt8) n).read x 0) = x := by
  have hb := Nat.le_of_ble_eq_true hb
  have hc := arrayValue_framed (inferInstance : CValue UInt8) FramedCValue.framed n
    (Nat.le_of_ble_eq_true hn)
  have hbits : (arrayValue (inferInstance : CValue UInt8) n).bits = n * 8 := rfl
  have hcanon : (arrayValue (inferInstance : CValue UInt8) n).write x 0
      ((arrayValue (inferInstance : CValue UInt8) n).read x 0) = x :=
    array_canon FramedCValue.framed n x 0 (by show 0 + n * 8 ≤ _; omega) fun e he =>
      AlwaysCanonCValue.always x _ (by have := elem_le n 8 e he; show 0 + e * 8 + 8 ≤ _; omega)
  apply LawfulCStorage.ext _ _ (by rw [hc.capacity_write, hz, hx])
  intro j hj
  rw [hc.capacity_write, hz] at hj
  by_cases hin : j < n * 8
  · rw [hc.write_overwrite z x 0 _ j (Nat.zero_le _) (by omega) (by omega) (by omega), hcanon]
  · have hnP : ¬ P j := fun h => hin (hP j h)
    rw [hc.write_frame z 0 _ j 1 (by omega) (by omega) (by decide) (by decide) (by omega),
      hzpad j hj hnP, hxpad j hj hnP]

/-! ## Tagged unions

A tagged union is a union of structs that each start with the tag. Writing one of them puts that
struct's bits in the union's storage, so the union's tag then reads the struct's tag. -/

/-- Storages that agree on each bit of a range, even of different types, read it the same. -/
theorem readBits_congr {σ τ : Type} [CStorage σ] [LawfulCStorage σ] [CStorage τ] [LawfulCStorage τ]
    (X : σ) (Y : τ) (o w : Nat) (hw : w ≤ 64) (hX : o + w ≤ capacity X) (hY : o + w ≤ capacity Y)
    (h : ∀ i, i < w → CStorage.readBits X (o + i) 1 = CStorage.readBits Y (o + i) 1) :
    CStorage.readBits X o w = CStorage.readBits Y o w :=
  readBits_shift X Y o o w hw hX hY h

/-- Writing a struct stored in a word puts its bits in the storage. -/
theorem bit_write_word {σ τ S : Type} [CStorage σ] [LawfulCStorage σ] [CStorage τ] [CBitField τ]
    (B : Nat) (hB : B ≤ 64) (get : S → τ) (dec : UInt64 → S)
    (hread : ∀ (x : τ) (j : Nat), CStorage.readBits x j 1 =
      getBits (CBitField.toBits x) j.toUInt64 (1 : Nat).toUInt64)
    (st : σ) (v : S) (j : Nat) (hj : j < B) (hb : B ≤ capacity st) :
    CStorage.readBits ((bitsValue B (fun s => CBitField.toBits (get s)) dec).write st 0 v) j 1 =
      CStorage.readBits (get v) j 1 := by
  show CStorage.readBits (CStorage.writeBits st 0 B _) j 1 = _
  rw [LawfulCStorage.readBits_writeBits_inner st 0 B _ j 1 (by decide) hB (Nat.zero_le _) (by omega)
    (by omega), hread]
  simp [getBits]

/-- Writing a struct stored in bytes puts its bits in the storage. -/
theorem bit_write_bytes {σ S : Type} [CStorage σ] [LawfulCStorage σ] (n : Nat) (get : S → ByteArray)
    (of : Array UInt8 → S) (st : σ) (v : S) (j : Nat) (hj : j < n * 8) (hb : n * 8 ≤ capacity st) :
    CStorage.readBits ((mapValue (arrayValue (inferInstance : CValue UInt8) n) (fun s => (get s).data)
      of).write st 0 v) j 1 = CStorage.readBits (get v) j 1 := by
  have hk : j / 8 < n := by omega
  show CStorage.readBits ((List.range n).foldl (fun st i => (inferInstance : CValue UInt8).write st
    (0 + i * (inferInstance : CValue UInt8).bits) ((get v).data[i]?.getD default)) st) j 1 = _
  rw [fold_bit_eq FramedCValue.framed 0 n _ st j (j / 8) hk (by show 0 + j / 8 * 8 ≤ j; omega)
    (by show j < 0 + j / 8 * 8 + 8; omega) (by show 0 + n * 8 ≤ _; omega)]
  have hcap := foldl_write_capacity (FramedCValue.framed (α := UInt8)) 0
    (fun i => (get v).data[i]?.getD default) (List.range (j / 8)) st
  show CStorage.readBits (CStorage.writeBits _ (0 + j / 8 * 8) 8 _) j 1 = _
  rw [LawfulCStorage.readBits_writeBits_inner _ _ 8 _ j 1 (by decide) (by decide) (by omega)
    (by omega) (by rw [hcap]; omega)]
  show _ = getByteBits (get v) j 1
  have hmod : j - (0 + j / 8 * 8) = j % 8 := by omega
  rw [hmod, getByteBits]
  simp only [show (1 : Nat) ≠ 0 by decide, dite_false, show min (8 - j % 8) 1 = 1 by omega,
    Nat.sub_self]
  rw [show getByteBits (get v) (j + 1) 0 = 0 by simp [getByteBits]]
  simp only [UInt64.zero_shiftLeft, UInt64.or_zero]
  congr 3
  simp only [byteAt]
  split
  · rename_i h
    have hs : (get v).size = (get v).data.size := rfl
    rw [Array.getElem?_eq_getElem (by omega)]
    rfl
  · rename_i h
    have hs : (get v).size = (get v).data.size := rfl
    rw [Array.getElem?_eq_none (by omega)]
    rfl

/-- After writing a struct stored in a word at bit 0, a scalar at bit 0 reads as it does in the
struct. -/
theorem scalar_read_write_word {σ τ S α : Type} [CStorage σ] [LawfulCStorage σ] [CStorage τ]
    [LawfulCStorage τ] [CBitField τ] [CBitField α] (B tw N cap : Nat) (hB : Nat.ble B 64 = true)
    (htw : Nat.ble tw B = true) (hBN : Nat.ble B N = true) (hBc : Nat.ble B cap = true)
    (get : S → τ) (dec : UInt64 → S)
    (hread : ∀ (x : τ) (j : Nat), CStorage.readBits x j 1 =
      getBits (CBitField.toBits x) j.toUInt64 (1 : Nat).toUInt64)
    (hN : ∀ x : τ, capacity x = N) (st : σ) (hcap : capacity st = cap) (v : S) :
    (scalarValue tw : CValue α).read ((bitsValue B (fun s => CBitField.toBits (get s)) dec).write st 0 v) 0 =
      (scalarValue tw : CValue α).read (get v) 0 := by
  have hB := Nat.le_of_ble_eq_true hB
  have htw := Nat.le_of_ble_eq_true htw
  have hBN := Nat.le_of_ble_eq_true hBN
  have hBc := Nat.le_of_ble_eq_true hBc
  show CBitField.ofBits tw.toUInt64 (CStorage.readBits (CStorage.writeBits st 0 B _) 0 tw) =
    CBitField.ofBits tw.toUInt64 (CStorage.readBits (get v) 0 tw)
  congr 1
  apply readBits_congr _ _ 0 tw (by omega)
    (by rw [LawfulCStorage.capacity_writeBits]; omega) (by rw [hN]; omega)
  intro i hi
  have := bit_write_word B hB get dec hread st v (0 + i) (by omega) (by omega)
  exact this

/-- After writing a struct stored in bytes at bit 0, a scalar at bit 0 reads as it does in the
struct. -/
theorem scalar_read_write_bytes {σ S α : Type} [CStorage σ] [LawfulCStorage σ] [CBitField α]
    (n tw cap : Nat) (hn : Nat.ble 1 n = true) (htw : Nat.ble tw (n * 8) = true)
    (htw64 : Nat.ble tw 64 = true)
    (hb : Nat.ble (n * 8) cap = true) (get : S → ByteArray) (of : Array UInt8 → S)
    (st : σ) (hcap : capacity st = cap) (v : S) (hsize : (get v).size = n) :
    (scalarValue tw : CValue α).read ((mapValue (arrayValue (inferInstance : CValue UInt8) n)
      (fun s => (get s).data) of).write st 0 v) 0 = (scalarValue tw : CValue α).read (get v) 0 := by
  have htw := Nat.le_of_ble_eq_true htw
  have htw64 := Nat.le_of_ble_eq_true htw64
  have hb := Nat.le_of_ble_eq_true hb
  have hc := mapValue_framed _ (arrayValue_framed (inferInstance : CValue UInt8) FramedCValue.framed n
    (Nat.le_of_ble_eq_true hn)) (fun s : S => (get s).data) of
  show CBitField.ofBits tw.toUInt64 (CStorage.readBits ((mapValue (arrayValue (inferInstance : CValue UInt8) n)
      (fun s => (get s).data) of).write st 0 v) 0 tw) =
    CBitField.ofBits tw.toUInt64 (CStorage.readBits (get v) 0 tw)
  congr 1
  apply readBits_congr _ _ 0 tw htw64 (by rw [hc.capacity_write]; omega)
    (by show 0 + tw ≤ 8 * (get v).size; omega)
  intro i hi
  exact bit_write_bytes n get of st v (0 + i) (by omega) (by omega)

/-! ## Structs stored as copied bytes

A struct stored in words is a member of other structs as its `n` bytes: reading copies them out
of its storage and converting copies them into zero storage. -/

/-- `dst` with its `bits` bits from bit `o'` replaced by those of `src` from bit `o`, 64 at a
time; `chunks` bounds the steps. -/
@[inline_if_reduce] def copyBits {σ τ : Type} [CStorage σ] [CStorage τ] (dst : τ) (o' : Nat) (src : σ) (o : Nat)
    (bits : Nat) : (chunks : Nat) → τ
  | 0 => dst
  | c + 1 =>
    if bits = 0 then dst else
    let w := min 64 bits
    copyBits (CStorage.writeBits dst o' w (CStorage.readBits src o w)) (o' + w) src (o + w)
      (bits - w) c

/-! ## Copying bits

A struct stored as raw storage is a member of another struct, or a variant of a union, by copying
its bits: 64 at a time, as C copies a struct's bytes. -/

section CopyBits

variable {σ τ : Type} [CStorage σ] [LawfulCStorage σ] [CStorage τ] [LawfulCStorage τ]

/-- Bit `k` of a field read from storage is that bit read alone. -/
theorem shiftRight_readBits (src : σ) (o w k : Nat) (hk : k < w) (hw : w ≤ 64)
    (hs : o + w ≤ capacity src) :
    (CStorage.readBits src o w >>> k.toUInt64) &&& lowBits (1 : Nat).toUInt64 =
      CStorage.readBits src (o + k) 1 := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [LawfulCStorage.readBits_bit src (o + k) 1 i (by omega) (by omega)]
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_shiftRight]
  rw [getLsbD_lowBits_ofNat 1 i (by omega)]
  have hk' : (k.toUInt64.toBitVec % 64).toNat = k := by
    simp [BitVec.toNat_umod, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]; omega
  rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, hk']
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Nat.add_zero]
    rw [LawfulCStorage.readBits_bit src o w k hw hs]
    simp [hk]
  · simp [show ¬ i < 1 by omega]

omit [LawfulCStorage σ] in
theorem capacity_copyBits (dst : τ) (o' : Nat) (src : σ) (o bits c : Nat) :
    capacity (copyBits dst o' src o bits c) = capacity dst := by
  induction c generalizing dst o' o bits with
  | zero => rfl
  | succ c ih =>
    unfold copyBits
    split
    · rfl
    · rw [ih, LawfulCStorage.capacity_writeBits]

/-- Each bit of a copy: from `src` inside the copied range, from `dst` outside it. -/
theorem copyBits_bit (dst : τ) (o' : Nat) (src : σ) (o bits c j : Nat) (hc : bits ≤ 64 * c)
    (hd : o' + bits ≤ capacity dst) (hs : o + bits ≤ capacity src) (hj : j < capacity dst) :
    CStorage.readBits (copyBits dst o' src o bits c) j 1 =
      if o' ≤ j ∧ j < o' + bits then CStorage.readBits src (o + (j - o')) 1
      else CStorage.readBits dst j 1 := by
  induction c generalizing dst o' o bits with
  | zero =>
    have : bits = 0 := by omega
    subst this; simp only [copyBits]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  | succ c ih =>
    unfold copyBits
    split
    · rename_i h0; subst h0; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · rename_i h0
      have hw0 : 0 < min 64 bits := by omega
      have hw64 : min 64 bits ≤ 64 := by omega
      rw [ih _ _ _ _ (by omega) (by rw [LawfulCStorage.capacity_writeBits]; omega) (by omega)
        (by rw [LawfulCStorage.capacity_writeBits]; exact hj)]
      by_cases hin : o' + min 64 bits ≤ j ∧ j < o' + min 64 bits + (bits - min 64 bits)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hin), ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
        congr 1; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hin)]
        by_cases hlo : o' ≤ j ∧ j < o' + min 64 bits
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hlo.1, by omega⟩)]
          rw [LawfulCStorage.readBits_writeBits_inner dst o' (min 64 bits) _ j 1 (by omega) hw64
            hlo.1 (by omega) (by omega)]
          exact shiftRight_readBits src o (min 64 bits) (j - o') (by omega) hw64 (by omega)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
          exact LawfulCStorage.readBits_writeBits_disjoint dst o' (min 64 bits) _ j 1 hw0
            (by omega) hw64 (by omega) (by omega) (by omega) (by omega)

omit [LawfulCStorage σ] [LawfulCStorage τ] in
/-- A copy reads only the copied bits of its source. -/
theorem copyBits_congr (dst : τ) (o' : Nat) (src src' : σ) (o bits c : Nat)
    (h : ∀ o'' w', o ≤ o'' → o'' + w' ≤ o + bits → 0 < w' → w' ≤ 64 →
      CStorage.readBits src o'' w' = CStorage.readBits src' o'' w') :
    copyBits dst o' src o bits c = copyBits dst o' src' o bits c := by
  induction c generalizing dst o' o bits with
  | zero => rfl
  | succ c ih =>
    unfold copyBits
    split
    · rfl
    · rename_i h0
      dsimp only
      rw [h o (min 64 bits) (Nat.le_refl _) (by omega) (by omega) (by omega)]
      exact ih _ _ _ _ fun o'' w' h1 h2 h3 h4 => h o'' w' (by omega) (by omega) h3 h4

omit [LawfulCStorage σ] [LawfulCStorage τ] in
/-- A copy reads only the copied bits of its source, wherever they lie and whatever holds them. -/
theorem copyBits_shift {ρ : Type} [CStorage ρ] (dst : τ) (d : Nat) (X : σ) (Y : ρ)
    (o o' bits c : Nat)
    (h : ∀ k w', k + w' ≤ bits → 0 < w' → w' ≤ 64 →
      CStorage.readBits X (o + k) w' = CStorage.readBits Y (o' + k) w') :
    copyBits dst d X o bits c = copyBits dst d Y o' bits c := by
  induction c generalizing dst d o o' bits with
  | zero => rfl
  | succ c ih =>
    unfold copyBits
    split
    · rfl
    · rename_i h0
      dsimp only
      have h1 := h 0 (min 64 bits) (by omega) (by omega) (by omega)
      simp only [Nat.add_zero] at h1
      rw [h1]
      exact ih _ _ _ _ _ fun k w' h2 h3 h4 => by
        rw [Nat.add_assoc, Nat.add_assoc]; exact h _ w' (by omega) h3 h4

omit [LawfulCStorage σ] in
/-- Outside the copied range a copy's bits are its destination's, whatever its source. -/
theorem copyBits_bit_outside (dst : τ) (o' : Nat) (src : σ) (o bits c j : Nat)
    (hd : o' + bits ≤ capacity dst) (hj : j < capacity dst) (hout : j < o' ∨ o' + bits ≤ j) :
    CStorage.readBits (copyBits dst o' src o bits c) j 1 = CStorage.readBits dst j 1 := by
  induction c generalizing dst o' o bits with
  | zero => rfl
  | succ c ih =>
    unfold copyBits
    split
    · rfl
    · rename_i h0
      dsimp only
      rw [ih _ _ _ _ (by rw [LawfulCStorage.capacity_writeBits]; omega)
        (by rw [LawfulCStorage.capacity_writeBits]; exact hj) (by omega)]
      exact LawfulCStorage.readBits_writeBits_disjoint dst o' (min 64 bits) _ j 1 (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

omit [LawfulCStorage σ] in
/-- Inside the copied range a copy's bits do not depend on its destination. -/
theorem copyBits_bit_inside (dst dst' : τ) (o' : Nat) (src : σ) (o bits c j : Nat)
    (hc : bits ≤ 64 * c) (hd : o' + bits ≤ capacity dst) (hd' : o' + bits ≤ capacity dst') (hin : o' ≤ j)
    (hj : j < o' + bits) :
    CStorage.readBits (copyBits dst o' src o bits c) j 1 =
      CStorage.readBits (copyBits dst' o' src o bits c) j 1 := by
  induction c generalizing dst dst' o' o bits with
  | zero => omega
  | succ c ih =>
    unfold copyBits
    split
    · omega
    · rename_i h0
      dsimp only
      by_cases hlo : j < o' + min 64 bits
      · rw [copyBits_bit_outside _ _ _ _ _ _ _ (by rw [LawfulCStorage.capacity_writeBits]; omega)
          (by rw [LawfulCStorage.capacity_writeBits]; omega) (by omega),
          copyBits_bit_outside _ _ _ _ _ _ _ (by rw [LawfulCStorage.capacity_writeBits]; omega)
          (by rw [LawfulCStorage.capacity_writeBits]; omega) (by omega),
          LawfulCStorage.readBits_writeBits_inner dst o' (min 64 bits) _ j 1 (by omega) (by omega)
            hin (by omega) (by omega),
          LawfulCStorage.readBits_writeBits_inner dst' o' (min 64 bits) _ j 1 (by omega) (by omega)
            hin (by omega) (by omega)]
      · exact ih _ _ _ _ _ (by omega) (by rw [LawfulCStorage.capacity_writeBits]; omega)
          (by rw [LawfulCStorage.capacity_writeBits]; omega) (by omega) (by omega)

end CopyBits

section Copied

variable {S σ : Type} [CStorage σ] [LawfulCStorage σ]

/-- How a struct stored in `σ` is a member: its `n` bytes, copied 64 bits at a time, in as many
steps as it has words (which the compiler unrolls for a literal `n`). -/
@[reducible, inline] def copiedValue (n : Nat) (get : S → σ) (mk : σ → S) (z : σ) : CValue S :=
  { bits := n * 8,
    read := fun st o => mk (copyBits z 0 st o (n * 8) ((n + 7) / 8)),
    write := fun st o s => copyBits st o (get s) 0 (n * 8) ((n + 7) / 8) }

omit [LawfulCStorage σ] in
theorem copied_framed (n : Nat) (hn : Nat.ble 1 n = true) (get : S → σ) (mk : σ → S) (z : σ) :
    (copiedValue n get mk z).Framed where
  bits_pos := by have := Nat.le_of_ble_eq_true hn; show 0 < n * 8; omega
  read_congr st st' o h := congrArg mk (copyBits_congr z 0 st st' o (n * 8) ((n + 7) / 8) h)
  read_shift X Y o o' hX hY h := by
    change o + n * 8 ≤ _ at hX
    change o' + n * 8 ≤ _ at hY
    change ∀ i, i < n * 8 → _ at h
    exact congrArg mk (copyBits_shift z 0 X Y o o' (n * 8) ((n + 7) / 8) fun k w' h1 _ h3 =>
      readBits_shift X Y (o + k) (o' + k) w' h3 (by omega) (by omega) fun i hi => by
        rw [Nat.add_assoc, Nat.add_assoc]; exact h _ (by omega))
  write_frame st o v o' w' hb hb' hw0 hw64 hdisj := by
    change o + n * 8 ≤ capacity st at hb
    change o' + w' ≤ o ∨ o + n * 8 ≤ o' at hdisj
    show CStorage.readBits (copyBits st o (get v) 0 (n * 8) ((n + 7) / 8)) o' w' = _
    apply readBits_congr _ _ o' w' hw64 (by rw [capacity_copyBits]; exact hb') hb'
    intro i hi
    exact copyBits_bit_outside st o (get v) 0 (n * 8) ((n + 7) / 8) (o' + i) hb (by omega) (by omega)
  capacity_write st o v := capacity_copyBits st o (get v) 0 (n * 8) ((n + 7) / 8)
  write_overwrite st st' o v j hlo hhi hb hb' :=
    copyBits_bit_inside st st' o (get v) 0 (n * 8) ((n + 7) / 8) j (by omega) hb hb' hlo hhi

/-- Copying a struct's bytes out and back gives it back, when its storage is zero past them. -/
theorem copied_roundTrip (n : Nat) (_hn : Nat.ble 1 n = true) (get : S → σ) (mk : σ → S) (z : σ)
    {cap : Nat} {P : Nat → Prop} (hz : capacity z = cap) (hb : Nat.ble (n * 8) cap = true)
    (hP : ∀ j, P j → j < n * 8)
    (hzpad : ∀ j, j < cap → ¬ P j → CStorage.readBits z j 1 = 0)
    (hcap : ∀ s, capacity (get s) = cap)
    (hpad : ∀ s, ∀ j, j < cap → ¬ P j → CStorage.readBits (get s) j 1 = 0)
    (hmk : ∀ s, mk (get s) = s) : (copiedValue n get mk z).RoundTrip := by
  intro τ _ _ st o v hst
  have hb' := Nat.le_of_ble_eq_true hb
  change o + n * 8 ≤ capacity st at hst
  show mk (copyBits z 0 (copyBits st o (get v) 0 (n * 8) ((n + 7) / 8)) o (n * 8) ((n + 7) / 8)) = v
  have hc : n * 8 ≤ 64 * ((n + 7) / 8) := by omega
  suffices h : copyBits z 0 (copyBits st o (get v) 0 (n * 8) ((n + 7) / 8)) o (n * 8) ((n + 7) / 8) = get v by
    rw [h]; exact hmk v
  apply LawfulCStorage.ext _ _ (by rw [capacity_copyBits, hz, hcap])
  intro j hj
  rw [capacity_copyBits, hz] at hj
  rw [copyBits_bit z 0 _ o (n * 8) ((n + 7) / 8) j hc (by omega) (by rw [capacity_copyBits]; omega) (by omega)]
  by_cases hin : 0 ≤ j ∧ j < 0 + n * 8
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hin), copyBits_bit st o (get v) 0 (n * 8) ((n + 7) / 8) (o + (j - 0)) hc hst (by rw [hcap]; omega)
      (by omega), ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
    congr 1; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hin)]
    have hnP : ¬ P j := fun h => hin ⟨Nat.zero_le _, by have := hP j h; omega⟩
    rw [hzpad j hj hnP, hpad v j hj hnP]

/-- Copying zero bytes into zero storage leaves it zero. -/
theorem copy_zero (n : Nat) (_hn : Nat.ble 1 n = true) (z : σ) (hb : n * 8 ≤ capacity z)
    (hz : AllZero z 0 (n * 8)) :
    (arrayValue (inferInstance : CValue UInt8) n).write z 0 (zeroBytes n).data = z := by
  rw [← bytes_read_zero z 0 n (by omega) hz]
  exact array_canon FramedCValue.framed n z 0 (by show 0 + n * 8 ≤ _; omega) fun e he =>
    AlwaysCanonCValue.always z _ (by have := elem_le n 8 e he; show 0 + e * 8 + 8 ≤ _; omega)

theorem copied_zeroCanon (n : Nat) (_hn : Nat.ble 1 n = true) (get : S → σ) (mk : σ → S) (z : σ)
    (hb : Nat.ble (n * 8) (capacity z) = true) (hz : AllZero z 0 (n * 8)) (hmk : get (mk z) = z) :
    (copiedValue n get mk z).ZeroCanon := by
  intro τ _ _ st o hst hzero
  have hb := Nat.le_of_ble_eq_true hb
  change o + n * 8 ≤ capacity st at hst
  change AllZero st o (n * 8) at hzero
  have hc : n * 8 ≤ 64 * ((n + 7) / 8) := by omega
  show copyBits st o (get (mk (copyBits z 0 st o (n * 8) ((n + 7) / 8)))) 0 (n * 8) ((n + 7) / 8) = st
  have hread : copyBits z 0 st o (n * 8) ((n + 7) / 8) = z := by
    apply LawfulCStorage.ext _ _ (capacity_copyBits ..)
    intro j hj
    rw [capacity_copyBits] at hj
    rw [copyBits_bit z 0 st o (n * 8) ((n + 7) / 8) j hc (by omega) hst hj]
    by_cases hin : 0 ≤ j ∧ j < 0 + n * 8
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hin), hzero (o + (j - 0)) (by omega) (by omega), hz j (by omega) (by omega)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hin)]
  rw [hread, hmk]
  apply LawfulCStorage.ext _ _ (capacity_copyBits ..)
  intro j hj
  rw [capacity_copyBits] at hj
  rw [copyBits_bit st o z 0 (n * 8) ((n + 7) / 8) j hc hst (by omega) hj]
  by_cases hin : o ≤ j ∧ j < o + n * 8
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hin), hz (0 + (j - o)) (by omega) (by omega), hzero j hin.1 hin.2]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hin)]

/-- A bit of bytes written into storage is that bit of the byte written. -/
theorem bit_write_array {σ : Type} [CStorage σ] [LawfulCStorage σ] (n : Nat) (xs : Array UInt8)
    (st : σ) (j : Nat) (hj : j < n * 8) (hb : n * 8 ≤ capacity st) :
    CStorage.readBits ((arrayValue (inferInstance : CValue UInt8) n).write st 0 xs) j 1 =
      (CBitField.toBits (xs[j / 8]?.getD default) >>> (j % 8).toUInt64) &&& lowBits (1 : Nat).toUInt64 := by
  have hk : j / 8 < n := by omega
  show CStorage.readBits ((List.range n).foldl (fun st i => (inferInstance : CValue UInt8).write st
    (0 + i * (inferInstance : CValue UInt8).bits) (xs[i]?.getD default)) st) j 1 = _
  rw [fold_bit_eq FramedCValue.framed 0 n _ st j (j / 8) hk (by show 0 + j / 8 * 8 ≤ j; omega)
    (by show j < 0 + j / 8 * 8 + 8; omega) (by show 0 + n * 8 ≤ _; omega)]
  have hcap := foldl_write_capacity (FramedCValue.framed (α := UInt8)) 0
    (fun i => xs[i]?.getD default) (List.range (j / 8)) st
  show CStorage.readBits (CStorage.writeBits _ (0 + j / 8 * 8) 8 _) j 1 = _
  rw [LawfulCStorage.readBits_writeBits_inner _ _ 8 _ j 1 (by decide) (by decide) (by omega)
    (by omega) (by rw [hcap]; omega)]
  rw [show j - (0 + j / 8 * 8) = j % 8 by omega]

/-- After writing a struct stored as copied bytes at bit 0, a scalar at bit 0 reads as it does
in the struct. -/
theorem scalar_read_write_copied {τ α : Type} [CStorage τ] [LawfulCStorage τ] [CBitField α]
    (n tw cap : Nat) (hn : Nat.ble 1 n = true) (htw : Nat.ble tw (n * 8) = true)
    (htw64 : Nat.ble tw 64 = true) (hb : Nat.ble (n * 8) cap = true) (get : S → τ)
    (mk : τ → S) (z : τ) (st : σ) (hcap : capacity st = cap) (v : S)
    (hv : Nat.ble (n * 8) (capacity (get v)) = true) :
    (scalarValue tw : CValue α).read ((copiedValue n get mk z).write st 0 v) 0 =
      (scalarValue tw : CValue α).read (get v) 0 := by
  have htw := Nat.le_of_ble_eq_true htw
  have htw64 := Nat.le_of_ble_eq_true htw64
  have hb := Nat.le_of_ble_eq_true hb
  have hv := Nat.le_of_ble_eq_true hv
  have hn := Nat.le_of_ble_eq_true hn
  show CBitField.ofBits tw.toUInt64 (CStorage.readBits (copyBits st 0 (get v) 0 (n * 8) ((n + 7) / 8)) 0 tw) =
    CBitField.ofBits tw.toUInt64 (CStorage.readBits (get v) 0 tw)
  congr 1
  apply readBits_congr _ _ 0 tw htw64 (by rw [capacity_copyBits]; omega) (by omega)
  intro i hi
  rw [copyBits_bit st 0 (get v) 0 (n * 8) ((n + 7) / 8) (0 + i) (by omega) (by omega) (by omega) (by omega),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
  congr 1; omega

end Copied

/-! ## Typed structs

A struct of whole, aligned members is a Lean structure of them. As a member of other structs it is
the bytes of its raw form (`copiedValue`): its members written in turn into zero words. The lemmas
below are what the proofs generated for each such struct apply once per member, with every bound a
`Nat.ble` of literals. -/

section Typed

variable {σ : Type} [CStorage σ] [LawfulCStorage σ]

/-- A member reads what was last written to it. -/
theorem read_write_self [c : CValue α] [LawfulCValue α] (st : σ) (o : Nat) (v : α)
    (h : Nat.ble (o + c.bits) (capacity st) = true) : c.read (c.write st o v) o = v :=
  LawfulCValue.roundTrip (α := α) st o v (Nat.le_of_ble_eq_true h)

/-- A member is unchanged by a write past its end. -/
theorem read_write_after [c : CValue α] [FramedCValue α] [d : CValue β] [FramedCValue β]
    (st : σ) (o o' : Nat) (v : α) (hd : Nat.ble (o' + d.bits) o = true)
    (h : Nat.ble (o + c.bits) (capacity st) = true) (h' : Nat.ble (o' + d.bits) (capacity st) = true) :
    d.read (c.write st o v) o' = d.read st o' :=
  read_write_disjoint FramedCValue.framed FramedCValue.framed st o o' v
    (Or.inr (Nat.le_of_ble_eq_true hd)) (Nat.le_of_ble_eq_true h) (Nat.le_of_ble_eq_true h')

/-- A bit outside a member is unchanged by writing the member. -/
theorem readBit_write_outside [c : CValue α] [FramedCValue α] (st : σ) (o : Nat) (v : α) (j : Nat)
    (hb : Nat.ble (o + c.bits) (capacity st) = true) (hj : j < capacity st)
    (hout : ¬ (o ≤ j ∧ j < o + c.bits)) :
    CStorage.readBits (c.write st o v) j 1 = CStorage.readBits st j 1 :=
  have := Nat.le_of_ble_eq_true hb
  (FramedCValue.framed (α := α)).write_frame st o v j 1 this (by omega) (by decide) (by decide)
    (by omega)

/-- Writing what a member of zero storage reads leaves the storage zero. -/
theorem write_zero_canon [c : CValue α] [FaithfulCValue α] {st z : σ} (h : st = z) (o : Nat)
    (hb : Nat.ble (o + c.bits) (capacity z) = true) (hz : AllZero z o c.bits) :
    c.write st o (c.read z o) = z := by
  subst h; exact FaithfulCValue.zeroCanon (α := α) st o (Nat.le_of_ble_eq_true hb) hz

end Typed

/-! ## Members of nested structs

C reads a member of a struct that is itself a member, `s.a.b` or `s.xs[i].b`, straight from the
outer struct's storage, at the sum of the offsets. Lean reads it from the inner struct, whose
conversion copies the inner struct's bits into its own raw form first. These lemmas say the two
reads agree, for each way the raw form can be made: a word, copied words, bytes, and the bytes a
union copies once more. -/

section Nested

variable {ρ σ : Type} [CStorage ρ] [LawfulCStorage ρ] [CStorage σ] [LawfulCStorage σ]

/-- A member reads the same from a copy of a struct's bits as from where the struct lies. -/
theorem read_of_bits {c : CValue α} (hc : c.Framed) (R : ρ) (st : σ) (o m W : Nat)
    (hm : m + c.bits ≤ W) (hR : W ≤ capacity R) (hst : o + W ≤ capacity st)
    (h : ∀ j, j < W → CStorage.readBits R j 1 = CStorage.readBits st (o + j) 1) :
    c.read R m = c.read st (o + m) :=
  hc.read_shift R st m (o + m) (by omega) (by omega) fun i hi => by
    rw [Nat.add_assoc]; exact h _ (by omega)

/-- One-bit reads are equal when their bit is. -/
theorem readBit_eq {X : ρ} {Y : σ} {a b : Nat} (hX : a + 1 ≤ capacity X) (hY : b + 1 ≤ capacity Y)
    (h : (CStorage.readBits X a 1).toBitVec.getLsbD 0 = (CStorage.readBits Y b 1).toBitVec.getLsbD 0) :
    CStorage.readBits X a 1 = CStorage.readBits Y b 1 := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [LawfulCStorage.readBits_bit X a 1 i (by decide) hX,
    LawfulCStorage.readBits_bit Y b 1 i (by decide) hY]
  by_cases hi0 : i = 0
  · subst hi0; simpa using h
  · simp [show ¬ i < 1 by omega]

theorem readBit_ofBits_UInt8 (x : UInt64) (j : Nat) (hj : j < 8) :
    (CStorage.readBits (CBitField.ofBits 64 x : UInt8) j 1).toBitVec.getLsbD 0 =
      x.toBitVec.getLsbD j := by
  show (getBits (x.toUInt8).toUInt64 j.toUInt64 (1 : Nat).toUInt64).toBitVec.getLsbD 0 = _
  rw [getBits_one _ j (by omega)]
  simp only [UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, hj,
    show j < 64 by omega, decide_true, Bool.true_and]
theorem readBit_ofBits_UInt16 (x : UInt64) (j : Nat) (hj : j < 16) :
    (CStorage.readBits (CBitField.ofBits 64 x : UInt16) j 1).toBitVec.getLsbD 0 =
      x.toBitVec.getLsbD j := by
  show (getBits (x.toUInt16).toUInt64 j.toUInt64 (1 : Nat).toUInt64).toBitVec.getLsbD 0 = _
  rw [getBits_one _ j (by omega)]
  simp only [UInt16.toBitVec_toUInt64, UInt64.toBitVec_toUInt16, BitVec.getLsbD_setWidth, hj,
    show j < 64 by omega, decide_true, Bool.true_and]
theorem readBit_ofBits_UInt32 (x : UInt64) (j : Nat) (hj : j < 32) :
    (CStorage.readBits (CBitField.ofBits 64 x : UInt32) j 1).toBitVec.getLsbD 0 =
      x.toBitVec.getLsbD j := by
  show (getBits (x.toUInt32).toUInt64 j.toUInt64 (1 : Nat).toUInt64).toBitVec.getLsbD 0 = _
  rw [getBits_one _ j (by omega)]
  simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth, hj,
    show j < 64 by omega, decide_true, Bool.true_and]
theorem readBit_ofBits_UInt64 (x : UInt64) (j : Nat) (hj : j < 64) :
    (CStorage.readBits (CBitField.ofBits 64 x : UInt64) j 1).toBitVec.getLsbD 0 =
      x.toBitVec.getLsbD j := by
  show (getBits x j.toUInt64 (1 : Nat).toUInt64).toBitVec.getLsbD 0 = _
  rw [getBits_one _ j hj]

/-- A member of a struct stored in a word `τ`, `B` bits of it, read from the struct's bits in
other storage. `hτ` is `readBit_ofBits_UInt8`..`64`, for a word of `Bτ` bits. -/
theorem read_of_word {τ : Type} [CStorage τ] [LawfulCStorage τ] [CBitField τ] {c : CValue α}
    (hc : c.Framed) (B : Nat) (hB : Nat.ble B 64 = true) {Bτ : Nat}
    (hτ : ∀ (x : UInt64) j, j < Bτ →
      (CStorage.readBits (CBitField.ofBits 64 x : τ) j 1).toBitVec.getLsbD 0 = x.toBitVec.getLsbD j)
    (hBτ : Nat.ble B Bτ = true)
    (hcap : ∀ x : τ, Nat.ble B (capacity x) = true) (st : σ) (o m : Nat)
    (hm : Nat.ble (m + c.bits) B = true) (hst : o + B ≤ capacity st) :
    c.read (CBitField.ofBits 64 (CStorage.readBits st o B) : τ) m = c.read st (o + m) := by
  have hB := Nat.le_of_ble_eq_true hB
  have hR := Nat.le_of_ble_eq_true (hcap (CBitField.ofBits 64 (CStorage.readBits st o B)))
  apply read_of_bits hc _ st o m B (Nat.le_of_ble_eq_true hm) hR hst
  intro j hj
  apply readBit_eq (by omega) (by omega)
  rw [hτ _ j (by have := Nat.le_of_ble_eq_true hBτ; omega), LawfulCStorage.readBits_bit st o B j hB hst]
  simp [hj]

/-- A member of a struct stored in words (or the raw form of a typed struct) of `n` bytes, read
from the struct's bits in other storage. -/
theorem read_of_copied {c : CValue α} (hc : c.Framed) (n : Nat) (z : ρ)
    (hz : Nat.ble (n * 8) (capacity z) = true) (st : σ) (o m : Nat)
    (hm : Nat.ble (m + c.bits) (n * 8) = true) (hst : o + n * 8 ≤ capacity st) :
    c.read (copyBits z 0 st o (n * 8) ((n + 7) / 8)) m = c.read st (o + m) := by
  have hz := Nat.le_of_ble_eq_true hz
  apply read_of_bits hc _ st o m (n * 8) (Nat.le_of_ble_eq_true hm)
    (by rw [capacity_copyBits]; exact hz) hst
  intro j hj
  rw [copyBits_bit z 0 st o (n * 8) ((n + 7) / 8) j (by omega) (by omega) hst (by omega),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨Nat.zero_le _, by omega⟩), Nat.sub_zero]

omit [LawfulCStorage σ] in
theorem capacity_bytes_read (n : Nat) (st : σ) (o : Nat) :
    capacity (ByteArray.mk ((arrayValue (inferInstance : CValue UInt8) n).read st o)) = 8 * n := by
  show 8 * ByteArray.size _ = _
  rw [show ByteArray.size _ = n from arrayValue_size _ n st o]

/-- A member of a struct stored in `n` bytes, read from the struct's bits in other storage. -/
theorem read_of_bytes {c : CValue α} (hc : c.Framed) (n : Nat) (st : σ) (o m : Nat)
    (hm : Nat.ble (m + c.bits) (n * 8) = true) (hst : o + n * 8 ≤ capacity st) :
    c.read (ByteArray.mk ((arrayValue (inferInstance : CValue UInt8) n).read st o)) m =
      c.read st (o + m) := by
  have hsize : (ByteArray.mk ((arrayValue (inferInstance : CValue UInt8) n).read st o)).size = n :=
    arrayValue_size _ n st o
  have hcap : capacity (ByteArray.mk ((arrayValue (inferInstance : CValue UInt8) n).read st o)) =
      8 * n := by show 8 * ByteArray.size _ = _; rw [hsize]
  apply read_of_bits hc _ st o m (n * 8) (Nat.le_of_ble_eq_true hm) (by omega) hst
  intro j hj
  apply readBit_eq (by omega) (by omega)
  show (getByteBits _ j 1).toBitVec.getLsbD 0 = _
  rw [getLsbD_getByteBits _ 1 j 0 (by decide)]
  have hk : j / 8 < n := by omega
  have h8 := LawfulCStorage.readBits_bit st (o + j / 8 * 8) 8 (j % 8) (by decide)
    (by have := elem_le n 8 (j / 8) hk; omega)
  rw [show o + j / 8 * 8 + j % 8 = o + j by omega] at h8
  simp only [bitAt, byteAt, hsize, hk, dite_true, Nat.add_zero]
  have e : (ByteArray.mk ((arrayValue (inferInstance : CValue UInt8) n).read st o))[j / 8]'(by
      rw [hsize]; exact hk) =
      (CBitField.ofBits (8 : Nat).toUInt64 (CStorage.readBits st (o + j / 8 * 8) 8) : UInt8) := by
    show (Array.ofFn (n := n) fun i => (inferInstance : CValue UInt8).read st (o + i.val * 8))[j / 8]'(by
      simpa using hk) = _
    rw [Array.getElem_ofFn]; rfl
  rw [e]
  simp only [CBitField.ofBits, UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, h8,
    show j % 8 < 8 by omega, show 0 < 1 by decide, decide_true, Bool.true_and]

/-- A member of a union reads the same from the bytes the union's conversion copies as from the
storage they were copied from. -/
theorem read_of_unionCopy {c : CValue α} (hc : c.Framed) (k : Nat) (hk : Nat.ble 1 k = true)
    (z R : ρ) (hz : Nat.ble (k * 8) (capacity z) = true) (hR : k * 8 ≤ capacity R) (m : Nat)
    (hm : Nat.ble (m + c.bits) (k * 8) = true) :
    c.read ((arrayValue (inferInstance : CValue UInt8) k).write z 0
      ((arrayValue (inferInstance : CValue UInt8) k).read R 0)) m = c.read R m := by
  have hz := Nat.le_of_ble_eq_true hz
  have ha := arrayValue_framed (inferInstance : CValue UInt8) FramedCValue.framed k
    (Nat.le_of_ble_eq_true hk)
  have hcanon : (arrayValue (inferInstance : CValue UInt8) k).write R 0
      ((arrayValue (inferInstance : CValue UInt8) k).read R 0) = R :=
    array_canon FramedCValue.framed k R 0 (by show 0 + k * 8 ≤ _; omega) fun e he =>
      AlwaysCanonCValue.always R _ (by have := elem_le k 8 e he; show 0 + e * 8 + 8 ≤ _; omega)
  have := read_of_bits hc ((arrayValue (inferInstance : CValue UInt8) k).write z 0
      ((arrayValue (inferInstance : CValue UInt8) k).read R 0)) R 0 m (k * 8)
    (Nat.le_of_ble_eq_true hm) (by rw [ha.capacity_write]; exact hz) (by omega) fun j hj => by
      rw [ha.write_overwrite z R 0 _ j (Nat.zero_le _) (by show j < 0 + k * 8; omega)
        (by show 0 + k * 8 ≤ _; omega) (by show 0 + k * 8 ≤ _; omega), hcanon, Nat.zero_add]
  rwa [Nat.zero_add] at this

/-- Element `i` of an array, as read, with the element's width as a literal. -/
theorem arrayValue_getElem_bits [Inhabited α] (c : CValue α) (n : Nat) {σ : Type} [CStorage σ]
    (st : σ) (o i : Nat) (hi : i < n) (b : Nat) (hb : c.bits = b) :
    ((arrayValue c n).read st o)[i]! = c.read st (o + i * b) := by
  rw [arrayValue_getElem! c n st o i hi, hb]

end Nested

namespace FloatEq

/-- Floats are equal when their bits are, `NaN`s included: Lean has one `NaN`. Scoped, since Lean
leaves `Float` without `DecidableEq` (`==` is IEEE 754 equality); typed structs compare by it. -/
scoped instance : DecidableEq Float := fun a b =>
  decidable_of_iff (a.toBits = b.toBits)
    ⟨fun h => by rw [← Float.ofBits_toBits a, h, Float.ofBits_toBits], fun h => h ▸ rfl⟩

scoped instance : DecidableEq Float32 := fun a b =>
  decidable_of_iff (a.toBits = b.toBits)
    ⟨fun h => by rw [← Float32.ofBits_toBits a, h, Float32.ofBits_toBits], fun h => h ▸ rfl⟩

end FloatEq

end CStyle

end
