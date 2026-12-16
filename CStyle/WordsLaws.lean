module

public import CStyle.Laws
public import CStyle.Words

/-!
The storage laws of `CStyle.Words`: setting a word changes only that word (`LawfulWords`, checked
for each of `Words2` to `Words32`), from which reading and writing bit fields that span words
behave as `LawfulCStorage` requires.
-/

@[expose] public section

namespace CStyle

/-- `Words` whose `set` changes only the word it sets and whose words determine them. -/
class LawfulWords (σ : Type) [Words σ] : Prop where
  get_set : ∀ (st : σ) i v j, j < Words.size σ →
    Words.get (Words.set st i v) j = if i = j then v else Words.get st j
  get_zero : ∀ j, Words.get (Words.zero : σ) j = 0
  ext : ∀ a b : σ, (∀ j, j < Words.size σ → Words.get a j = Words.get b j) → a = b

/-! `lawful_words` proves each law by walking the chain of `if j = m` that `Words.get` unfolds to,
one step lemma per test, rather than by cases on `j`: there every case reduces the whole chain
again, which grows with the cube of the number of words. -/

private theorem get_set_step {i j m : Nat} {v a L R : UInt64}
    (ih : m + 1 ≤ j → L = if i = j then v else R) (h : m ≤ j) :
    (if j = m then (if i = m then v else a) else L) = if i = j then v else (if j = m then a else R) := by
  by_cases hm : j = m
  · subst hm; simp
  · rw [ite_eq_right hm, ite_eq_right hm]; exact ih (by omega)

private theorem get_ge_step {j m n : Nat} {a L : UInt64} (hm : m < n) (hj : n ≤ j) (ih : L = 0) :
    (if j = m then a else L) = 0 := by
  rw [ite_eq_right (by omega)]; exact ih

private theorem get_zero_step {j m : Nat} {L : UInt64} (ih : L = 0) :
    (if j = m then (0 : UInt64) else L) = 0 := by
  rw [ih]; exact ite_self 0

/-- `lawful_words n`: `LawfulWords` for `Words<n>`. -/
macro "lawful_words" n:num : command => do
  let k := n.getNat
  let name := Lean.mkIdent (.mkSimple s!"Words{k}")
  let getGe := Lean.mkIdent (.str (.mkSimple s!"Words{k}") "get_ge")
  let j := Lean.mkIdent `j
  -- Hygienic, as `st` and `hj` were when written in the quotation: they name `get_ge`'s binders.
  let st := Lean.mkIdent (← Lean.MonadQuotation.addMacroScope `st)
  let hj := Lean.mkIdent (← Lean.MonadQuotation.addMacroScope `hj)
  let i := Lean.mkIdent `i
  let v := Lean.mkIdent `v
  let injEq := Lean.mkIdent (.str (.str (.mkSimple s!"Words{k}") "mk") "injEq")
  let ms := (List.range k).toArray.map fun m => Lean.Syntax.mkNumLit (toString m)
  let ws := (List.range k).toArray.map fun m => Lean.mkIdent (.mkSimple s!"w{m}")
  -- `Words.get` of `st`, of `Words.set st i v` and of `Words.zero`, unfolded.
  let get ← (ms.zip ws).foldrM (fun (m, w) acc => `(ite ($j = $m) $st.$w:ident $acc)) (← `(0))
  let getSet ← (ms.zip ws).foldrM (fun (m, w) acc =>
    `(ite ($j = $m) (ite ($i = $m) $v $st.$w:ident) $acc)) (← `(0))
  let getZero ← ms.foldrM (fun m acc => `(ite ($j = $m) (0 : UInt64) $acc)) (← `(0))
  let setPf ← ms.foldrM (fun m acc => `(fun h => get_set_step (m := $m) $acc h))
    (← `(fun h => absurd h (Nat.not_le_of_lt $hj)))
  let gePf ← ms.foldrM (fun m acc => `(get_ge_step (m := $m) (Nat.le_of_ble_eq_true rfl) $hj $acc))
    (← `(rfl))
  let zeroPf ← ms.foldrM (fun _ acc => `(get_zero_step $acc)) (← `(rfl))
  let parts ← ms.mapM fun m => `(h $m (by decide))
  `(theorem $getGe ($st : $name) ($j : Nat) ($hj : $n ≤ $j) : Words.get $st $j = 0 :=
      show $get = 0 from $gePf
    instance : LawfulWords $name where
      get_set := fun $st $i $v $j $hj =>
        show $getSet = if $i = $j then $v else $get from $setPf (Nat.zero_le _)
      get_zero := fun $j => show $getZero = 0 from $zeroPf
      ext := fun a b h => by
        cases a; cases b
        simp only [$injEq:ident]
        exact ⟨$parts,*⟩)

lawful_words 2
lawful_words 3
lawful_words 4
lawful_words 5
lawful_words 6
lawful_words 7
lawful_words 8
lawful_words 9
lawful_words 10
lawful_words 11
lawful_words 12
lawful_words 13
lawful_words 14
lawful_words 15
lawful_words 16
lawful_words 17
lawful_words 18
lawful_words 19
lawful_words 20
lawful_words 21
lawful_words 22
lawful_words 23
lawful_words 24
lawful_words 25
lawful_words 26
lawful_words 27
lawful_words 28
lawful_words 29
lawful_words 30
lawful_words 31
lawful_words 32

section
variable {σ : Type} [Words σ] [LawfulWords σ]

/-- Bit `j` of the words. -/
def bitW (st : σ) (j : Nat) : Bool := (Words.get st (j / 64)).toBitVec.getLsbD (j % 64)

omit [Words σ] [LawfulWords σ] in
/-- A shift by `n < 64` as `UInt64` shifts by `n`. -/
theorem shiftAmount (n : Nat) (h : n < 64) : (n.toUInt64.toBitVec % 64).toNat = n := by
  rw [BitVec.toNat_umod]
  have : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))
  simp [this, Nat.mod_eq_of_lt h]

omit [LawfulWords σ] in
theorem getLsbD_getWordBits (st : σ) (w : Nat) :
    ∀ o i, w ≤ 64 → (getWordBits st o w).toBitVec.getLsbD i = (decide (i < w) && bitW st (o + i)) := by
  intro o i hw
  have hk : o % 64 < 64 := Nat.mod_lt _ (by decide)
  simp only [getWordBits, UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and,
    BitVec.getLsbD_or, getLsbD_lowBits_ofNat w _ hw, UInt64.toBitVec_shiftRight,
    BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, shiftAmount _ hk]
  unfold bitW
  by_cases hiw : i < w
  · simp only [hiw, decide_true, Bool.and_true, Bool.true_and]
    by_cases hin : o % 64 + i < 64
    · have e1 : (o + i) / 64 = o / 64 := by omega
      have e2 : (o + i) % 64 = o % 64 + i := by omega
      rw [e1, e2]
      split
      · simp
      · simp only [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft,
          shiftAmount (64 - o % 64) (by omega)]
        have : i < 64 - o % 64 := by omega
        simp [this]
    · have e1 : (o + i) / 64 = o / 64 + 1 := by omega
      have e2 : (o + i) % 64 = o % 64 + i - 64 := by omega
      rw [e1, e2, BitVec.getLsbD_of_ge _ _ (by omega), Bool.false_or,
        ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      simp only [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft,
        shiftAmount (64 - o % 64) (by omega)]
      have : ¬ i < 64 - o % 64 := by omega
      have : i < 64 := by omega
      simp [*]
      congr 1; omega
  · simp [hiw]

omit [Words σ] [LawfulWords σ] in
theorem ite_of_pos {c : Prop} [Decidable c] {α : Type} (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

omit [Words σ] [LawfulWords σ] in
theorem ite_of_neg {c : Prop} [Decidable c] {α : Type} (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- Setting word `a` changes the bits of that word only. -/
theorem bitW_set (st : σ) (a : Nat) (x : UInt64) (j : Nat) (hj : j < 64 * Words.size σ) :
    bitW (Words.set st a x) j = if a = j / 64 then x.toBitVec.getLsbD (j % 64) else bitW st j := by
  unfold bitW
  rw [LawfulWords.get_set _ _ _ _ (by omega)]
  split <;> rfl

theorem bitW_setWordBits (st : σ) (w : Nat) :
    ∀ o v j, w ≤ 64 → j < 64 * Words.size σ →
      bitW (setWordBits st o w v) j =
        if o ≤ j ∧ j < o + w then v.toBitVec.getLsbD (j - o) else bitW st j := by
  intro o v j hw hj
  have hk : o % 64 < 64 := Nat.mod_lt _ (by decide)
  simp only [setWordBits]
  generalize hm : min (64 - o % 64) w = m
  split
  · -- The field lies in word `o / 64`.
    rw [bitW_set _ _ _ _ hj, getLsbD_setBits _ _ _ _ _ (by omega)]
    by_cases hs : o / 64 = j / 64
    · simp only [hs, ite_true]
      have : (o % 64 ≤ j % 64 ∧ j % 64 < o % 64 + m) ↔ (o ≤ j ∧ j < o + w) := by omega
      by_cases hin : o ≤ j ∧ j < o + w
      · rw [ite_of_pos (this.mpr hin), ite_of_pos hin]; congr 1; omega
      · rw [ite_of_neg (fun h => hin (this.mp h)), ite_of_neg hin]; simp only [bitW]
    · have : ¬ (o ≤ j ∧ j < o + w) := by omega
      simp [hs, this]
  · -- It continues at the start of word `o / 64 + 1`.
    rename_i hwm
    have hm' : m = 64 - o % 64 := by omega
    rw [bitW_set _ _ _ _ hj, getLsbD_setBits _ _ _ _ _ (by omega)]
    by_cases hs : o / 64 + 1 = j / 64
    · have hget : Words.get (Words.set st (o / 64) (setBits (Words.get st (o / 64))
          (o % 64).toUInt64 m.toUInt64 v)) (o / 64 + 1) = Words.get st (o / 64 + 1) := by
        rw [LawfulWords.get_set _ _ _ _ (by omega), ite_of_neg (by omega)]
      simp only [hs, ite_true]
      by_cases hin : o ≤ j ∧ j < o + w
      · have : 0 ≤ j % 64 ∧ j % 64 < 0 + (w - m) := by omega
        rw [ite_of_pos this, ite_of_pos hin]
        simp only [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
          shiftAmount m (by omega)]
        congr 1; omega
      · have : ¬ (0 ≤ j % 64 ∧ j % 64 < 0 + (w - m)) := by omega
        rw [ite_of_neg this, ite_of_neg hin, ← hs, hget]; simp only [bitW, hs]
    · rw [ite_of_neg hs, bitW_set _ _ _ _ hj, getLsbD_setBits _ _ _ _ _ (by omega)]
      by_cases hs' : o / 64 = j / 64
      · simp only [hs', ite_true]
        have : (o % 64 ≤ j % 64 ∧ j % 64 < o % 64 + m) ↔ (o ≤ j ∧ j < o + w) := by omega
        by_cases hin : o ≤ j ∧ j < o + w
        · rw [ite_of_pos (this.mpr hin), ite_of_pos hin]; congr 1; omega
        · rw [ite_of_neg (fun h => hin (this.mp h)), ite_of_neg hin]; simp only [bitW]
      · have : ¬ (o ≤ j ∧ j < o + w) := by omega
        simp [hs', this]

/-- Words are storage: what is written is read back, and writes leave other bits alone. -/
instance : LawfulCStorage σ where
  capacity _ := 64 * Words.size σ
  capacity_writeBits _ _ _ _ := rfl
  readBits_writeBits_same st o w v hw0 hw h := by
    show getWordBits (setWordBits st o w v) o w = _
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_getWordBits _ _ _ _ hw]
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
    rw [getLsbD_lowBits _ _ (by rw [toNat_toUInt64_of_le w hw]; exact hw),
      toNat_toUInt64_of_le w hw]
    by_cases hiw : i < w
    · have h8 : o + i < 64 * Words.size σ := by change o + w ≤ 64 * Words.size σ at h; omega
      rw [bitW_setWordBits _ _ _ _ _ hw h8]
      have : o ≤ o + i ∧ o + i < o + w := by omega
      simp [hiw, this]
    · simp [hiw]
  readBits_writeBits_disjoint st o w v o' w' hw0 hw0' hw hw' h h' hd := by
    show getWordBits (setWordBits st o w v) o' w' = getWordBits st o' w'
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_getWordBits _ _ _ _ hw', getLsbD_getWordBits _ _ _ _ hw']
    by_cases hiw : i < w'
    · have h8 : o' + i < 64 * Words.size σ := by change o' + w' ≤ 64 * Words.size σ at h'; omega
      rw [bitW_setWordBits _ _ _ _ _ hw h8]
      have : ¬ (o ≤ o' + i ∧ o' + i < o + w) := by omega
      simp [this]
    · simp [hiw]
  readBits_writeBits_inner st o w v o' w' hw' hw h1 h2 h := by
    show getWordBits (setWordBits st o w v) o' w' = _
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_getWordBits _ _ _ _ (by omega)]
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_shiftRight]
    rw [getLsbD_lowBits _ _ (by rw [toNat_toUInt64_of_le w' (by omega)]; omega),
      toNat_toUInt64_of_le w' (by omega)]
    by_cases hiw : i < w'
    · have h8 : o' + i < 64 * Words.size σ := by change o + w ≤ 64 * Words.size σ at h; omega
      rw [bitW_setWordBits _ _ _ _ _ hw h8]
      have : o ≤ o' + i ∧ o' + i < o + w := by omega
      simp only [this, and_self, ite_true, hiw, decide_true, Bool.true_and, Bool.and_true]
      simp [Nat.mod_eq_of_lt (show o' - o < 64 by omega)]
      congr 1; omega
    · simp [hiw]
  readBits_bit st o w i hw h := by
    change (getWordBits st o w).toBitVec.getLsbD i =
      (decide (i < w) && (getWordBits st (o + i) 1).toBitVec.getLsbD 0)
    rw [getLsbD_getWordBits _ _ _ _ hw, getLsbD_getWordBits _ _ _ _ (by omega)]
    simp
  ext st st' _ h := by
    apply LawfulWords.ext
    intro k hk
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun x : UInt64 => x.toBitVec.getLsbD 0)
      (h (64 * k + i) (by change _ < 64 * Words.size σ; omega))
    change (getWordBits st _ 1).toBitVec.getLsbD 0 = (getWordBits st' _ 1).toBitVec.getLsbD 0 at this
    rw [getLsbD_getWordBits _ _ _ _ (by omega), getLsbD_getWordBits _ _ _ _ (by omega)] at this
    simp only [bitW, Nat.add_zero] at this
    rwa [show (64 * k + i) / 64 = k by omega, show (64 * k + i) % 64 = i by omega] at this


theorem allZero_words (o n : Nat) : AllZero (Words.zero : σ) o n := by
  intro j _ _
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  change (getWordBits (Words.zero : σ) j 1).toBitVec.getLsbD i = _
  rw [getLsbD_getWordBits _ _ _ _ (by decide)]
  simp [bitW, LawfulWords.get_zero]

theorem capacity_words : capacity (Words.zero : σ) = 64 * Words.size σ := rfl

end

end CStyle

end
