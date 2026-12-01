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

/-- `lawful_words n`: `LawfulWords` for `Words<n>`, by cases on the word index. -/
macro "lawful_words" n:num : command => do
  let k := n.getNat
  let name := Lean.mkIdent (.mkSimple s!"Words{k}")
  let getGe := Lean.mkIdent (.str (.mkSimple s!"Words{k}") "get_ge")
  let j := Lean.mkIdent `j
  let injEq := Lean.mkIdent (.str (.str (.mkSimple s!"Words{k}") "mk") "injEq")
  let parts ← (List.range k).toArray.mapM fun i =>
    `(h $(Lean.Syntax.mkNumLit (toString i)) (by decide))
  `(theorem $getGe (st : $name) ($j : Nat) (hj : $n ≤ $j) : Words.get st $j = 0 := by
      simp only [Words.get]
      repeat rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    instance : LawfulWords $name where
      get_set := fun st i v $j hj => by
        have hj : $j < $n := hj
        iterate $n (rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | h; case inr => subst h; rfl)
        exact absurd hj (Nat.not_lt_zero _)
      get_zero := fun $j => by
        by_cases hj : $j < $n
        · iterate $n (rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | h; case inr => subst h; rfl)
          exact absurd hj (Nat.not_lt_zero _)
        · exact $getGe _ _ (by omega)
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

omit [LawfulWords σ] in
theorem getLsbD_getWordBits (st : σ) (w : Nat) :
    ∀ o i, w ≤ 64 → (getWordBits st o w).toBitVec.getLsbD i = (decide (i < w) && bitW st (o + i)) := by
  induction w using Nat.strongRecOn with
  | _ w ih =>
  intro o i hw
  rw [getWordBits]
  by_cases h0 : w = 0
  · subst h0; simp
  simp only [h0, dite_false]
  have hm : min (64 - o % 64) w ≤ 64 := by omega
  have hm0 : 0 < min (64 - o % 64) w := by omega
  have ihr := ih (w - min (64 - o % 64) w) (by omega) (o + min (64 - o % 64) w)
    (i - min (64 - o % 64) w) (by omega)
  generalize hmdef : min (64 - o % 64) w = m at *
  have hk64 : o % 64 % 64 = o % 64 := Nat.mod_eq_of_lt (by omega)
  by_cases hm64 : m = 64
  · -- The whole field is in one word, and nothing is left over.
    subst hm64
    have hw64 : w = 64 := by omega
    have ho : o % 64 = 0 := by omega
    subst hw64
    rw [show getWordBits st (o + 64) (64 - 64) = 0 by simp [getWordBits]]
    simp [ho]
    unfold bitW
    by_cases hi : i < 64
    · have e1 : (o + i) / 64 = o / 64 := by omega
      have e2 : (o + i) % 64 = i := by omega
      simp [hi, e1, e2]
    · simp [hi]
  have hmlt : m % 64 = m := Nat.mod_eq_of_lt (by omega)
  simp [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, getLsbD_lowBits_ofNat _ _ (show m ≤ 64 by omega)]
  rw [hmlt, ihr]
  unfold bitW
  by_cases him : i < m
  · have e1 : (o + i) / 64 = o / 64 := by omega
    have e2 : (o + i) % 64 = o % 64 + i := by omega
    have : o % 64 + i < 64 := by omega
    have : i < w := by omega
    simp [*]
  · have e3 : o + m + (i - m) = o + i := by omega
    rw [e3]
    by_cases hi64 : i < 64
    · have : i - m < w - m ↔ i < w := by omega
      simp [*]
    · have : ¬ i < w := by omega
      simp [*]

theorem bitW_setWordBits (st : σ) (w : Nat) :
    ∀ o v j, w ≤ 64 → j < 64 * Words.size σ →
      bitW (setWordBits st o w v) j =
        if o ≤ j ∧ j < o + w then v.toBitVec.getLsbD (j - o) else bitW st j := by
  induction w using Nat.strongRecOn generalizing st with
  | _ w ih =>
  intro o v j hw hj
  rw [setWordBits]
  by_cases h0 : w = 0
  · subst h0; simp; intro h1 h2; omega
  simp only [h0, dite_false]
  generalize hmdef : min (64 - o % 64) w = m
  have hm : m ≤ 64 := by omega
  have hm0 : 0 < m := by omega
  rw [ih (w - m) (by omega) _ (o + m) _ j (by omega) hj]
  by_cases hrest : o + m ≤ j ∧ j < o + m + (w - m)
  · have : o ≤ j ∧ j < o + w := by omega
    simp only [hrest, this, and_self, ite_true]
    have hm64 : m < 64 := by omega
    simp [UInt64.toBitVec_shiftRight, BitVec.getLsbD_ushiftRight]
    rw [Nat.mod_eq_of_lt hm64]
    congr 1
    omega
  · simp only [hrest, ite_false]
    unfold bitW
    rw [LawfulWords.get_set _ _ _ _ (by omega)]
    by_cases hsame : o / 64 = j / 64
    · simp only [hsame, ite_true]
      rw [getLsbD_setBits _ _ _ _ _ (by omega)]
      by_cases hin : o ≤ j ∧ j < o + w
      · have : o % 64 ≤ j % 64 ∧ j % 64 < o % 64 + m := by omega
        simp only [hin, this, and_self, ite_true]
        congr 1
        omega
      · have : ¬ (o % 64 ≤ j % 64 ∧ j % 64 < o % 64 + m) := by omega
        simp only [hin, this, ite_false]
    · have : ¬ (o ≤ j ∧ j < o + w) := by omega
      simp [hsame, this]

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
