module

public import CStyle.Laws
public import CStyle.Mem

/-!
The laws of `CStyle.Mem`: pointers are faithful struct members, and what was stored is loaded back.
Apart from `CStyle.Mem` so that the C syntax, which needs only the memory operations, does not
wait for `CStyle.Laws` to build.
-/

@[expose] public section

namespace CStyle

instance : FaithfulCValue (Ptr n) where
  framed := bitsValue_framed 64 _ _ (by decide) (by decide)
  roundTrip := roundTrip_of _ 64 _ _ rfl (by decide) (by decide) fun v => by
    cases v
    simp only [Ptr.mk.injEq]
    exact (by
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp; omega)
  zeroCanon := bitsValue_zeroCanon 64 _ _ (by decide) (by decide) (by simp)

instance : AlwaysCanonCValue (Ptr n) :=
  ⟨bitsValue_alwaysCanon 64 _ _ (by decide) (by decide) fun _ => by simp [UInt64.and_assoc]⟩

/-! Reasoning about memory: what was stored is loaded back, and stores elsewhere leave it. -/

theorem Mem.read_write [CValue α] [LawfulCValue α] (m : Mem) (b : Nat) (v : α)
    (h : b + CValue.bits α ≤ 8 * m.bytes.size) : (m.write b v).read b = v :=
  LawfulCValue.roundTrip m.bytes b v h

theorem Mem.read_write_disjoint [CValue α] [FramedCValue α] [CValue β] [FramedCValue β] (m : Mem)
    (b b' : Nat) (v : α) (hd : b + CValue.bits α ≤ b' ∨ b' + CValue.bits β ≤ b)
    (h : b + CValue.bits α ≤ 8 * m.bytes.size) (h' : b' + CValue.bits β ≤ 8 * m.bytes.size) :
    ((m.write b v).read b' : β) = m.read b' :=
  CStyle.read_write_disjoint FramedCValue.framed FramedCValue.framed m.bytes b b' v hd h h'

end CStyle

end
