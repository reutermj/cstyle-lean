module

public import CStyle.Runtime

/-!
Storage in words for structs of more than 8 bytes. Apart from `CStyle.Runtime`, so that only the
struct declarations, not the rest of the library, wait for the 31 storage types.
-/

@[expose] public section

namespace CStyle

/-! ### Words

A struct of more than 8 bytes is stored in a structure of `UInt64` words, `Words2` up to
`Words32`, a single object of plain scalars (and, with an unboxing compiler, a value). Bit `k` of
the struct is bit `k % 64` of word `k / 64`, which on little-endian targets is the same byte order
as C's. -/

/-- Storage of `size` words read and written by index. Past the end words read as zero and
writes do nothing. -/
class Words (σ : Type) where
  size : Nat
  zero : σ
  get : σ → Nat → UInt64
  set : σ → Nat → UInt64 → σ

/-- The `width`-bit field (at most 64) at bit `offset` of words `st`. -/
def getWordBits [Words σ] (st : σ) (offset width : Nat) : UInt64 :=
  if _h : width = 0 then 0 else
    -- The field's bits in word `offset / 64`: `m` of them, from bit `k`.
    let k := offset % 64
    let m := min (64 - k) width
    let piece := (Words.get st (offset / 64) >>> k.toUInt64) &&& lowBits m.toUInt64
    piece ||| (getWordBits st (offset + m) (width - m) <<< m.toUInt64)
termination_by width
decreasing_by omega

/-- Words `st` with the `width`-bit field at bit `offset` replaced by the low bits of `v`. -/
def setWordBits [Words σ] (st : σ) (offset width : Nat) (v : UInt64) : σ :=
  if _h : width = 0 then st else
    let k := offset % 64
    let m := min (64 - k) width
    let word := setBits (Words.get st (offset / 64)) k.toUInt64 m.toUInt64 v
    setWordBits (Words.set st (offset / 64) word) (offset + m) (width - m) (v >>> m.toUInt64)
termination_by width
decreasing_by omega

instance [Words σ] : CStorage σ :=
  { readBits := getWordBits,
    writeBits := setWordBits }

/-- `words_storage n`: the structure `Words<n>` of `n` words and its `Words` instance. -/
macro "words_storage" n:num : command => do
  let k := n.getNat
  let name := Lean.mkIdent (.mkSimple s!"Words{k}")
  let fields := (List.range k).toArray.map fun i => Lean.mkIdent (.mkSimple s!"w{i}")
  let i := Lean.mkIdent `i
  let st := Lean.mkIdent `st
  let v := Lean.mkIdent `v
  let idx := (List.range k).toArray.map fun j => Lean.Syntax.mkNumLit (toString j)
  let reads ← fields.mapM fun f => `($st.$f:ident)
  let get ← (idx.zip reads).foldrM (fun (j, r) acc => `(if $i = $j then $r else $acc)) (← `(0))
  let setFields ← (idx.zip fields).mapM fun (j, f) => `(if $i = $j then $v else $st.$f:ident)
  `(/-- A struct's storage of $(Lean.quote (toString k)) words. -/
    structure $name where $[$fields:ident : UInt64 := 0]* deriving DecidableEq
    instance : Words $name where
      size := $n
      zero := {}
      get := fun $st $i => $get
      set := fun $st $i $v => ⟨$setFields,*⟩)

words_storage 2
words_storage 3
words_storage 4
words_storage 5
words_storage 6
words_storage 7
words_storage 8
words_storage 9
words_storage 10
words_storage 11
words_storage 12
words_storage 13
words_storage 14
words_storage 15
words_storage 16
words_storage 17
words_storage 18
words_storage 19
words_storage 20
words_storage 21
words_storage 22
words_storage 23
words_storage 24
words_storage 25
words_storage 26
words_storage 27
words_storage 28
words_storage 29
words_storage 30
words_storage 31
words_storage 32

end CStyle

end
