module

public import CStyle.Runtime
public meta import Lean.Elab.Command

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

/-- The `width`-bit field (at most 64) at bit `offset` of words `st`: the rest of word
`offset / 64` from bit `offset % 64`, and the start of the next word when the field crosses into it.
Not recursive, so that at a constant offset it folds to shifts of one or two words. -/
@[inline] def getWordBits [Words σ] (st : σ) (offset width : Nat) : UInt64 :=
  let i := offset / 64
  let k := offset % 64
  let lo := Words.get st i >>> k.toUInt64
  let hi := if k + width ≤ 64 then 0 else Words.get st (i + 1) <<< (64 - k).toUInt64
  (lo ||| hi) &&& lowBits width.toUInt64

/-- Words `st` with the `width`-bit field (at most 64) at bit `offset` replaced by the low bits of
`v`: `m` bits in word `offset / 64` and the rest at the start of the next word. -/
@[inline] def setWordBits [Words σ] (st : σ) (offset width : Nat) (v : UInt64) : σ :=
  let i := offset / 64
  let k := offset % 64
  let m := min (64 - k) width
  let st := Words.set st i (setBits (Words.get st i) k.toUInt64 m.toUInt64 v)
  if width ≤ m then st
  else Words.set st (i + 1) (setBits (Words.get st (i + 1)) (0 : Nat).toUInt64 (width - m).toUInt64
    (v >>> m.toUInt64))

instance [Words σ] : CStorage σ :=
  { readBits := getWordBits,
    writeBits := setWordBits }

/-! What the compiler sees for `Words.get` and `Words.set`. The instance's methods are an `if` per
word. At a literal word index, as for a scalar member, they fold to one word, so they must inline
there. At an index the compiler does not know, as in `s.m[i]`, they compile to a branch per word,
and `set`'s join points each carry the words chosen before it: code quadratic in the number of
words, in every function that reads or writes an array element of a struct. So past `inlineWords`
words, the compiled methods inline only at a literal index, and otherwise call one copy compiled
with the storage. Up to it, they inline everywhere: the code is still small, and an element's
access is faster inline than through a call.

The compiler inlines an `inline_if_reduce` function only where the value it matches on is a
constructor. `getAt` and `setAt` match on `i == i`, which folds to `true` exactly where `i` is a
literal. Both arms are the instance's method: the `true` arm as its `if`s, which inline, and the
`false` arm, never taken, through the instance, so that the two arms differ and the compiler keeps
the match. -/

/-- The most words whose `Words` methods the compiler inlines at any index. -/
meta def inlineWords : Nat := 8

/-- `words_storage n`: the structure `Words<n>` of `n` words and its `Words` instance. Under a
compiler with `@[unboxed_struct]` the structure is a value, as a struct of the same bytes is in C,
rather than a heap object. -/
syntax (name := wordsStorage) "words_storage" num : command

@[command_elab wordsStorage] meta def elabWordsStorage : Lean.Elab.Command.CommandElab := fun stx => do
  let unboxed := Lean.isAttribute (← Lean.getEnv) `unboxed_struct
  for cmd in ← Lean.Elab.liftMacroM (wordsStorageCmds ⟨stx[1]⟩ unboxed) do
    Lean.Elab.Command.withScope (fun sc => { sc with
        opts := sc.opts.setBool `warn.classDefReducibility false }) do
      Lean.Elab.Command.elabCommand cmd
where
  wordsStorageCmds (n : Lean.TSyntax `num) (unboxed : Bool) :
      Lean.MacroM (Array (Lean.TSyntax `command)) := do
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
    let struct ← if unboxed then
        `(/-- A struct's storage of $(Lean.quote (toString k)) words. -/
          @[unboxed_struct] structure $name where $[$fields:ident : UInt64 := 0]* deriving DecidableEq, Inhabited)
      else
        `(/-- A struct's storage of $(Lean.quote (toString k)) words. -/
          structure $name where $[$fields:ident : UInt64 := 0]* deriving DecidableEq, Inhabited)
    let instCmd ← `(instance : Words $name where
        size := $n
        zero := {}
        get := fun $st $i => $get
        set := fun $st $i $v => ⟨$setFields,*⟩)
    if k ≤ inlineWords then return #[struct, instCmd]
    let inst := Lean.mkIdent (.mkSimple s!"instWords{name.getId}")
    let compiled := Lean.mkIdent (.mkSimple s!"instWords{name.getId}Compiled")
    let sub (n : String) := Lean.mkIdent (name.getId ++ .mkSimple n)
    let c := Lean.mkIdent `c
    return #[struct, instCmd,
      ← `(/-- `Words.get`, inlined where `c` is a constructor. -/
        @[inline_if_reduce] def $(sub "getAt") ($c : Bool) ($st : $name) ($i : Nat) : UInt64 :=
          match $c:ident with
          | true => $get
          | false => Words.get $st $i),
      ← `(/-- `Words.set`, inlined where `c` is a constructor. -/
        @[inline_if_reduce] def $(sub "setAt") ($c : Bool) ($st : $name) ($i : Nat) ($v : UInt64) :
            $name :=
          match $c:ident with
          | true => ⟨$setFields,*⟩
          | false => Words.set $st $i $v),
      -- `noinline` and semireducible, unlike an instance: the compiler passes the dictionary as a
      -- constant to code it does not specialize, rather than building it, both methods inlined,
      -- in every such function. `specialize` exports its body to other modules, so that its
      -- methods still inline where they are called.
      ← `(/-- The `Words` instance as compiled: its methods through `getAt` and `setAt`. -/
        @[noinline, specialize] def $compiled : Words $name where
          size := $n
          zero := {}
          get := fun $st $i => $(sub "getAt") ($i == $i) $st $i
          set := fun $st $i $v => $(sub "setAt") ($i == $i) $st $i $v),
      ← `(@[csimp] theorem $(Lean.mkIdent (.mkSimple s!"instWords{name.getId}_eq_compiled")) :
            @$inst = @$compiled :=
          show Words.mk _ _ _ _ = Words.mk _ _ _ _ from
          congr (congrArg (Words.mk _ _) (funext fun $st => funext fun $i => by
              cases $i == $i <;> rfl))
            (funext fun $st => funext fun $i => funext fun $v => by cases $i == $i <;> rfl))]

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
