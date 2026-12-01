module

public meta import Lean.Elab.Command
public import CStyle.Syntax
public import CStyle.Laws

/-!
Structs with C's memory layout, and member access into them.

A `struct` (without `lean`) has the layout Clang and GCC give it under the System V ABI on
little-endian targets (Linux and macOS on x86-64 and ARM64), so C code compiled for the target can
share it. Up to 8 bytes it is stored in a single `uint8_t`..`uint64_t`, which Lean passes in
registers and never reference counts; a larger one is a `ByteArray` of exactly `sizeof` bytes. See
`CStorage` and `CValue` in CStyle.Runtime.

Each struct records its layout in `<name>.cLayout`, which structs containing it and the member
access elaborators below read.
-/

public section

namespace CStyle

open Lean Elab Command Term Meta

/-- A member of a struct with C's layout. -/
structure Member where
  name : String
  /-- In bits from the start of the struct. -/
  offset : Nat
  /-- The width of a bit field, or the size in bits of the member's type (of one element, for an
  array). -/
  bits : Nat
  /-- The length of an array member. -/
  count : Option Nat
  /-- The member's Lean type; an array's element type. -/
  type : Name
  isBitField : Bool
  deriving Inhabited

structure Layout where
  /-- `sizeof`, in bytes. -/
  size : Nat
  /-- `_Alignof`, in bytes. -/
  align : Nat
  members : Array Member
  /-- How C spells the type: `struct Tag`, or the typedef's name. -/
  cType : String := ""
  deriving Inhabited

meta def Layout.encode (l : Layout) : String :=
  "\n".intercalate <| s!"{l.size} {l.align}" :: l.cType :: l.members.toList.map fun m =>
    s!"{m.name} {m.offset} {m.bits} {m.count.getD 0} {m.count.isSome} {m.isBitField} {m.type}"

meta def Layout.decode (s : String) : Option Layout := do
  let lines := s.splitOn "\n"
  let [size, align] := (lines.head?.getD "").splitOn " " | none
  let cType := lines.tail.head?.getD ""
  let members ← lines.tail.tail.mapM fun line => do
    let [name, offset, bits, count, isArray, isBitField, type] := line.splitOn " " | none
    return { name, offset := ← offset.toNat?, bits := ← bits.toNat?,
             count := if isArray == "true" then count.toNat? else none,
             type := type.toName, isBitField := isBitField == "true" }
  return { size := ← size.toNat?, align := ← align.toNat?, members := members.toArray, cType }

/-- The layout of the struct `n`, if it has C's layout. -/
meta def getLayout? (env : Environment) (n : Name) : Option Layout := do
  let .defnInfo d ← env.find? (n ++ `cLayout) | none
  let .lit (.strVal s) := d.value.consumeMData | none
  Layout.decode s

meta def alignUp (n a : Nat) : Nat := (n + a - 1) / a * a

/-- A member of type `T *` has type name `CStyle.PtrTo ++ T`. -/
meta def ptrToPrefix : Name := `CStyle.PtrTo

/-- The Lean type a member's type name stands for. -/
meta def typeTerm [Monad m] [MonadQuotation m] (n : Name) : m Term :=
  if ptrToPrefix.isPrefixOf n then `(Ptr $(quote (n.replacePrefix ptrToPrefix .anonymous)))
  else pure (mkCIdent n)

meta def hexByte (b : Nat) : String :=
  let digits := Nat.toDigits 16 b
  "0x" ++ String.ofList (if digits.length == 1 then '0' :: digits else digits)

/-! ## Declaring structs -/

/-- A member type: its Lean name, size in bits, alignment in bytes and C spelling. -/
structure MemberType where
  name : Name
  bits : Nat
  align : Nat
  cType : String
  isInteger : Bool

/-- The C scalar type the Lean constant `n` is, e.g. `"uint32_t"` for ``uint32_t``. -/
meta def scalarOfName? (n : Name) : Option String :=
  ["bool", "uint8_t", "uint16_t", "uint32_t", "uint64_t", "int8_t", "int16_t", "int32_t", "int64_t",
    "size_t", "ssize_t", "float", "double"].find? fun s => (scalarInfo s).any (·.1 == n)

meta def memberType (t : TSyntax `ctype) : CommandElabM MemberType := do
  if let some c := scalarName? t then
    let some (n, some bits) := scalarInfo c
      | throwErrorAt t "`{c}` cannot be a struct member"
    let isInteger := c != "float" && c != "double"
    return { name := n, bits, align := bits / 8, cType := c, isInteger }
  let ref := t.raw[if t.raw.isOfKind ``tyName then 0 else 1]
  let n ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo ref
  -- Follow typedefs (and enums, which are `int32_t`) to a scalar or a struct. The member keeps
  -- the name it was declared with, which is what proof goals show.
  let env ← getEnv
  let mut target := n
  for _ in [0:64] do
    if let some l := getLayout? env target then
      return { name := n, bits := 8 * l.size, align := l.align, cType := l.cType, isInteger := false }
    if let some c := scalarOfName? target then
      let some (_, some bits) := scalarInfo c | break
      return { name := n, bits, align := bits / 8, cType := c,
               isInteger := c != "float" && c != "double" }
    let some (.defnInfo d) := env.find? target | break
    let .const next _ := d.value.consumeMData | break
    target := next
  throwErrorAt t "`{n}` has no C layout: it is a `lean struct` or not a C type"

/-- A pointer member, `T *x`: 64 bits. `self` is the struct being declared, which may point to
itself before it exists. -/
meta def pointerType (t : TSyntax `ctype) (self : Name) (selfNames : List Name) (packed : Bool) :
    CommandElabM MemberType := do
  let ref := t.raw[if t.raw.isOfKind ``tyName then 0 else 1]
  let target ← match scalarName? t with
    | some c => pure (scalarInfo c).get!.1
    | none =>
      try liftTermElabM <| realizeGlobalConstNoOverloadWithInfo ref
      catch _ =>
        if selfNames.contains ref.getId then pure self
        else throwErrorAt ref "unknown type `{ref.getId}`"
  let cTarget := match scalarName? t with
    | some c => c
    | none =>
      if t.raw.isOfKind ``tyStruct then s!"struct {ref.getId}"
      else ref.getId.toString
  return { name := ptrToPrefix ++ target, bits := 64, align := if packed then 1 else 8,
           cType := s!"{cTarget} *", isInteger := false }

/-- Places members as Clang and GCC do on System V targets: members are aligned to their type's
alignment, a bit field moves to the next unit of its declared type rather than cross it, a named
bit field aligns the struct like its type does, and the size is rounded up to the alignment. In a
`packed` struct everything is byte aligned and bit fields pack back to back. -/
meta def cLayout (packed : Bool) (fields : Array Field) (self : Name := .anonymous)
    (selfNames : List Name := []) :
    CommandElabM (Layout × Array (Member × String)) := do
  let mut offset := 0
  let mut align := 1
  let mut members := #[]
  for f in fields do
    if f.name.any (·.getId == `storage) then
      throwErrorAt f.ref "`storage` is reserved for the struct's bytes"
    let t ← if f.pointer then pointerType f.type self selfNames packed else memberType f.type
    let name := f.name.map (·.getId.toString) |>.getD ""
    let unitAlign := if packed then 1 else t.align
    match f.width with
    | some w =>
      let width := w.getNat
      unless t.isInteger && t.cType != "size_t" && t.cType != "ssize_t" && !t.cType.startsWith "struct" do
        throwErrorAt f.type "a bit field must have an integer or `bool` type"
      if f.size.isSome then throwErrorAt w "a bit field cannot be an array"
      let limit := if t.cType == "bool" then 1 else t.bits
      if width == 0 then throwErrorAt w "zero-width bit fields are not supported yet"
      if width > limit then throwErrorAt w s!"a `{t.cType}` bit field is at most {limit} bits wide"
      if !packed && offset / t.bits != (offset + width - 1) / t.bits then
        offset := alignUp offset t.bits
      if let some x := f.name then
        members := members.push
          ({ name, offset, bits := width, count := none, type := t.name, isBitField := true },
           s!"  {t.cType} {x.getId} : {width};")
        -- An unnamed bit field is padding and does not affect alignment.
        align := max align unitAlign
      offset := offset + width
    | none =>
      let some x := f.name | throwErrorAt f.ref "a member needs a name"
      let count ← f.size.mapM fun
        | some n => match n.raw[0].isNatLit? with
          | some n => pure n
          | none => throwErrorAt n "an array member's length must be a number"
        | none => throwErrorAt f.ref
            "a struct with C's layout has a fixed size; use a `lean struct` for a growable array"
      offset := alignUp offset (8 * unitAlign)
      let decl := match count with
        | some n => s!"  {t.cType} {x.getId}[{n}];"
        | none => s!"  {t.cType} {x.getId};"
      members := members.push
        ({ name, offset, bits := t.bits, count, type := t.name, isBitField := false }, decl)
      offset := offset + t.bits * count.getD 1
      align := max align unitAlign
  if offset == 0 then throwError "a struct needs at least one member"
  let size := alignUp ((offset + 7) / 8) align
  return ({ size, align, members := members.map (·.1) }, members)

/-- The C value that sets every bit of a bit field. -/
meta def cAllOnes (m : Member) (cType : String) : String :=
  if cType == "bool" then "1"
  else if cType.startsWith "u" then s!"{(1 <<< m.bits) - 1}ULL"
  else "-1"

meta def numLit (n : Nat) : NumLit := Syntax.mkNumLit (toString n)

/-- How a member is stored, as a `CValue`: the element's, when `element` (an array subscripted). -/
meta def memberValue [Monad m] [MonadQuotation m] (mem : Member) (element := false) : m Term := do
  let elem ← typeTerm mem.type
  if mem.isBitField then `((scalarValue $(numLit mem.bits) : CValue $elem))
  else if let (some n, false) := (mem.count, element) then
    `((arrayValue (inferInstance : CValue $elem) $(numLit n)))
  else `((inferInstance : CValue $elem))

/-- A proof that `memberValue mem` reads and writes only its own bits. -/
meta def memberFramed [Monad m] [MonadQuotation m] (mem : Member) : m Term := do
  let elem ← typeTerm mem.type
  if mem.isBitField then `(bitsValue_framed $(numLit mem.bits) _ _ (by decide) (by decide))
  else if let some n := mem.count then
    `(arrayValue_framed _ (FramedCValue.framed (α := $elem)) $(numLit n) (by decide))
  else `(FramedCValue.framed (α := $elem))

/-- The member's Lean type. -/
meta def memberType' [Monad m] [MonadQuotation m] (mem : Member) : m Term := do
  let elem ← typeTerm mem.type
  if mem.count.isSome then `(Array $elem) else pure elem

meta def memberBits (m : Member) : Nat := m.bits * m.count.getD 1

/-- How a member takes part in a struct's invariant and extensionality. -/
inductive Faith where
  /-- A whole value that reads back exactly (`FaithfulCValue`); for an array, its elements. -/
  | full
  /-- A bit field (`LawfulCBitField`). -/
  | bits
  /-- Neither, e.g. `float`: not covered by extensionality. -/
  | none

meta def Faith.isNone : Faith → Bool
  | .none => true
  | _ => false

meta def hasInstance (cls : Name) (τ : Name) : CommandElabM Bool := liftTermElabM do
  let t ← elabType (← `($(mkCIdent cls) $(← typeTerm τ)))
  return (← Meta.trySynthInstance t) matches .some _

meta def faithOf (m : Member) : CommandElabM Faith := do
  if m.isBitField then
    return if ← hasInstance ``LawfulCBitField m.type then .bits else .none
  return if ← hasInstance ``FaithfulCValue m.type then .full else .none

/-- A member, with the terms the generated definitions and proofs need. -/
structure GMember where
  m : Member
  faith : Faith
  x : Ident
  /-- Its `CValue`, its proof of `Framed`, and the same for one element of an array. -/
  val : Term
  framed : Term
  ev : Term
  ef : Term
  ty : Term
  off : NumLit
  width : NumLit
  /-- Element bits (for an array) or bits. -/
  eb : NumLit
  stable : Term
  zeroCanon : Term

meta def mkGMember (name : Ident) (m : Member) : CommandElabM GMember := do
  let faith ← faithOf m
  let elem ← typeTerm m.type
  let w := numLit m.bits
  let (stable, zeroCanon) ← match faith with
    | .bits => pure (← `(scalarValue_stable (α := $elem) $w (by decide) (by decide) (by decide)),
                     ← `(scalarValue_zeroCanon (α := $elem) $w (by decide) (by decide) (by decide)))
    | _ => pure (← `(stable_of_roundTrip (LawfulCValue.roundTrip (α := $elem))),
                 ← `(FaithfulCValue.zeroCanon (α := $elem)))
  return { m, faith, x := mkIdentFrom name (.mkSimple m.name), val := ← memberValue m,
           framed := ← memberFramed m, ev := ← `((inferInstance : CValue $elem)),
           ef := ← `(FramedCValue.framed (α := $elem)), ty := ← memberType' m,
           off := numLit m.offset, width := numLit (memberBits m), eb := numLit m.bits,
           stable, zeroCanon }

/-- The conjunct of `S.WF` for member `g` of storage `st`. -/
meta def canonConj (g : GMember) (st : Term) : CommandElabM Term := do
  if g.faith.isNone then return ← `(True)
  match g.m.count with
  | some n => `(∀ e, e < $(numLit n) → ($(g.ev)).Canon $st ($(g.off) + e * $(g.eb)))
  | none => `(($(g.val)).Canon $st $(g.off))

/-- `a ∧ b ∧ ...`. -/
meta def mkAnd (ts : Array Term) : CommandElabM Term := do
  let some last := ts.back? | `(True)
  ts.pop.foldrM (fun t acc => `($t ∧ $acc)) last

/-- `⟨a, b, ...⟩`. -/
meta def mkTuple (ts : Array Term) : CommandElabM Term :=
  if h : ts.size = 1 then pure ts[0] else `(⟨$ts,*⟩)

/-- The member's bits, for `omega`: `($(g.val)).bits = width`. -/
meta def bitsFact (g : GMember) (element := false) : CommandElabM (TSyntax `tactic) :=
  if element then `(tactic| have : ($(g.ev)).bits = $(g.eb) := rfl)
  else `(tactic| have : ($(g.val)).bits = $(g.width) := rfl)

/-- Proof that the member `g` of a well-formed struct stays canonical after a write by `wv`
(framed by `wf`, `wb` bits wide) at `wo`, which is disjoint from it. `extra` are facts for
`omega`. -/
meta def keepCanon (g : GMember) (h : Ident) (wf wv : Term) (wo : Term) (wbits : TSyntax `tactic)
    (extra : TSyntax `tactic) (hcap : Ident) (v : Term) : CommandElabM Term := do
  if g.faith.isNone then return ← `(trivial)
  let gb ← bitsFact g (g.m.count.isSome)
  let _ := wv
  match g.m.count with
  | some _ =>
    `(fun e he => canon_write_disjoint $(g.ef) $wf ($h e he) $wo $v
        (by $gb:tactic; $wbits:tactic; $extra:tactic; omega)
        (by $gb:tactic; rw [$hcap:ident]; omega)
        (by $wbits:tactic; $extra:tactic; rw [$hcap:ident]; omega))
  | none =>
    `(canon_write_disjoint $(g.framed) $wf $h $wo $v
        (by $gb:tactic; $wbits:tactic; $extra:tactic; omega)
        (by $gb:tactic; rw [$hcap:ident]; omega)
        (by $wbits:tactic; $extra:tactic; rw [$hcap:ident]; omega))

/-- `h.1`, `h.2.1`, ..., `h.2.2...2`: the parts of a proof of a `n`-fold conjunction. -/
meta def conjParts (h : Ident) (n : Nat) : CommandElabM (Array Term) := do
  let mut out := #[]
  let mut rest : Term := h
  for i in [0:n] do
    if i + 1 == n then out := out.push rest
    else
      out := out.push (← `($rest |>.1))
      rest ← `($rest |>.2)
  return out

/-- `@[simp]` lemmas about the members: setting a member changes that member, and no other. -/
meta def memberLemmas (name : Ident) (gs : Array GMember) : CommandElabM (Array (TSyntax `command)) := do
  let mut cmds := #[]
  let bound ← `(by rw [s.wf.1]; decide)
  for gx in gs do
    let x := gx.x
    for gy in gs do
      let y := gy.x
      let lemmaName := mkIdentFrom name (name.getId ++ .mkSimple s!"{gy.m.name}_modify_{gx.m.name}")
      if gx.m.name == gy.m.name then
        if gx.m.isBitField then
          let w := numLit gx.m.bits
          cmds := cmds.push (← `(@[simp] public theorem $lemmaName (s : $name) (f : $(gx.ty) → $(gx.ty)) :
              (s |>.$(modifyName x):ident f |>.$x:ident) =
                CBitField.ofBits (Nat.toUInt64 $w) (CBitField.toBits (f (s |>.$x:ident)) &&& lowBits (Nat.toUInt64 $w)) :=
              bitsValue_read_write $w _ _ (by decide) (by decide) s.storage $(gx.off) _ $bound))
        else if gx.faith.isNone then
          continue
        else if let some n := gx.m.count then
          cmds := cmds.push (← `(@[simp] public theorem $lemmaName (s : $name) (f : $(gx.ty) → $(gx.ty))
              (h : (f (s |>.$x:ident)).size = $(numLit n)) :
              (s |>.$(modifyName x):ident f |>.$x:ident) = f (s |>.$x:ident) :=
              arrayValue_read_write _ FramedCValue.framed LawfulCValue.roundTrip $(numLit n)
                s.storage $(gx.off) _ h $bound))
        else
          cmds := cmds.push (← `(@[simp] public theorem $lemmaName (s : $name) (f : $(gx.ty) → $(gx.ty)) :
              (s |>.$(modifyName x):ident f |>.$x:ident) = f (s |>.$x:ident) :=
              LawfulCValue.roundTrip s.storage $(gx.off) _ $bound))
      else
        cmds := cmds.push (← `(@[simp] public theorem $lemmaName (s : $name) (f : $(gx.ty) → $(gx.ty)) :
            (s |>.$(modifyName x):ident f |>.$y:ident) = (s |>.$y:ident) :=
            read_write_disjoint $(gx.framed) $(gy.framed) s.storage $(gx.off) $(gy.off) _ (by decide)
              $bound $bound))
    if let some n := gx.m.count then
      let sizeName := mkIdentFrom name (name.getId ++ .mkSimple s!"{gx.m.name}_size")
      cmds := cmds.push (← `(@[simp] public theorem $sizeName (s : $name) :
          (s |>.$x:ident).size = $(numLit n) := arrayValue_size _ _ _ _))
  return cmds

/-- Extensionality, and the facts that make the struct a faithful member of other structs. -/
meta def extDecls (name : Ident) (gs : Array GMember) (storage : Term) (wfName : Ident)
    (wfZero : Ident) (fromRaw : Term → CommandElabM Term) (small : Bool) (sizeLit bitsLit : NumLit)
    (backingLean : String) : CommandElabM (Array (TSyntax `command)) := do
  let sub (suffix : String) : Ident := mkIdentFrom name (name.getId ++ .mkSimple suffix)
  let storageExt := sub "storage_ext"
  let ext := sub "ext"
  let castSelf := sub "cast_self"
  let st := mkIdent `st
  let st' := mkIdent `st'
  let j := mkIdent `j
  let hcap := mkIdent `hcap
  let hcap' := mkIdent `hcap'
  let hpad := mkIdent `hpad
  let hpad' := mkIdent `hpad'
  let hs := gs.mapIdx fun i _ => mkIdent (.mkSimple s!"h{i}")
  let hs' := gs.mapIdx fun i _ => mkIdent (.mkSimple s!"h{i}'")
  let es := gs.mapIdx fun i _ => mkIdent (.mkSimple s!"e{i}")
  let pat ← mkTuple (#[(⟨hcap.raw⟩ : Term), ⟨hpad.raw⟩] ++ hs.map (⟨·.raw⟩))
  let pat' ← mkTuple (#[(⟨hcap'.raw⟩ : Term), ⟨hpad'.raw⟩] ++ hs'.map (⟨·.raw⟩))
  -- Bit `j`: inside some member, from its canonical bits; otherwise padding.
  let mut cases ← `(by rw [$hpad:ident $j hj (by omega), $hpad':ident $j hj (by omega)])
  for (g, i) in gs.zipIdx.reverse do
    let proof ← match g.m.count with
      | some n => do
        let ebf ← bitsFact g true
        `(have hq : ($j - $(g.off)) / $(g.eb) < $(numLit n) := by omega
          bits_eq_of_canon $(g.ef) ($(hs[i]!) _ hq) ($(hs'[i]!) _ hq) (array_elem_eq _ $(numLit n) $(es[i]!) _ hq)
            (by $ebf:tactic; rw [$hcap:ident]; omega) (by $ebf:tactic; rw [$hcap':ident]; omega) $j
            (by $ebf:tactic; omega) (by $ebf:tactic; omega))
      | none => do
        let bf ← bitsFact g
        `(bits_eq_of_canon $(g.framed) $(hs[i]!) $(hs'[i]!) $(es[i]!)
            (by $bf:tactic; rw [$hcap:ident]; omega) (by $bf:tactic; rw [$hcap':ident]; omega) $j hm.1
            (by $bf:tactic; omega))
    cases ← `(if hm : $(g.off) ≤ $j ∧ $j < $(g.off) + $(g.width) then $proof else $cases)
  let eqBinders ← gs.zipIdx.mapM fun (g, i) =>
    `(Lean.Parser.Term.bracketedBinderF| ($(es[i]!) : ($(g.val)).read $st $(g.off) = ($(g.val)).read $st' $(g.off)))
  let sBinders ← gs.zipIdx.mapM fun (g, i) =>
    `(Lean.Parser.Term.bracketedBinderF| ($(es[i]!) : (s |>.$(g.x):ident) = (t |>.$(g.x):ident)))
  let mut cmds := #[
    ← `(public theorem $storageExt ($st $st' : $storage) (h : $wfName $st) (h' : $wfName $st') $eqBinders* :
          $st = $st' :=
          match h, h' with
          | $pat, $pat' => storage_eq (by rw [$hcap:ident, $hcap':ident]) fun $j:ident hj => by
              rw [$hcap:ident] at hj
              exact $cases),
    -- Not `@[ext]`: deriving `ext_iff` from it unfolds the members' bit operations.
    ← `(public theorem $ext (s t : $name) $sBinders* : s = t := by
          obtain ⟨a, hs⟩ := s
          obtain ⟨b, ht⟩ := t
          have hab := $storageExt a b hs ht $es*
          subst hab
          rfl),
    ← `(public theorem $(sub "ext_iff") {s t : $name} :
          s = t ↔ $(← mkAnd (← gs.mapM fun g => `((s |>.$(g.x):ident) = (t |>.$(g.x):ident)))) :=
          ⟨fun h => by subst h; exact $(← mkTuple (gs.map fun _ => (⟨(mkIdent `rfl).raw⟩ : Term))),
           fun $(mkIdent `h):ident => $ext s t $(← conjParts (mkIdent `h) gs.size)*⟩)]
  -- Converting well-formed raw storage gives it back.
  let x := mkIdent `x
  let raw ← fromRaw x
  let memberGoals ← gs.zipIdx.mapM fun (g, i) => do
    let later := (gs.zipIdx.filter (·.2 > i)).reverse.map fun (g', _) =>
      mkIdentFrom name (name.getId ++ .mkSimple s!"{g.m.name}_modify_{g'.m.name}")
    let same := mkIdentFrom name (name.getId ++ .mkSimple s!"{g.m.name}_modify_{g.m.name}")
    let finish ← if g.m.isBitField then
        `(tactic| exact scalarValue_trunc $(numLit g.m.bits) (by decide) (by decide) (by decide) $x
            $(g.off) (by rw [h.1]; decide))
      else `(tactic| rfl)
    `(by
        show ($raw |>.$(g.x):ident) = ($(g.val)).read $x $(g.off)
        try simp only [$[$later:ident],*]
        simp only [$same:ident, arrayValue_size]
        all_goals $finish:tactic)
  cmds := cmds.push (← `(public theorem $castSelf ($x : $storage) (h : $wfName $x) :
      (CCast.cast $x : $name) = ⟨$x, h⟩ := $ext _ _ $memberGoals*))
  -- A faithful member of other structs.
  if small then
    let low := mkCIdent (.str `CStyle s!"{backingLean}_low_of_padding")
    cmds := cmds.push (← `(public instance : FaithfulCValue $name where
        framed := bitsValue_framed $bitsLit _ _ (by decide) (by decide)
        roundTrip := by
          intro σ _ _ st o v hb
          show (CCast.cast (CBitField.ofBits 64 (CStorage.readBits (CStorage.writeBits st o $bitsLit
            (CBitField.toBits v.storage)) o $bitsLit) : $storage) : $name) = v
          rw [LawfulCStorage.readBits_writeBits_same st o $bitsLit _ (by decide) (by decide) hb,
            $low:ident v.storage $bitsLit (by decide) (fun j h1 h2 => v.wf.2.1 j h2 (by omega)),
            show (CBitField.ofBits 64 (CBitField.toBits v.storage) : $storage) = v.storage by
              simp [CBitField.toBits, CBitField.ofBits]]
          exact $castSelf v.storage v.wf
        zeroCanon := by
          intro σ _ _ st o hb hz
          show CStorage.writeBits st o $bitsLit (CBitField.toBits (CCast.cast (CBitField.ofBits 64
            (CStorage.readBits st o $bitsLit) : $storage) : $name).storage) = st
          rw [readBits_eq_zero st o $bitsLit (by decide) hb hz,
            show (CBitField.ofBits 64 (0 : UInt64) : $storage) = 0 from rfl, $castSelf:ident 0 $wfZero]
          exact writeBits_of_allZero st o $bitsLit _ (by decide) (by decide) hb (by decide) hz))
  else
    let dataSize := sub "data_size"
    cmds := cmds ++ #[
      ← `(public theorem $dataSize (s : $name) : s.storage.data.size = $sizeLit := by
            have : 8 * s.storage.data.size = 8 * $sizeLit := s.wf.1
            omega),
      ← `(public instance : FaithfulCValue $name where
        framed := mapValue_framed _ (arrayValue_framed _ FramedCValue.framed $sizeLit (by decide)) _ _
        roundTrip := by
          intro σ _ _ st o v hb
          show (CCast.cast (ByteArray.mk ((arrayValue (inferInstance : CValue UInt8) $sizeLit).read
            ((arrayValue (inferInstance : CValue UInt8) $sizeLit).write st o v.storage.data) o)) : $name) = v
          rw [arrayValue_read_write _ FramedCValue.framed LawfulCValue.roundTrip $sizeLit st o _
            ($dataSize v) hb]
          exact $castSelf v.storage v.wf
        zeroCanon := by
          intro σ _ _ st o hb hz
          have hread := bytes_read_zero st o $sizeLit hb hz
          show (arrayValue (inferInstance : CValue UInt8) $sizeLit).write st o (CCast.cast (ByteArray.mk
            ((arrayValue (inferInstance : CValue UInt8) $sizeLit).read st o)) : $name).storage.data = st
          rw [hread, show ByteArray.mk (zeroBytes $sizeLit).data = zeroBytes $sizeLit from rfl,
            $castSelf:ident _ $wfZero]
          show (arrayValue (inferInstance : CValue UInt8) $sizeLit).write st o (zeroBytes $sizeLit).data = st
          rw [← hread]
          have hbits : CValue.bits $name = $sizeLit * 8 := rfl
          exact array_canon FramedCValue.framed $sizeLit st o (by omega) fun e he =>
            have := elem_le $sizeLit 8 e he
            FaithfulCValue.zeroCanon st (o + e * 8) (by have : CValue.bits UInt8 = 8 := rfl; omega)
              (fun j h1 h2 => hz j (by omega) (by have : CValue.bits UInt8 = 8 := rfl; omega)))]
  return cmds

/-- The bits of a struct that hold member values: C's conversion clears the rest, including the
padding of nested structs. -/
meta partial def valueMask (env : Environment) (l : Layout) : Nat :=
  l.members.foldl (init := 0) fun acc m =>
    let one := match getLayout? env m.type with
      | some inner => valueMask env inner
      | none => (1 <<< m.bits) - 1
    let elems := (List.range (m.count.getD 1)).foldl (init := 0) fun a i => a ||| (one <<< (i * m.bits))
    acc ||| (elems <<< m.offset)

/-- The C side: the declaration, conversions, and a check of each member's position. -/
meta def cSide (name : Ident) (cName : String) (isTypedef : Bool) (small : Bool) (size : Nat)
    (backingC : String)
    (storage zero : Term) (layout : Layout) (members : Array (Member × String)) (packed : Bool) :
    CommandElabM (Array (TSyntax `command)) := do
  let sizeLit := numLit size
  let bytesOf := mkIdentFrom name (name.getId ++ `cBytes)
  let mut cmds := #[← if small then
      `(@[expose] public def $bytesOf (st : $storage) : List UInt8 :=
          littleEndianBytes (CBitField.toBits st) $sizeLit)
    else
      `(@[expose] public def $bytesOf (st : $storage) : List UInt8 := st.toList)]
  let maskBits := valueMask (← getEnv) layout
  -- The conversion functions are named after the type as C code spells it.
  let fn := if isTypedef then name.getId.getString! else cName
  let maskBytes := (List.range size).map fun i => (maskBits >>> (8 * i)) % 256
  let maskC := ", ".intercalate (maskBytes.map hexByte)
  let convert := if small then
      s!"static inline struct {cName} {fn}_from_lean({backingC} raw) \{
  struct {cName} s;
  memcpy(&s, &raw, sizeof s);
  return s;
}

static inline {backingC} {fn}_to_lean(struct {cName} s) \{
  {backingC} raw = 0;
  memcpy(&raw, &s, sizeof s);
  return raw & ({backingC})UINT64_C({maskBits});
}
"
    else
      s!"static inline struct {cName} {fn}_from_lean(b_lean_obj_arg bytes) \{
  struct {cName} s;
  memcpy(&s, lean_sarray_cptr(bytes), sizeof s);
  return s;
}

static inline lean_obj_res {fn}_to_lean(struct {cName} s) \{
  static const uint8_t mask[] = \{{maskC}};
  lean_object *bytes = lean_alloc_sarray(1, sizeof s, sizeof s);
  uint8_t *data = lean_sarray_cptr(bytes);
  memcpy(data, &s, sizeof s);
  for (size_t i = 0; i < sizeof s; i++) data[i] &= mask[i];
  return bytes;
}
"
  let attr := if packed then " __attribute__((packed))" else ""
  let body := "\n".intercalate (members.map (·.2)).toList
  let opening := if isTypedef then s!"typedef struct {cName}" else s!"struct {cName}"
  let closing := if isTypedef then s!"{attr} {name.getId.getString!};" else s!"{attr};"
  let cDecl := s!"{opening} \{
{body}
}{closing}

_Static_assert(sizeof(struct {cName}) == {size}, \"struct {cName}: size differs from Lean's layout\");

{convert}"
  let declName := mkIdentFrom name (name.getId ++ `cDecl)
  cmds := cmds.push (← `(public def $declName : String := $(Syntax.mkStrLit cDecl)))
  -- Each member's bits set, in C through the member and in Lean on the raw storage: the bytes
  -- must agree. Then all members at once.
  let fill (m : Member) : CommandElabM (String × Term) := do
    let cType := (members.find? (·.1.name == m.name)).map (·.2.trimAscii.toString.splitOn " " |>.head!) |>.getD ""
    let c := if m.isBitField then s!"    s.{m.name} = {cAllOnes m cType};\n"
      else s!"    memset(&s.{m.name}, 0xFF, sizeof s.{m.name});\n"
    return (c, ← `(fun (st : $storage) => fillOnes st $(numLit m.offset) $(numLit (memberBits m))))
  let mut parts : Array Term := #[]
  let mut everything := zero
  let mut assignAll := ""
  for m in layout.members do
    let (c, f) ← fill m
    parts := parts.push (← checkBlock cName s!"member {m.name}" c bytesOf (← `($f $zero)))
    everything ← `($f $everything)
    assignAll := assignAll ++ c
  parts := parts.push (← checkBlock cName "all members" assignAll bytesOf everything)
  let checkName := mkIdentFrom name (name.getId ++ `cCheck)
  cmds := cmds.push (← `(public def $checkName : String := String.join [$parts,*]))
  return cmds
where
  /-- C code that sets members of a zeroed struct and compares its bytes with Lean's. -/
  checkBlock (cName what assign : String) (bytesOf : Ident) (value : Term) : CommandElabM Term := do
    let before := s!"  \{
    struct {cName} s;
    memset(&s, 0, sizeof s);
{assign}    static const unsigned char expected[] = \{"
    let after := s!"};
    if (memcmp(&s, expected, sizeof s) != 0) \{
      fprintf(stderr, \"struct {cName}: {what} differs from Lean's layout\\n\");
      failures++;
    }
  }
"
    `($(Syntax.mkStrLit before) ++ cByteList ($bytesOf $value) ++ $(Syntax.mkStrLit after))

/-- The struct's definitions and proofs. -/
meta def elabCStruct (name : Ident) (packed : Bool) (fields : Array Field)
    (typedef : Option (Option Ident) := none) : CommandElabM Unit := do
  let self := (← getCurrNamespace) ++ name.getId
  let selfNames := name.getId :: (match typedef with | some (some t) => [t.getId] | _ => [])
  let (layout, members) ← cLayout packed fields self selfNames
  -- C names: the struct's tag, and how C code spells the type.
  let tag := match typedef with
    | some (some t) => t.getId.getString!
    | _ => name.getId.getString!
  let layout := { layout with
    cType := if typedef.isSome then name.getId.getString! else s!"struct {tag}" }
  let size := layout.size
  let small := size ≤ 8
  let sizeLit := numLit size
  let bitsLit := numLit (8 * size)
  let backingC := if size ≤ 1 then "uint8_t" else if size ≤ 2 then "uint16_t"
    else if size ≤ 4 then "uint32_t" else "uint64_t"
  let backingLean := if size ≤ 1 then "UInt8" else if size ≤ 2 then "UInt16"
    else if size ≤ 4 then "UInt32" else "UInt64"
  let cap := if small then (if size ≤ 1 then 8 else if size ≤ 2 then 16 else if size ≤ 4 then 32 else 64)
    else 8 * size
  let capLit := numLit cap
  let storage : Term ← if small then pure (mkCIdent (.mkSimple backingC)) else `(ByteArray)
  let zero ← if small then `((0 : $storage)) else `(zeroBytes $sizeLit)
  let allZero (o n : Term) : CommandElabM Term :=
    if small then `($(mkCIdent (.str `CStyle s!"allZero_{backingC.dropEnd 2}")) $o $n)
    else `(allZero_bytes $sizeLit $o $n)
  let gs ← layout.members.mapM (mkGMember name)
  let allFaithful := gs.all (!·.faith.isNone)
  let sub (suffix : String) : Ident := mkIdentFrom name (name.getId ++ .mkSimple suffix)
  let wfName := sub "WF"
  let capZero := sub "cap_zero"
  let wfZero := sub "wf_zero"
  let j := mkIdent `j
  let st := mkIdent `st
  let hcap := mkIdent `hcap
  let hpad := mkIdent `hpad
  let hs := gs.mapIdx fun i _ => mkIdent (.mkSimple s!"h{i}")
  -- `j` lies in some member.
  let inMember ← mkOr (← gs.mapM fun g => `($(g.off) ≤ $j ∧ $j < $(g.off) + $(g.width)))
  let conjs ← gs.mapM (canonConj · st)
  let mut cmds : Array (TSyntax `command) := #[]
  -- The invariant: capacity, zero padding, canonical members.
  cmds := cmds.push (← `(
    /-- The invariant of a `$name`'s storage: its capacity, zero padding and canonical members. -/
    @[expose] public def $wfName ($st : $storage) : Prop :=
      $(← mkAnd (#[← `(capacity $st = $capLit),
        ← `(∀ $j:ident, $j < $capLit → ¬ ($inMember) → CStorage.readBits $st $j 1 = 0)] ++ conjs))))
  cmds := cmds.push (← `(public theorem $capZero : capacity $zero = $capLit := by
      first | rfl | (show 8 * (zeroBytes _).size = _; simp [zeroBytes, ByteArray.size])))
  -- Zero storage is well formed.
  let zeroConjs ← gs.mapM fun g => do
    if g.faith.isNone then return ← `(trivial)
    match g.m.count with
    | some _ => `(fun e he => $(g.zeroCanon) $zero ($(g.off) + e * $(g.eb))
        (by $(← bitsFact g true):tactic; rw [$capZero:ident]; omega) ($(← allZero (← `(_)) (← `(_)))))
    | none => `($(g.zeroCanon) $zero $(g.off)
        (by $(← bitsFact g):tactic; rw [$capZero:ident]; omega) ($(← allZero (← `(_)) (← `(_)))))
  cmds := cmds.push (← `(public theorem $wfZero : $wfName $zero :=
      $(← mkTuple (#[← `($capZero), ← `(fun $j:ident hj _ => $(← allZero (← `(0)) capLit) $j (Nat.zero_le _) (by omega))] ++ zeroConjs))))
  cmds := cmds ++ #[
    ← `(public structure $name where
          storage : $storage
          wf : $wfName storage),
    ← `(public instance : Inhabited $name := ⟨⟨$zero, $wfZero⟩⟩),
    ← `(public instance : DecidableEq $name := fun a b =>
          if h : a.storage = b.storage then isTrue (by cases a; cases b; simp_all)
          else isFalse fun e => h (e ▸ rfl))]
  -- Getters, and writes that keep the invariant.
  let pattern ← mkTuple (#[(⟨hcap.raw⟩ : Term), ⟨hpad.raw⟩] ++ hs.map (⟨·.raw⟩))
  for (g, i) in gs.zipIdx do
    let get := sub g.m.name
    cmds := cmds.push (← `(@[expose, inline] public def $get (s : $name) : $(g.ty) :=
        ($(g.val)).read s.storage $(g.off)))
    -- Writing the whole member.
    let v := mkIdent `v
    let wb ← bitsFact g
    let selfConj ← if g.faith.isNone then `(trivial) else match g.m.count with
      | some n => `(fun e he => array_write_canon $(g.ef) $(g.stable) $(numLit n) $st $(g.off) $v
          (by $(← bitsFact g true):tactic; rw [$hcap:ident]; omega) e he)
      | none => `(canon_write $(g.framed) $(g.stable) $st $(g.off) $v (by $wb:tactic; rw [$hcap:ident]; omega))
    let mut setConjs := #[]
    for (g', i') in gs.zipIdx do
      setConjs := setConjs.push <| ← if i' == i then pure selfConj
        else keepCanon g' hs[i']! g.framed g.val g.off wb (← `(tactic| skip)) hcap v
    let padProof ← `(fun $j:ident hj hnot => by
        $wb:tactic
        rw [($(g.framed)).write_frame $st $(g.off) $v $j 1 (by rw [$hcap:ident]; omega)
          (by rw [$hcap:ident]; omega) (by omega) (by omega) (by omega)]
        exact $hpad:ident $j hj hnot)
    let wfSet := sub s!"wf_set_{g.m.name}"
    let set := sub s!"set_{g.m.name}"
    let modify := mkIdentFrom name (name.getId ++ (modifyName g.x).getId)
    cmds := cmds ++ #[
      ← `(public theorem $wfSet ($st : $storage) (h : $wfName $st) ($v : $(g.ty)) :
            $wfName (($(g.val)).write $st $(g.off) $v) :=
          match h with
          | $pattern => $(← mkTuple (#[← `(by rw [($(g.framed)).capacity_write]; exact $hcap:ident), padProof] ++ setConjs))),
      ← `(@[expose, inline] public def $set (s : $name) ($v : $(g.ty)) : $name :=
            ⟨($(g.val)).write s.storage $(g.off) $v, $wfSet s.storage s.wf $v⟩),
      ← `(@[expose, inline] public def $modify (s : $name) (f : $(g.ty) → $(g.ty)) : $name :=
            $set s (f ($get s)))]
    -- Writing one element of an array member.
    if let some n := g.m.count then
      let iI := mkIdent `i
      let hi := mkIdent `hi
      let eo ← `($(g.off) + $iI * $(g.eb))
      let eb ← bitsFact g true
      let inside ← `(tactic| have := $hi:ident)
      let selfConj ← if g.faith.isNone then `(trivial) else
        `(fun e he => by
            by_cases heq : e = $iI
            · subst heq
              exact canon_write $(g.ef) $(g.stable) $st _ $v (by $eb:tactic; rw [$hcap:ident]; omega)
            · exact canon_write_disjoint $(g.ef) $(g.ef) ($(hs[i]!) e he) _ $v
                (by $eb:tactic; have := $hi:ident; omega) (by $eb:tactic; rw [$hcap:ident]; omega)
                (by $eb:tactic; rw [$hcap:ident]; omega))
      let mut elemConjs := #[]
      for (g', i') in gs.zipIdx do
        elemConjs := elemConjs.push <| ← if i' == i then pure selfConj
          else keepCanon g' hs[i']! g.ef g.ev eo eb inside hcap v
      let padProof ← `(fun $j:ident hj hnot => by
          $eb:tactic
          have := $hi:ident
          rw [($(g.ef)).write_frame $st $eo $v $j 1 (by rw [$hcap:ident]; omega)
            (by rw [$hcap:ident]; omega) (by omega) (by omega) (by omega)]
          exact $hpad:ident $j hj hnot)
      let wfSetElem := sub s!"wf_setElem_{g.m.name}"
      let modifyElem := sub s!"modifyElem_{g.m.name}"
      let elem ← typeTerm g.m.type
      cmds := cmds ++ #[
        ← `(public theorem $wfSetElem ($st : $storage) (h : $wfName $st) ($iI : Nat)
              ($hi : $iI < $(numLit n)) ($v : $elem) : $wfName (($(g.ev)).write $st $eo $v) :=
            match h with
            | $pattern => $(← mkTuple (#[← `(by rw [($(g.ef)).capacity_write]; exact $hcap:ident), padProof] ++ elemConjs))),
        ← `(@[expose, inline] public def $modifyElem (s : $name) ($iI : Nat) (f : $elem → $elem) : $name :=
              if $hi:ident : $iI < $(numLit n) then
                ⟨($(g.ev)).write s.storage $eo (f (($(g.ev)).read s.storage $eo)), $wfSetElem s.storage s.wf $iI $hi _⟩
              else s)]
  -- Converting raw bits or bytes copies the members.
  let fromRaw (raw : Term) : CommandElabM Term := do
    let init ← `((default : $name))
    gs.foldlM (init := init) fun acc g =>
      `($acc |>.$(modifyName g.x):ident (fun _ => ($(g.val)).read $raw $(g.off)))
  let rawI := mkIdent `raw
  cmds := cmds ++ #[
    ← `(public instance : CCast $name $storage := ⟨fun s => s.storage⟩),
    ← `(public instance : CCast $storage $name := ⟨fun $rawI:ident => $(← fromRaw rawI)⟩)]
  if small then
    cmds := cmds ++ #[
      ← `(public instance : CValue $name :=
            bitsValue $bitsLit (fun s => CBitField.toBits s.storage)
              (fun x => CCast.cast (CBitField.ofBits 64 x : $storage))),
      ← `(public instance : FramedCValue $name := ⟨bitsValue_framed $bitsLit _ _ (by decide) (by decide)⟩)]
  else
    cmds := cmds ++ #[
      ← `(public instance : CValue $name :=
            mapValue (arrayValue (inferInstance : CValue UInt8) $sizeLit) (fun s => s.storage.data)
              (fun a => CCast.cast (ByteArray.mk a))),
      ← `(public instance : FramedCValue $name :=
            ⟨mapValue_framed _ (arrayValue_framed _ FramedCValue.framed $sizeLit (by decide)) _ _⟩)]
  cmds := cmds ++ (← memberLemmas name gs)
  if allFaithful then
    cmds := cmds ++ (← extDecls name gs storage wfName wfZero fromRaw small sizeLit bitsLit
      backingLean)
  let named := layout.members.map fun m => mkIdentFrom name (.mkSimple m.name)
  cmds := cmds.push (← liftMacroM <| structRepr name named)
  let layoutName := sub "cLayout"
  cmds := cmds.push (← `(@[expose] public def $layoutName : String := $(Syntax.mkStrLit layout.encode)))
  cmds := cmds ++ (← cSide name tag (typedef.isSome) small size backingC storage zero layout members
    packed)
  -- `T *` for this struct is a `Ptr` to its name.
  cmds := cmds.push (← `(public instance : Pointee $(quote self) $name := ⟨⟩))
  if let some (some t) := typedef then
    if t.getId != name.getId then
      cmds := cmds.push (← `(public abbrev $t := $name))
      cmds := cmds.push (← `(public instance : Pointee $(quote ((← getCurrNamespace) ++ t.getId)) $name := ⟨⟩))
  let debug := (← IO.getEnv "CSTYLE_DEBUG").isSome
  for cmd in cmds do
    let before := (← get).messages.toList.length
    elabCommand cmd
    if debug then
      let msgs := (← get).messages.toList.drop before
      if msgs.any (·.severity == .error) then
        logInfo m!"errors above come from:\n{cmd}"
where
  mkOr (ts : Array Term) : CommandElabM Term := do
    let some last := ts.back? | `(False)
    ts.pop.foldrM (fun t acc => `($t ∨ $acc)) last

@[command_elab cdeclCmd] meta def elabCStructCmd : CommandElab := fun stx => do
  let d := stx[0]
  if d.isOfKind ``dStruct then
    elabCStruct ⟨d[2]⟩ (firstAtom? d[0] == some "packed") (d[4].getArgs.map parseField)
  else if d.isOfKind ``dTypedefStruct then
    let tag := (optional? d[3]).map (⟨·⟩)
    elabCStruct ⟨d[7]⟩ (firstAtom? d[1] == some "packed") (d[5].getArgs.map parseField) (some tag)
  else throwUnsupportedSyntax

/-! ## Member access -/

inductive Step where
  | field (name : Ident)
  | index (i : Term)
  /-- `*`: through a pointer; nothing for a reference, which is already the value. -/
  | deref

meta def parseStep (s : Syntax) : Step :=
  let s := if s.getNumArgs == 1 then s[0] else s
  if s.isToken "^" || s[0].isToken "^" then .deref
  else if s[0].isToken "." then .field ⟨s[1]⟩ else .index ⟨s[1]⟩

/-- A path into a struct with C's layout: where it ends, and what is there. -/
structure Place where
  /-- Bits from the start of the struct: a constant plus terms for subscripts. -/
  offset : Nat
  dynamic : Array Term
  /-- Conditions for the subscripts to be in bounds. -/
  guards : Array Term
  member : Member
  /-- An array member that has been subscripted is the element. -/
  isElement : Bool
  /-- The struct's own member the path goes through. -/
  top : Member

meta def Place.offsetTerm (p : Place) : TermElabM Term :=
  p.dynamic.foldlM (fun acc t => `($acc + $t)) (Syntax.mkNumLit (toString p.offset))

meta def Place.guard? (p : Place) : TermElabM (Option Term) :=
  if p.guards.isEmpty then pure none
  else some <$> p.guards[1:].foldlM (fun acc g => `($acc && $g)) p.guards[0]!

/-- Follows `steps` from a struct with layout `layout` for as long as they stay inside it. -/
meta def walk (env : Environment) (layout : Layout) (steps : List Step) :
    TermElabM (Option Place × List Step) := do
  let .field f :: rest := steps | return (none, steps)
  let some m := layout.members.find? (·.name == f.getId.toString)
    | throwErrorAt f "no member `{f.getId}`"
  let mut place : Place :=
    { offset := m.offset, dynamic := #[], guards := #[], member := m, isElement := false, top := m }
  let mut rest := rest
  repeat
    match rest, place with
    | .index i :: rest', { member := { count := some n, .. }, isElement := false, .. } =>
      let i' ← `(($i : Nat))
      let bits := Syntax.mkNumLit (toString place.member.bits)
      place := { place with dynamic := place.dynamic.push (← `($i' * $bits)),
                            guards := place.guards.push (← `(decide ($i' < $(Syntax.mkNumLit (toString n))))),
                            isElement := true }
      rest := rest'
    | .field f :: rest', _ =>
      if place.member.count.isSome && !place.isElement then break
      let some inner := getLayout? env place.member.type | break
      let some m := inner.members.find? (·.name == f.getId.toString)
        | throwErrorAt f "no member `{f.getId}`"
      place := { place with offset := place.offset + m.offset, member := m, isElement := false }
      rest := rest'
    | _, _ => break
  return (some place, rest)

/-- How the place `p` is stored. -/
meta def Place.value (p : Place) : TermElabM Term := memberValue p.member p.isElement

/-- Reads the place `p` of the struct `s`. -/
meta def readPlace (s : Term) (p : Place) : TermElabM Term := do
  let read ← `(($(← p.value)).read ($s).storage $(← p.offsetTerm))
  match ← p.guard? with
  | some g => `(if $g then $read else default)
  | none => return read

meta def layoutOf? (e : Expr) : TermElabM (Option (Name × Layout)) := do
  let ty ← whnfR (← instantiateMVars (← inferType e))
  let .const n _ := ty.getAppFn | return none
  return (getLayout? (← getEnv) n).map (n, ·)

/-- The type `e : Ptr n` points to. -/
meta def pointee? (e : Expr) : TermElabM (Option Expr) := do
  let ty ← whnfR (← instantiateMVars (← inferType e))
  unless ty.isAppOfArity ``Ptr 1 do return none
  let α ← mkFreshTypeMVar
  let cls := mkApp2 (mkConst ``Pointee) ty.appArg! α
  let some _ ← synthInstance? cls | throwError "no `Pointee` instance: `{ty}` points to an unknown type"
  return some (← instantiateMVars α)

/-- The memory a statement in a `heap` function reads through pointers. -/
meta def memTerm : TermElabM Term := do
  unless ((← getLCtx).findFromUserName? `__cstyle_mem).isSome do
    throwError "going through a pointer needs a `heap` function"
  return mkIdent `__cstyle_mem

/-- The address of a pointer, in bits. -/
meta def bitAddr (p : Term) : TermElabM Term := `(8 * ($p).addr.toNat)

mutual

/-- The value `p` points to, with the steps applied. A member of a struct is read by itself. -/
meta partial def readThrough (p : Expr) (α : Expr) (steps : List Step) : TermElabM Expr := do
  let mem ← memTerm
  let ps ← exprToSyntax p
  if let .const n _ := (← whnfR α).getAppFn then
    if let some layout := getLayout? (← getEnv) n then
      if let (some place, rest) ← walk (← getEnv) layout steps then
        let read ← `(($(← place.value)).read ($mem).bytes ($(← bitAddr ps) + $(← place.offsetTerm)))
        let read ← match ← place.guard? with
          | some g => `(if $g then $read else default)
          | none => pure read
        return ← elabPathRead (← elabTerm read none) rest
  elabPathRead (← elabTerm (← `((Mem.load $mem $ps : $(← exprToSyntax α)))) none) steps

/-- `base` with the steps applied, as a C rvalue. -/
meta partial def elabPathRead (base : Expr) (steps : List Step) : TermElabM Expr := do
  if steps.isEmpty then return base
  let s ← exprToSyntax base
  match steps with
  | .deref :: rest =>
    -- A reference is already the value; a pointer is read from memory.
    return ← match ← pointee? base with
      | some α => readThrough base α rest
      | none => elabPathRead base rest
  | .index i :: rest =>
    if let some α ← pointee? base then
      return ← readThrough (← elabTerm (← `(Ptr.add $s ($i : Int))) none) α rest
  | _ => pure ()
  if let some (_, layout) ← layoutOf? base then
    -- A direct member reads through its getter, which keeps proof goals readable.
    if let .field f :: rest := steps then
      if rest.isEmpty then
        return ← elabTerm (← `($s |>.$f:ident)) none
    let (some place, rest) ← walk (← getEnv) layout steps
      | throwError "a struct can only be followed by `.member`"
    return ← elabPathRead (← elabTerm (← readPlace s place) none) rest
  match steps with
  | .field f :: rest => elabPathRead (← elabTerm (← `($s |>.$f:ident)) none) rest
  | .index i :: rest => elabPathRead (← elabTerm (← `($s[$i]!)) none) rest
  | .deref :: rest => elabPathRead base rest
  | [] => return base

end

mutual

/-- How a write through the pointer `p` (to an `α`) changes memory: a `Mem → Mem`. -/
meta partial def writeThrough (p : Expr) (α : Expr) (steps : List Step) (g : Term) :
    TermElabM Term := do
  let ps ← exprToSyntax p
  let αs ← exprToSyntax α
  if steps.isEmpty then
    return ← `(fun m => Mem.store m $ps ($g (Mem.load m $ps : $αs)))
  let .const n _ := (← whnfR α).getAppFn | throwError "`{α}` has no members"
  let some layout := getLayout? (← getEnv) n | throwError "`{α}` has no C layout"
  let (some place, rest) ← walk (← getEnv) layout steps
    | throwError "a struct can only be followed by `.member`"
  let off ← `($(← bitAddr ps) + $(← place.offsetTerm))
  let val ← place.value
  if !rest.isEmpty then
    -- The member is itself a pointer: read it, and write through it.
    let mem ← memTerm
    let inner ← elabTerm (← `((($val).read ($mem).bytes $off))) none
    let some w ← memoryWrite? inner rest g | throwError "cannot assign through a scalar member"
    return w
  let write ← `(fun m => Mem.mk (($val).write m.bytes $off ($g (($val).read m.bytes $off))))
  match ← place.guard? with
  | some gd => `(fun m => if $gd then $write m else m)
  | none => return write

/-- A write along the path, if it goes through a pointer: how it changes memory. -/
meta partial def memoryWrite? (cur : Expr) (steps : List Step) (g : Term) : TermElabM (Option Term) := do
  match steps with
  | [] => return none
  | .deref :: rest =>
    match ← pointee? cur with
    | some α => return some (← writeThrough cur α rest g)
    | none => memoryWrite? cur rest g
  | .index i :: rest =>
    if let some α ← pointee? cur then
      let q ← elabTerm (← `(Ptr.add $(← exprToSyntax cur) ($i : Int))) none
      return some (← writeThrough q α rest g)
    memoryWrite? (← elabPathRead cur [.index i]) rest g
  | step :: rest => memoryWrite? (← elabPathRead cur [step]) rest g

end

/-- `base` with the part the steps name replaced by `g` of it. -/
meta partial def elabPathUpdate (base : Expr) (steps : List Step) (g : Term) : TermElabM Expr := do
  let ty ← instantiateMVars (← inferType base)
  let s ← exprToSyntax base
  if steps.isEmpty then
    return (← elabTermEnsuringType (← `($g $s)) ty).headBeta
  if let .deref :: rest := steps then
    if (← pointee? base).isSome then throwError "writing through a pointer needs a `heap` function"
    return ← elabPathUpdate base rest g
  -- A struct with C's layout: a member through `modify_f`, an element of an array member through
  -- `modifyElem_f`, both of which keep the struct's invariant. An element write is in place; a
  -- path into a nested struct reads it, updates it and writes it back.
  if (← layoutOf? base).isSome then
    if let [.field f] := steps then
      return ← elabTermEnsuringType (← `($s |>.$(modifyName f):ident $g)) ty
    let (part, rest, mk) ← match steps with
      | .field f :: .index i :: rest =>
        pure (← `(($s |>.$f:ident)[$i]!), rest,
          fun (h : Term) => `($s |>.$(mkIdentFrom f (.mkSimple s!"modifyElem_{f.getId}")):ident $i $h))
      | .field f :: rest =>
        pure (← `($s |>.$f:ident), rest, fun (h : Term) => `($s |>.$(modifyName f):ident $h))
      | _ => throwError "a struct can only be followed by `.member`"
    let partTy ← inferType (← elabTerm part none)
    let h ← withLocalDeclD `x partTy fun x => do
      mkLambdaFVars #[x] (← elabPathUpdate x rest g)
    return ← elabTermEnsuringType (← mk (← exprToSyntax h)) ty
  -- A `lean struct` or Lean array: update the part in place through `modify`.
  let (step, rest) ← match steps with
    | step :: rest => pure (step, rest)
    | [] => throwError "empty path"
  let part ← match step with
    | .field f => `($s |>.$f:ident)
    | .index i => `($s[$i]!)
    | .deref => return ← elabPathUpdate base rest g
  let partTy ← inferType (← elabTerm part none)
  let h ← withLocalDeclD `x partTy fun x => do
    mkLambdaFVars #[x] (← elabPathUpdate x rest g)
  let h ← exprToSyntax h
  let modified ← match step with
    | .field f => `($s |>.$(modifyName f):ident $h)
    | .index i => `($s |>.modify $i $h)
    | .deref => pure h
  elabTermEnsuringType modified ty

/-- The variable a path starts from. `p.x.y` is one identifier: if `p` is a local variable, its
members follow; otherwise the name is resolved as usual. -/
meta def pathBase (base : Term) (steps : List Step) : TermElabM (Term × List Step) := do
  if base.raw.isIdent then
    let n := base.raw.getId
    if !n.hasMacroScopes then
      if let root :: fields@(_ :: _) := n.components then
        if (← getLCtx).findFromUserName? root |>.isSome then
          return (mkIdentFrom base root, fields.map (.field <| mkIdentFrom base ·) ++ steps)
  return (base, steps)

@[term_elab cInit] meta def elabCInit : TermElab := fun stx expected? => do
  let ty ← whnfR (← elabType stx[2])
  let some n := ty.getAppFn.constName? | throwErrorAt stx[2] "`{stx[2]}` is not a struct"
  let env ← getEnv
  -- C skips unnamed bit fields when initializing in order.
  let names ← match getLayout? env n with
    | some l => pure <| (l.members.filter (·.name != "")).map (·.name)
    | none =>
      if isStructure env n then pure <| (getStructureFields env n).map (·.toString)
      else throwErrorAt stx[2] "`{stx[2]}` is not a struct"
  let vals := stx[5].getSepArgs
  if vals.size > names.size then
    throwErrorAt stx s!"too many initializers: `{n}` has {names.size} members"
  let mut acc ← `((default : $(⟨stx[2]⟩)))
  for (v, f) in vals.zip names do
    acc ← `($acc |>.$(mkIdent (.mkSimple s!"modify_{f}")):ident (fun _ => $(⟨v⟩)))
  elabTerm acc expected?

@[term_elab cPath] meta def elabCPath : TermElab := fun stx expected? => do
  let (base, steps) ← pathBase ⟨stx[1]⟩ (stx[2].getArgs.map parseStep).toList
  let e ← elabPathRead (← elabTerm base none) steps
  ensureHasType expected? e

@[term_elab cHUpdate] meta def elabCHUpdate : TermElab := fun stx expected? => do
  let (base, steps) ← pathBase ⟨stx[1]⟩ (stx[2].getArgs.map parseStep).toList
  let g : Term := ⟨stx[4]⟩
  let root ← elabTerm base none
  match ← memoryWrite? root steps g with
  | some change =>
    let rs ← exprToSyntax root
    elabTerm (← `((do modify $change; pure $rs : StateM Mem _))) expected?
  | none =>
    let stepsStx : Array (TSyntax ``cpathStep) := stx[2].getArgs.map (⟨·⟩)
    elabTerm (← `((pure (c_update% $base $stepsStx* with $g) : StateM Mem _))) expected?

@[term_elab cUpdate] meta def elabCUpdate : TermElab := fun stx _ => do
  let (base, steps) ← pathBase ⟨stx[1]⟩ (stx[2].getArgs.map parseStep).toList
  elabPathUpdate (← elabTerm base none) steps ⟨stx[4]⟩

end CStyle

end
