module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Tactic.Simp.Attr
public import CStyle.Syntax
public import CStyle.Bounds
public import CStyle.Laws
public import CStyle.WordsLaws

/-!
Structs with C's memory layout, and member access into them.

A `struct` (without `lean`) has the layout Clang and GCC give it under the System V ABI on
little-endian targets (Linux and macOS on x86-64 and ARM64), so C code compiled for the target can
share it. A struct of whole members over 8 bytes is a Lean structure of them (`isTyped`); under a
compiler with `[unboxed_struct]` so is a smaller one, and either is then an unboxed value with C's
layout. Any other struct is stored as its bytes: up to 8 bytes in a single `uint8_t`..`uint64_t`,
which Lean passes in registers and never reference counts; a larger one in `UInt64` words
(`CStyle.Words`) up to 256 bytes and in a `ByteArray` of exactly `sizeof` bytes past that. See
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
  /-- How C spells the type: `struct Tag`, `union Tag`, or the typedef's name. -/
  cType : String := ""
  /-- A union: every member starts at bit 0. -/
  isUnion : Bool := false
  /-- How Lean holds a value of the struct: `u8`..`u64` for a scalar of its bytes, `words` or
  `bytes` for raw storage in an object, `boxed` for a structure of its members in an object, and
  `sstruct` for a structure of its members that an unboxing compiler keeps as a value. -/
  repr : String := ""
  deriving Inhabited

meta def Layout.encode (l : Layout) : String :=
  "\n".intercalate <| s!"{l.size} {l.align} {l.isUnion} {l.repr}" :: l.cType :: l.members.toList.map fun m =>
    s!"{m.name} {m.offset} {m.bits} {m.count.getD 0} {m.count.isSome} {m.isBitField} {m.type}"

meta def Layout.decode (s : String) : Option Layout := do
  let lines := s.splitOn "\n"
  let [size, align, isUnion, repr] := (lines.head?.getD "").splitOn " " | none
  let cType := lines.tail.head?.getD ""
  let members ← lines.tail.tail.mapM fun line => do
    let [name, offset, bits, count, isArray, isBitField, type] := line.splitOn " " | none
    return { name, offset := ← offset.toNat?, bits := ← bits.toNat?,
             count := if isArray == "true" then count.toNat? else none,
             type := type.toName, isBitField := isBitField == "true" }
  return { size := ← size.toNat?, align := ← align.toNat?, members := members.toArray, cType,
           isUnion := isUnion == "true", repr }

/-- The layout of the struct `n`, if it has C's layout. -/
meta def getLayout? (env : Environment) (n : Name) : Option Layout := do
  let .defnInfo d ← env.find? (n ++ `cLayout) | none
  let .lit (.strVal s) := d.value.consumeMData | none
  Layout.decode s

meta def alignUp (n a : Nat) : Nat := (n + a - 1) / a * a

/-- A Lean structure of its members, rather than raw storage. -/
meta def Layout.isTyped (l : Layout) : Bool := l.repr == "boxed" || l.repr == "sstruct"

/-- The Lean type a member's type name stands for. -/
meta def typeTerm [Monad m] [MonadQuotation m] (n : Name) : m Term :=
  pure (mkCIdent n)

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
    -- `char` is unsigned in the kernel and on ARM64 Linux, and signed in the core: the declaration
    -- C reads the member through says `int8_t`.
    return { name := n, bits, align := bits / 8, cType := if c == "char" then "int8_t" else c,
             isInteger }
  let ref := t.raw[if t.raw.isOfKind ``tyName then 0 else 1]
  let n ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo ref
  checkSpelling ref (typeKeyword t) ref.getId n
  -- Follow typedefs (and enums, which are `uint32_t` or `int32_t`) to a scalar or a struct. The
  -- member keeps the name it was declared with, which is what proof goals show.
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
  if (header? (← getEnv) n).isSome then
    throwErrorAt t "`{n}` is the struct of a header, which each provider decides: only a function can \
      name it"
  throwErrorAt t "`{n}` has no C layout: it is a `lean struct` or not a C type"

/-- A pointer member, `T *x`: not yet in a struct with C's layout. Structs with pointers are Lean
structures (`ownsHeap`), so this is not reached from a declaration. -/
meta def pointerType (t : TSyntax `ctype) : CommandElabM MemberType :=
  throwErrorAt t "pointer members are not supported yet in a struct with C's layout"

/-- An array member's length: a number, or an expression over `const`s such as `N * 2`. Lean
computes it by reduction, so it cannot involve `size_t`, whose width depends on the platform. -/
meta def arrayLength (n : TSyntax `cexpr) : CommandElabM Nat := do
  let k ← match n.raw[0].isNatLit? with
    | some k => pure k
    | none =>
      let t ← liftMacroM <| transExpr n
      liftTermElabM do
        let e ← elabTermEnsuringType (← `((CIndex.toNat $t : Nat))) (some (mkConst ``Nat))
        synthesizeSyntheticMVarsNoPostponing
        let r ← withTransparency .all <| whnf (← instantiateMVars e)
        let some k := r.rawNatLit? <|> r.nat?
          | throwErrorAt n "an array member's length must be a constant Lean can compute: a \
              number, or an expression over fixed-width integer `const`s"
        pure k
  if k == 0 then throwErrorAt n "an array member's length must be positive"
  return k

/-- Places members as Clang and GCC do on System V targets: members are aligned to their type's
alignment, a bit field moves to the next unit of its declared type rather than cross it, a named
bit field aligns the struct like its type does, and the size is rounded up to the alignment. In a
`packed` struct everything is byte aligned and bit fields pack back to back. In a `union` every
member starts at 0 and the size is the largest member's, rounded up to the alignment. -/
meta def cLayout (packed : Bool) (fields : Array Field) (self : Name := .anonymous)
    (selfNames : List Name := []) (union := false) :
    CommandElabM (Layout × Array (Member × String)) := do
  let mut offset := 0
  let mut align := 1
  let mut members := #[]
  let mut unionBits := 0
  for f in fields do
    if f.name.any (·.getId == `storage) then
      throwErrorAt f.ref "`storage` is reserved for the struct's bytes"
    let t ← if f.pointer then pointerType f.type else memberType f.type
    let name := f.name.map (·.getId.toString) |>.getD ""
    let unitAlign := if packed then 1 else t.align
    match f.width with
    | some w =>
      if union then offset := 0
      let width := w.getNat
      unless t.isInteger && t.cType != "size_t" && t.cType != "ssize_t" && !t.cType.startsWith "struct" && !t.cType.startsWith "union" do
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
      if union then
        unionBits := max unionBits offset
        offset := 0
    | none =>
      let some x := f.name | throwErrorAt f.ref "a member needs a name"
      let count ← f.size.mapM fun
        | some n => arrayLength n
        | none => throwErrorAt f.ref
            "a struct with C's layout has a fixed size; use a `lean struct` for a growable array"
      offset := if union then 0 else alignUp offset (8 * unitAlign)
      let decl := match count with
        | some n => s!"  {t.cType} {x.getId}[{n}];"
        | none => s!"  {t.cType} {x.getId};"
      members := members.push
        ({ name, offset, bits := t.bits, count, type := t.name, isBitField := false }, decl)
      offset := offset + t.bits * count.getD 1
      align := max align unitAlign
      if union then
        unionBits := max unionBits offset
        offset := 0
  if union then offset := unionBits
  if offset == 0 then throwError "a struct needs at least one member"
  let size := alignUp ((offset + 7) / 8) align
  return ({ size, align, members := members.map (·.1), isUnion := union }, members)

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

/-- The member's Lean type. -/
meta def memberType' [Monad m] [MonadQuotation m] (mem : Member) : m Term := do
  let elem ← typeTerm mem.type
  if mem.count.isSome then `(Array $elem) else pure elem

meta def memberBits (m : Member) : Nat := m.bits * m.count.getD 1

meta def hasInstance (cls : Name) (τ : Name) : CommandElabM Bool := liftTermElabM do
  let t ← elabType (← `($(mkCIdent cls) $(← typeTerm τ)))
  return (← Meta.trySynthInstance t) matches .some _

/-- A member, with the terms the generated definitions and proofs need. Every member type reads
back what was written: a bit field's type is a `LawfulCBitField`, any other a `FaithfulCValue`. -/
structure GMember where
  m : Member
  x : Ident
  /-- Its `CValue`, the lemma that it is `Framed`, and the same for one element of an array. -/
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
  /-- `(val).bits = width` and, for an array, `(ev).bits = eb`: lemmas `addMemberFacts` declares,
  as are `framed` and `stable`, which name them. -/
  bitsId : Ident
  ebitsId : Ident
  /-- Every bit pattern is canonical (`CValue.AlwaysCanon`, of an element for an array), so the
  struct's invariant leaves the member out; `canonId` names the lemma that the member of a struct's
  storage is canonical. -/
  always : Bool
  canonId : Ident
  /-- The member of a union: members overlap, so the invariant cannot say each is canonical. -/
  inUnion : Bool := false

/-- Whether the struct's invariant says the member is canonical. -/
meta def GMember.hasConj (g : GMember) : Bool := !g.always && !g.inUnion

meta def mkGMember (name : Ident) (inUnion : Bool) (m : Member) : CommandElabM GMember := do
  let elem ← typeTerm m.type
  let w := numLit m.bits
  let zeroCanon ← if m.isBitField then `(scalarValue_zeroCanon' (α := $elem) $w rfl rfl rfl)
    else `(FaithfulCValue.zeroCanon (α := $elem))
  let sub (s : String) : Ident := mkIdentFrom name (name.getId ++ .mkSimple s!"{s}_{m.name}")
  let always ← if m.isBitField then pure true else hasInstance ``AlwaysCanonCValue m.type
  return { always, inUnion, canonId := sub "canon", m, x := mkIdentFrom name (.mkSimple m.name),
           val := ← memberValue m, framed := sub "framed", ev := ← `((inferInstance : CValue $elem)),
           ef := ← `(FramedCValue.framed (α := $elem)), ty := ← memberType' m,
           off := numLit m.offset, width := numLit (memberBits m), eb := numLit m.bits,
           stable := sub "stable", zeroCanon, bitsId := sub "bits", ebitsId := sub "ebits" }

/-- The conjunct of `S.WF` for member `g` of storage `st`. -/
meta def canonConj (g : GMember) (st : Term) : CommandElabM Term := do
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

/-- Extensionality, and the facts that make the struct a faithful member of other structs. -/
meta def extDecls (name : Ident) (gs : Array GMember)
    (wfZero : Ident) (small : Bool) (sizeLit bitsLit : NumLit) (backingLean : String)
    (words : Option (Term × NumLit) := none) :
    CommandElabM (Array (TSyntax `command) × Array (TSyntax `command)) := do
  let sub (suffix : String) : Ident := mkIdentFrom name (name.getId ++ .mkSimple suffix)
  let storageExt := sub "storage_ext"
  let ext := sub "ext"
  let castSelf := sub "cast_self"
  let es := gs.mapIdx fun i _ => mkIdent (.mkSimple s!"e{i}")
  let cgs := gs.zipIdx.filter (·.1.hasConj)
  let sBinders ← gs.zipIdx.mapM fun (g, i) =>
    `(Lean.Parser.Term.bracketedBinderF| ($(es[i]!) : (s |>.$(g.x):ident) = (t |>.$(g.x):ident)))
  -- `storage_ext` is built by `addStorageExt`.
  let mut cmds := #[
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
  -- `cast_self`, between these and the rest, is built by `addCastSelf`.
  let before := cmds
  cmds := #[]
  -- A faithful member of other structs.
  -- The invariant's padding part: its second conjunct, or the rest when there are no others.
  let v := mkIdent `v
  let padOf ← if cgs.isEmpty then `(($v).wf.2) else `(($v).wf.2.1)
  if small then
    let low := mkCIdent (.str `CStyle s!"{backingLean}_low_of_padding")
    let ofBitsToBits := mkCIdent (.str `CStyle s!"ofBits_toBits_{backingLean}")
    let above := sub "above_not_inMember"
    let le ← `(Nat.le_of_ble_eq_true rfl)
    cmds := cmds.push (← `(public instance : FaithfulCValue $name where
        framed := bitsValue_framed $bitsLit _ _ $le $le
        roundTrip := word_roundTrip $bitsLit rfl rfl _ _
          (fun ($v : $name) => $low:ident ($v).storage $bitsLit $le fun j h1 h2 => $padOf j h2 ($above j h1))
          $ofBitsToBits fun (s : $name) => $castSelf s.storage s.wf
        zeroCanon := word_zeroCanon $bitsLit rfl rfl _ _
          (congrArg (fun s : $name => CBitField.toBits s.storage) ($castSelf 0 $wfZero))))
  else if let some (wordsTy, capLit) := words then
    let above := sub "above_not_inMember"
    let capZero := sub "cap_zero"
    let j := mkIdent `j
    cmds := cmds.push (← `(public instance : FaithfulCValue $name where
        framed := copied_framed $sizeLit rfl _ _ _
        roundTrip := copied_roundTrip $sizeLit rfl _ _ _ $capZero rfl
          (fun $j h => Nat.lt_of_not_le fun hle => $above $j hle h)
          (fun $j hj _ => allZero_words (σ := $wordsTy) 0 $capLit $j (Nat.zero_le _) (by omega))
          (fun s => s.wf.1) (fun ($v : $name) => $padOf) (fun s => $castSelf s.storage s.wf)
        zeroCanon := copied_zeroCanon $sizeLit rfl _ _ _ rfl (allZero_words 0 _)
          (congrArg (fun s : $name => s.storage) ($castSelf _ $wfZero))))
  else
    let dataSize := sub "storage_size"
    cmds := cmds ++ #[
      ← `(public theorem $dataSize (s : $name) : s.storage.data.size = $sizeLit :=
            Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 7) s.wf.1),
      ← `(public instance : FaithfulCValue $name where
        framed := bytes_framed $sizeLit rfl _ _
        roundTrip := bytes_roundTrip $sizeLit _ _ $dataSize fun s => $castSelf s.storage s.wf
        zeroCanon := bytes_zeroCanon $sizeLit _ _
          (congrArg (fun s : $name => s.storage.data) ($castSelf _ $wfZero)))]
  return (before, cmds)

/-- `S.y_ofRaw : (S.ofRaw x).y = …read x off` for storage `x` of the struct's capacity, and from
them `S.cast_self : (CCast.cast x : S) = ⟨x, h⟩`: converting well-formed storage gives it back.
Conversion sets each member in turn, so member `y` of the result is reached through the
`S.y_modify_x` lemmas of the members set after it: a chain of `Eq.trans` per member, built as a
term because `simp` took most of a struct's time doing the same for n² rewrites. -/
meta def addCastSelf (self : Name) (gs : Array GMember) (cap : Nat) : TermElabM Unit := do
  let n (suffix : String) : Name := self ++ .mkSimple suffix
  let S := Lean.mkConst self
  let storageTy := (← inferType (Lean.mkConst (n "storage"))).bindingBody!
  -- `S.x_ofRaw`: converting storage of the struct's capacity reads each member from it.
  withLocalDeclD `x storageTy fun x => do
  withLocalDeclD `hcap (← mkEq (← mkAppM ``LawfulCStorage.capacity #[x]) (mkNatLit cap)) fun hcap => do
    let cast ← mkAppOptM ``CCast.cast #[storageTy, S, none, x]
    -- Conversion is `default |>.modify_m0 (fun _ => ...) |>.modify_m1 ...`; collect the struct
    -- before each step and its function.
    let mut e ← whnfI cast
    if let some unfolded ← unfoldDefinition? e then e := unfolded.headBeta
    let mut steps : Array (Expr × Expr) := #[]
    for g in gs.reverse do
      unless e.isAppOfArity (n s!"modify_{g.m.name}") 2 do
        throwError "unexpected conversion of {self}: {e}"
      steps := steps.push (e.appFn!.appArg!, e.appArg!)
      e := e.appFn!.appArg!
    steps := steps.reverse
    for (g, i) in gs.zipIdx do
      let (before, f) := steps[i]!
      let same := Lean.mkConst (n s!"{g.m.name}_modify_{g.m.name}")
      let framedTy ← inferType (Lean.mkConst (n s!"framed_{g.m.name}"))
      let α := framedTy.appFn!.appArg!
      let mut p ← match g.m.count with
        | some k => do
          let elemTy := α.appArg!
          let elemValue := (← inferType (Lean.mkConst (n s!"ebits_{g.m.name}"))).appFn!.appArg!.appArg!
          let size ← mkAppOptM ``arrayValue_size #[elemTy, none, elemValue, mkNatLit k, storageTy,
            none, x, mkNatLit g.m.offset]
          pure (mkApp3 same before f size)
        | none => pure (mkApp2 same before f)
      if g.m.isBitField then
        let w := mkNatLit g.m.bits
        let hb ← mkAppOptM ``bnd #[storageTy, none, none, α, none, x, none, none, hcap,
          Lean.mkConst (n s!"bits_{g.m.name}"), mkNatLit g.m.offset,
          ← mkEqRefl (Lean.mkConst ``Bool.true)]
        let trunc ← mkAppOptM ``scalarValue_trunc #[α, none, none, w,
          ← mkDecideProof (← mkLt (mkNatLit 0) w),
          ← mkDecideProof (← mkLe w (← mkAppOptM ``LawfulCBitField.width #[α, none, none])),
          ← mkDecideProof (← mkLe w (mkNatLit 64)), storageTy, none, none, x,
          mkNatLit g.m.offset, hb]
        p ← mkEqTrans p trunc
      for (g', k) in gs.zipIdx do
        if k > i then
          let (before', f') := steps[k]!
          p ← mkEqTrans (mkApp2 (Lean.mkConst (n s!"{g.m.name}_modify_{g'.m.name}")) before' f') p
      let get := Lean.mkConst (n g.m.name)
      let read ← mkAppOptM ``CValue.read #[α, framedTy.appArg!, storageTy, none, x,
        mkNatLit g.m.offset]
      let type ← mkForallFVars #[x, hcap]
        (← mkEq (mkApp get (mkApp (Lean.mkConst (n "ofRaw")) x)) read)
      addDecl (.thmDecl { name := n s!"{g.m.name}_ofRaw", levelParams := [], type,
                          value := ← mkLambdaFVars #[x, hcap] p })
  -- `S.cast_self`: well-formed storage converts to itself.
  withLocalDeclD `x storageTy fun x => withLocalDeclD `h (mkApp (Lean.mkConst (n "WF")) x) fun h => do
    let cast ← mkAppOptM ``CCast.cast #[storageTy, S, none, x]
    let hcap ← mkAppM ``And.left #[h]
    let proofs := gs.map fun g => mkApp2 (Lean.mkConst (n s!"{g.m.name}_ofRaw")) x hcap
    let self' := mkApp2 (Lean.mkConst (n "mk")) x h
    let type ← mkForallFVars #[x, h] (← mkEq cast self')
    let value ← mkLambdaFVars #[x, h] (mkAppN (Lean.mkConst (n "ext")) (#[cast, self'] ++ proofs))
    addDecl (.thmDecl { name := n "cast_self", levelParams := [], type, value })

/-- The bits of a struct that hold member values: C's conversion clears the rest, including the
padding of nested structs. -/
meta partial def valueMask (env : Environment) (l : Layout) : Nat :=
  -- A union keeps every byte up to its largest member, as its conversion copies them.
  if l.isUnion then (1 <<< (l.members.foldl (fun b m => max b (memberBits m)) 0)) - 1 else
  l.members.foldl (init := 0) fun acc m =>
    let one := match getLayout? env m.type with
      | some inner => valueMask env inner
      | none => (1 <<< m.bits) - 1
    let elems := (List.range (m.count.getD 1)).foldl (init := 0) fun a i => a ||| (one <<< (i * m.bits))
    acc ||| (elems <<< m.offset)

/-- The most words a struct is stored in (`CStyle.Words32`); a larger struct is a `ByteArray`. -/
meta def maxWords : Nat := 32

/-- The capacity in bits of the storage of a struct of `size` bytes. -/
meta def capacityOf (size : Nat) : Nat :=
  if size ≤ 1 then 8 else if size ≤ 2 then 16 else if size ≤ 4 then 32 else if size ≤ 8 then 64
  else if size ≤ 8 * maxWords then 64 * ((size + 7) / 8)
  else 8 * size

/-- The struct with C's layout a member of type `n` is, following typedefs; none for a scalar. -/
meta def layoutTarget? (env : Environment) (n : Name) : Option Name := Id.run do
  let mut target := n
  for _ in [0:64] do
    if (getLayout? env target).isSome then return some target
    let some (.defnInfo d) := env.find? target | return none
    let .const next _ := d.value.consumeMData | return none
    target := next
  return none

/-- The C side: the declaration, conversions, and a check of each member's position. -/
meta def cSide (name : Ident) (kw cName : String) (isTypedef : Bool) (small : Bool) (size : Nat)
    (backingC : String)
    (storage zero : Term) (layout : Layout) (members : Array (Member × String)) (packed : Bool)
    (words := false) (convert? : Option String := none) :
    CommandElabM (Array (TSyntax `command)) := do
  let sizeLit := numLit size
  let bytesOf := mkIdentFrom name (name.getId ++ `cBytes)
  let mut cmds := #[← if small then
      `(@[expose] public def $bytesOf (st : $storage) : List UInt8 :=
          littleEndianBytes (CBitField.toBits st) $sizeLit)
    else if words then
      `(@[expose] public def $bytesOf (st : $storage) : List UInt8 :=
          (List.range $sizeLit).map fun i => (CStorage.readBits st (8 * i) 8).toUInt8)
    else
      `(@[expose] public def $bytesOf (st : $storage) : List UInt8 := st.toList)]
  let maskBits := valueMask (← getEnv) layout
  -- The conversion functions are named after the type as C code spells it.
  let fn := if isTypedef then name.getId.getString! else cName
  let maskBytes := (List.range size).map fun i => (maskBits >>> (8 * i)) % 256
  let maskC := ", ".intercalate (maskBytes.map hexByte)
  let convert := if small then
      s!"static inline {kw} {cName} {fn}_from_lean({backingC} raw) \{
  {kw} {cName} s;
  memcpy(&s, &raw, sizeof s);
  return s;
}

static inline {backingC} {fn}_to_lean({kw} {cName} s) \{
  {backingC} raw = 0;
  memcpy(&raw, &s, sizeof s);
  return raw & ({backingC})UINT64_C({maskBits});
}
"
    else if words then
      -- Words are a constructor object holding only scalars, the struct's bytes in order.
      let wordBytes := 8 * ((size + 7) / 8)
      s!"static inline {kw} {cName} {fn}_from_lean(b_lean_obj_arg words) \{
  {kw} {cName} s;
  memcpy(&s, lean_ctor_scalar_cptr(words), sizeof s);
  return s;
}

static inline lean_obj_res {fn}_to_lean({kw} {cName} s) \{
  static const uint8_t mask[] = \{{maskC}};
  lean_object *words = lean_alloc_ctor(0, 0, {wordBytes});
  uint8_t *data = lean_ctor_scalar_cptr(words);
  memset(data, 0, {wordBytes});
  memcpy(data, &s, sizeof s);
  for (size_t i = 0; i < sizeof s; i++) data[i] &= mask[i];
  return words;
}
"
    else
      s!"static inline {kw} {cName} {fn}_from_lean(b_lean_obj_arg bytes) \{
  {kw} {cName} s;
  memcpy(&s, lean_sarray_cptr(bytes), sizeof s);
  return s;
}

static inline lean_obj_res {fn}_to_lean({kw} {cName} s) \{
  static const uint8_t mask[] = \{{maskC}};
  lean_object *bytes = lean_alloc_sarray(1, sizeof s, sizeof s);
  uint8_t *data = lean_sarray_cptr(bytes);
  memcpy(data, &s, sizeof s);
  for (size_t i = 0; i < sizeof s; i++) data[i] &= mask[i];
  return bytes;
}
"
  let convert := convert?.getD convert
  let attr := if packed then " __attribute__((packed))" else ""
  let body := "\n".intercalate (members.map (·.2)).toList
  let opening := if isTypedef then s!"typedef {kw} {cName}" else s!"{kw} {cName}"
  let closing := if isTypedef then s!"{attr} {name.getId.getString!};" else s!"{attr};"
  let typeDecl := s!"{opening} \{
{body}
}{closing}

_Static_assert(sizeof({kw} {cName}) == {size}, \"{kw} {cName}: size differs from Lean's layout\");
"
  let declName := mkIdentFrom name (name.getId ++ `cDecl)
  cmds := cmds.push (← `(public def $declName : String := $(Syntax.mkStrLit s!"{typeDecl}\n{convert}")))
  -- For a header of exported functions (`cTypeDecl` in CStyle.Syntax): the declaration without
  -- the conversions, which need lean.h. It needs the structs its members are declared first.
  let env ← getEnv
  let uses := layout.members.foldl (init := #[]) fun acc m =>
    match layoutTarget? env m.type with
    | some t => if acc.contains t then acc else acc.push t
    | none =>
      -- A header includes `<sys/types.h>` for `ssize_t` (`declareType`).
      if scalarOfName? m.type == some "ssize_t" && !acc.contains ``ssize_t then
        acc.push ``ssize_t
      else acc
  let sub (suffix : Name) := mkIdentFrom name (name.getId ++ suffix)
  cmds := cmds ++ #[
    ← `(@[expose] public def $(sub `cTypeDecl) : String := $(Syntax.mkStrLit typeDecl)),
    ← `(@[expose] public def $(sub `cTypeUses) : String :=
        $(Syntax.mkStrLit (",".intercalate (uses.toList.map toString))))]
  -- Each member's bits set, in C through the member and in Lean on the raw storage: the bytes
  -- must agree. Then all members at once.
  let checks ← layout.members.mapM fun m => do
    let cType := (members.find? (·.1.name == m.name)).map (·.2.trimAscii.toString.splitOn " " |>.head!) |>.getD ""
    let c := if m.isBitField then s!"    s.{m.name} = {cAllOnes m cType};\n"
      else s!"    memset(&s.{m.name}, 0xFF, sizeof s.{m.name});\n"
    `(($(Syntax.mkStrLit m.name), $(Syntax.mkStrLit c), $(numLit m.offset), $(numLit (memberBits m))))
  let checkName := mkIdentFrom name (name.getId ++ `cCheck)
  cmds := cmds.push (← `(public def $checkName : String :=
      cCheckStruct $(Syntax.mkStrLit s!"{kw} {cName}") $zero $bytesOf [$checks,*]))
  return cmds

/-- The `@[simp]` lemmas `S.y_modify_x : (s.modify_x f).y = s.y` for different members `x` and `y`
of the struct `self`. There are n² of them, so they are built as terms and checked by the kernel
alone: elaborating each one took milliseconds, mostly inferring implicit arguments. -/
meta def addDisjointLemmas (self : Name) (gs : Array GMember) (cap : Nat) : TermElabM Unit := do
  let n (suffix : String) : Name := self ++ .mkSimple suffix
  let S := Lean.mkConst self
  let lit (k : Nat) : Expr := mkNatLit k
  let refl := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  -- The member's type and `CValue`, from `S.framed_x : @CValue.Framed α c`.
  let valueOf (g : GMember) : MetaM (Expr × Expr) := do
    let t ← inferType (Lean.mkConst (n s!"framed_{g.m.name}"))
    return (t.appFn!.appArg!, t.appArg!)
  withLocalDeclD `s S fun s => do
    let st := mkApp (Lean.mkConst (n "storage")) s
    let σ ← inferType st
    let inst ← synthInstance (mkApp (Lean.mkConst ``CStorage) σ)
    let lawful ← synthInstance (mkApp2 (Lean.mkConst ``LawfulCStorage) σ inst)
    let hcap ← mkAppM ``And.left #[mkApp (Lean.mkConst (n "wf")) s]
    let bound (g : GMember) (α c : Expr) : Expr :=
      mkAppN (Lean.mkConst ``bnd) #[σ, inst, lawful, α, c, st, lit cap, lit (memberBits g.m), hcap,
        Lean.mkConst (n s!"bits_{g.m.name}"), lit g.m.offset, refl]
    for gx in gs do
      let (αx, cx) ← valueOf gx
      let tx := (← inferType (Lean.mkConst (n gx.m.name))).bindingBody!
      withLocalDeclD `f (← mkArrow tx tx) fun f => do
        let modified := mkApp2 (Lean.mkConst (n s!"modify_{gx.m.name}")) s f
        let v := mkApp f (mkApp (Lean.mkConst (n gx.m.name)) s)
        for gy in gs do
          if gy.m.name == gx.m.name then continue
          let (αy, cy) ← valueOf gy
          let get := Lean.mkConst (n gy.m.name)
          let side := if gx.m.offset + memberBits gx.m ≤ gy.m.offset then ``disj_lt else ``disj_gt
          let disj := mkAppN (Lean.mkConst side) #[αx, αy, cx, cy, lit (memberBits gx.m),
            lit (memberBits gy.m), Lean.mkConst (n s!"bits_{gx.m.name}"),
            Lean.mkConst (n s!"bits_{gy.m.name}"), lit gx.m.offset, lit gy.m.offset, refl]
          let proof := mkAppN (Lean.mkConst ``read_write_disjoint) #[αx, αy, cx, cy,
            Lean.mkConst (n s!"framed_{gx.m.name}"), Lean.mkConst (n s!"framed_{gy.m.name}"), σ, inst, lawful,
            st, lit gx.m.offset, lit gy.m.offset, v, disj, bound gx αx cx, bound gy αy cy]
          let type ← mkForallFVars #[s, f] (← mkEq (mkApp get modified) (mkApp get s))
          let name := n s!"{gy.m.name}_modify_{gx.m.name}"
          addDecl (.thmDecl { name, levelParams := [], type, value := ← mkLambdaFVars #[s, f] proof })
          addSimpTheorem simpExtension name (post := true) (inv := false) .global (eval_prio default)

/-- `f` applied to its arguments up to the last one `args` names. Each named argument is made from
the binder's type; instance arguments are synthesized. Naming every argument keeps the proof terms
below independent of the order of the lemmas' binders. -/
meta def appNamed (f : Name) (args : List (String × (Expr → MetaM Expr))) : MetaM Expr := do
  let mut e := Lean.mkConst f
  let mut ty := (← getConstInfo f).type
  let mut left := args.length
  while left > 0 do
    let .forallE n d b bi := ty
      | throwError "{f} has no binders for the rest of {args.map (·.1)}"
    match args.lookup n.eraseMacroScopes.toString with
    | some mk =>
      left := left - 1
      let a ← mk d
      e := mkApp e a
      ty := b.instantiate1 a
    | none =>
      unless bi.isInstImplicit do throwError "{f}: no argument for {n}"
      let a ← synthInstance d
      e := mkApp e a
      ty := b.instantiate1 a
  return e

/-- An argument that is `e`. -/
meta def ex (e : Expr) : Expr → MetaM Expr := fun _ => pure e

/-- `Or.inl rfl` or `Or.inr rfl` for an `Or` of two `Nat.ble` facts. -/
meta def orRfl (left : Bool) : Expr → MetaM Expr := fun ty => do
  let some (a, b) := ty.app2? ``Or | throwError "not an Or: {ty}"
  let refl := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  return if left then mkApp3 (Lean.mkConst ``Or.inl) a b refl
    else mkApp3 (Lean.mkConst ``Or.inr) a b refl

/-- `S.y_modifyElem_x : (s.modifyElem_x i f).y = s.y` for each array member `x` and other member
`y`: n² of them in a struct of arrays, so built as terms like `addDisjointLemmas`. Each passes the
write in `modifyElem_x`'s definition to `get_dite_self`. -/
meta def addElemDisjointLemmas (self : Name) (gs : Array GMember) (cap : Nat) :
    TermElabM Unit := do
  let n (suffix : String) : Name := self ++ .mkSimple suffix
  let lit (k : Nat) : Expr := mkNatLit k
  let refl := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  withLocalDeclD `s (Lean.mkConst self) fun s => do
    let st := mkApp (Lean.mkConst (n "storage")) s
    let σ ← inferType st
    let hcap ← mkAppM ``And.left #[mkApp (Lean.mkConst (n "wf")) s]
    for gx in gs do
      let some k := gx.m.count | continue
      let x := gx.m.name
      let ebits := Lean.mkConst (n s!"ebits_{x}")
      let lhs := (← inferType ebits).appFn!.appArg!
      let (elemTy, cElem) := (lhs.appFn!.appArg!, lhs.appArg!)
      let hc ← mkAppOptM ``FramedCValue.framed #[elemTy, cElem, none]
      withLocalDeclD `i (Lean.mkConst ``Nat) fun i => do
      withLocalDeclD `f (← mkArrow elemTy elemTy) fun f => do
        let modified := mkApp3 (Lean.mkConst (n s!"modifyElem_{x}")) s i f
        let some body ← unfoldDefinition? modified | throwError "cannot unfold {modified}"
        let body := body.headBeta
        unless body.isAppOfArity ``dite 5 do throwError "`{modified}` is not a `dite`: {body}"
        let (p, dec, t) := (body.getArg! 1, body.getArg! 2, body.getArg! 3)
        for gy in gs do
          if gy.m.name == x then continue
          let framedY := Lean.mkConst (n s!"framed_{gy.m.name}")
          let fy ← inferType framedY
          let get := Lean.mkConst (n gy.m.name)
          let β := (← inferType get).bindingBody!
          let left := gx.m.offset + k * gx.m.bits ≤ gy.m.offset
          let branch ← withLocalDeclD `hi p fun hi => do
            -- `⟨c.write st (o + i * w) v, _⟩`: the value written is the last argument.
            let v := ((mkApp t hi).headBeta.getArg! 0).appArg!
            let proof ← appNamed ``read_writeElem_known [("α", ex elemTy), ("β", ex fy.appFn!.appArg!),
              ("c", ex cElem), ("d", ex fy.appArg!), ("hc", ex hc), ("hd", ex framedY), ("σ", ex σ),
              ("st", ex st), ("cap", ex (lit cap)), ("wc", ex (lit gx.m.bits)),
              ("wd", ex (lit (memberBits gy.m))), ("hcap", ex hcap), ("hwc", ex ebits),
              ("hwd", ex (Lean.mkConst (n s!"bits_{gy.m.name}"))), ("o", ex (lit gx.m.offset)),
              ("o'", ex (lit gy.m.offset)), ("n", ex (lit k)), ("i", ex i), ("hi", ex hi),
              ("hdisj", orRfl left), ("hb", ex refl), ("h'", ex refl), ("v", ex v)]
            mkLambdaFVars #[hi] proof
          let proof ← appNamed ``get_dite_self [("S", ex (Lean.mkConst self)), ("β", ex β),
            ("get", ex get), ("s", ex s), ("p", ex p), ("dec", ex dec), ("t", ex t),
            ("h", ex branch)]
          let type ← mkForallFVars #[s, i, f] (← mkEq (mkApp get modified) (mkApp get s))
          let name := n s!"{gy.m.name}_modifyElem_{x}"
          addDecl (.thmDecl { name, levelParams := [], type,
                              value := ← mkLambdaFVars #[s, i, f] proof })
          addSimpTheorem simpExtension name (post := true) (inv := false) .global (eval_prio default)

/-- The conjuncts of `wf` (a struct's `WF`, a `fun st => a ∧ b ∧ ...` of `parts` conjuncts)
applied to `st`: `(a, b)` for each `a ∧ b`, and the last conjunct. -/
meta def wfConjs (wf st : Expr) (parts : Nat) : Array (Expr × Expr) × Expr := Id.run do
  let mut t := wf.beta #[st]
  let mut out := #[]
  for _ in [0:parts - 1] do
    out := out.push (t.appFn!.appArg!, t.appArg!)
    t := t.appArg!
  return (out, t)

/-- Proofs of the conjuncts of `wf st` from `h : wf st`. -/
meta def wfHyps (wf st h : Expr) (parts : Nat) : Array Expr := Id.run do
  let (pairs, _) := wfConjs wf st parts
  let mut out := #[]
  let mut rest := h
  for (a, b) in pairs do
    out := out.push (mkApp3 (Lean.mkConst ``And.left) a b rest)
    rest := mkApp3 (Lean.mkConst ``And.right) a b rest
  return out.push rest

/-- The disjuncts of `S.InMember j` (`a ∨ b ∨ ...`, one per member): `(a, rest)` for each `a ∨
rest`, and the last. -/
meta def inMemberDisjuncts (inMemberJ : Expr) : MetaM (Array (Expr × Expr) × Expr) := do
  let some unfolded ← unfoldDefinition? inMemberJ | throwError "cannot unfold {inMemberJ}"
  let mut t := unfolded.headBeta
  let mut out := #[]
  while true do
    let some (a, b) := t.app2? ``Or | break
    out := out.push (a, b)
    t := b
  return (out, t)

/-- A member's `CValue` terms, read off the lemmas `memberFacts` declared. -/
structure MInfo where
  g : GMember
  /-- The member's type, its `CValue`, and `S.framed_x`, `S.bits_x`, `S.stable_x`. -/
  α : Expr
  c : Expr
  framed : Expr
  bits : Expr
  stable : Expr
  /-- For an array: the element's type, `CValue`, `Framed` proof and `S.ebits_x`. -/
  elem : Option (Expr × Expr × Expr × Expr)

/-- A write into a struct's storage, for proving that it keeps other members canonical. -/
structure EWriter where
  β : Expr
  d : Expr
  framed : Expr
  bits : Expr
  /-- Its bit width, and where it writes. -/
  w : Nat
  o : Expr
  /-- The bits it may touch: its whole member. -/
  start : Nat
  width : Nat
  /-- For element `i` (`hi : i < n`) of an array: `i`, `hi` and `n`. -/
  elem : Option (Expr × Expr × Nat) := none

/-- The `@[simp]` lemmas that setting a member changes it as written, `S.x_modify_x`, and that an
array member keeps its length, `S.xs_size`; built as terms like `addDisjointLemmas`. -/
meta def addSelfLemmas (self : Name) (gs : Array GMember) (cap : Nat) : TermElabM Unit := do
  let n (suffix : String) : Name := self ++ .mkSimple suffix
  let lit (k : Nat) : Expr := mkNatLit k
  let refl := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let simpThm (name : Name) (type value : Expr) : TermElabM Unit := do
    addDecl (.thmDecl { name, levelParams := [], type, value })
    addSimpTheorem simpExtension name (post := true) (inv := false) .global (eval_prio default)
  withLocalDeclD `s (Lean.mkConst self) fun s => do
    let st := mkApp (Lean.mkConst (n "storage")) s
    let σ ← inferType st
    let hcap ← mkAppM ``And.left #[mkApp (Lean.mkConst (n "wf")) s]
    for g in gs do
      let x := g.m.name
      let get := Lean.mkConst (n x)
      let ft ← inferType (Lean.mkConst (n s!"framed_{x}"))
      let (α, c) := (ft.appFn!.appArg!, ft.appArg!)
      let off := lit g.m.offset
      let bound ← appNamed ``bnd [("σ", ex σ), ("α", ex α), ("c", ex c), ("st", ex st),
        ("cap", ex (lit cap)), ("w", ex (lit (memberBits g.m))), ("hcap", ex hcap),
        ("hw", ex (Lean.mkConst (n s!"bits_{x}"))), ("o", ex off), ("h", ex refl)]
      withLocalDeclD `f (← mkArrow α α) fun f => do
        let modified := mkApp get (mkApp2 (Lean.mkConst (n s!"modify_{x}")) s f)
        let v := mkApp f (mkApp get s)
        if g.m.isBitField then
          let toBits ← mkAppOptM ``CBitField.toBits #[α, none]
          let ofBits ← mkAppOptM ``CBitField.ofBits #[α, none]
          let wUInt ← mkAppM ``Nat.toUInt64 #[lit g.m.bits]
          let proof ← appNamed ``bitsValue_read_write [("α", ex α), ("w", ex (lit g.m.bits)),
            ("enc", ex toBits), ("dec", ex (mkApp ofBits wUInt)),
            ("h0", ex (mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (lit 1) (lit g.m.bits) refl)),
            ("h", ex (mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (lit g.m.bits) (lit 64) refl)),
            ("σ", ex σ), ("st", ex st), ("o", ex off), ("v", ex v), ("hb", ex bound)]
          let some (_, _, rhs) := (← instantiateMVars (← inferType proof)).eq? | throwError "not an Eq"
          simpThm (n s!"{x}_modify_{x}") (← mkForallFVars #[s, f] (← mkEq modified rhs))
            (← mkLambdaFVars #[s, f] proof)
        else if let some k := g.m.count then
          let ebits := Lean.mkConst (n s!"ebits_{x}")
          let lhs := (← inferType ebits).appFn!.appArg!
          let (elemTy, ev) := (lhs.appFn!.appArg!, lhs.appArg!)
          withLocalDeclD `h (← mkEq (← mkAppM ``Array.size #[v]) (lit k)) fun h => do
            let arrBound ← appNamed ``arr_bnd [("σ", ex σ), ("α", ex elemTy), ("c", ex ev),
              ("st", ex st), ("cap", ex (lit cap)), ("w", ex (lit g.m.bits)), ("hcap", ex hcap),
              ("hw", ex ebits), ("o", ex off), ("n", ex (lit k)), ("h", ex refl)]
            let proof ← appNamed ``arrayValue_read_write [("α", ex elemTy), ("c", ex ev),
              ("hc", ex (← mkAppOptM ``FramedCValue.framed #[elemTy, ev, none])),
              ("hrt", ex (← mkAppOptM ``LawfulCValue.roundTrip #[elemTy, ev, none])),
              ("n", ex (lit k)), ("σ", ex σ), ("st", ex st), ("o", ex off), ("xs", ex v),
              ("hxs", ex h), ("hb", ex arrBound)]
            simpThm (n s!"{x}_modify_{x}") (← mkForallFVars #[s, f, h] (← mkEq modified v))
              (← mkLambdaFVars #[s, f, h] proof)
        else
          let roundTrip ← mkAppOptM ``LawfulCValue.roundTrip #[α, c, none]
          let inst ← synthInstance (mkApp (Lean.mkConst ``CStorage) σ)
          let lawful ← synthInstance (mkApp2 (Lean.mkConst ``LawfulCStorage) σ inst)
          let proof := mkAppN roundTrip #[σ, inst, lawful, st, off, v, bound]
          simpThm (n s!"{x}_modify_{x}") (← mkForallFVars #[s, f] (← mkEq modified v))
            (← mkLambdaFVars #[s, f] proof)
      if let some k := g.m.count then
        let ebits := Lean.mkConst (n s!"ebits_{x}")
        let lhs := (← inferType ebits).appFn!.appArg!
        let (elemTy, ev) := (lhs.appFn!.appArg!, lhs.appArg!)
        let proof ← appNamed ``arrayValue_size [("α", ex elemTy), ("c", ex ev), ("n", ex (lit k)),
          ("σ", ex σ), ("st", ex st), ("o", ex off)]
        simpThm (n s!"{x}_size") (← mkForallFVars #[s] (← mkEq (← mkAppM ``Array.size #[mkApp get s]) (lit k)))
          (← mkLambdaFVars #[s] proof)

/-- The facts about each member that the generated proofs share: `S.bits_x`, `S.framed_x`, for an
array `S.ebits_x`, for a covered member `S.stable_x`, and for one canonical whatever its bits
`S.canon_x`. Built as terms, without `decide`: there are several per member. -/
meta def addMemberFacts (self : Name) (gs : Array GMember) (storage : Term) (cap : Nat) :
    TermElabM Unit := do
  let n (suffix : String) : Name := self ++ .mkSimple suffix
  let lit (k : Nat) : Expr := mkNatLit k
  let refl := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let thm (name : String) (type value : Expr) : TermElabM Unit :=
    addDecl (.thmDecl { name := n name, levelParams := [], type, value })
  let σ ← elabType storage
  for g in gs do
    let x := g.m.name
    let elemTy ← elabType (← typeTerm g.m.type)
    let cElem ← synthInstance (mkApp (Lean.mkConst ``CValue) elemTy)
    let w := memberBits g.m
    let (α, c) ← match g.m.count with
      | some k => pure (mkApp (Lean.mkConst ``Array [0]) elemTy,
          ← mkAppOptM ``arrayValue #[elemTy, none, cElem, lit k])
      | none =>
        if g.m.isBitField then pure (elemTy, ← mkAppOptM ``scalarValue #[elemTy, none, lit g.m.bits])
        else pure (elemTy, cElem)
    let bitsOf (α c : Expr) (k : Nat) : MetaM Expr := do
      mkEq (← mkAppOptM ``CValue.bits #[α, c]) (lit k)
    thm s!"bits_{x}" (← bitsOf α c w) (← mkEqRefl (lit w))
    let framedElem ← mkAppOptM ``FramedCValue.framed #[elemTy, cElem, none]
    let framed ← match g.m.count with
      | some k => appNamed ``arrayValue_framed' [("α", ex elemTy), ("c", ex cElem),
          ("hc", ex framedElem), ("n", ex (lit k)), ("hn", ex refl)]
      | none =>
        if g.m.isBitField then appNamed ``scalarValue_framed' [("α", ex elemTy),
          ("w", ex (lit g.m.bits)), ("h0", ex refl), ("h64", ex refl)]
        else pure framedElem
    thm s!"framed_{x}" (← mkAppOptM ``CValue.Framed #[α, c]) framed
    if g.m.count.isSome then
      thm s!"ebits_{x}" (← bitsOf elemTy cElem g.m.bits) (← mkEqRefl (lit g.m.bits))
    -- Stability and canonicity are about one element of an array.
    let (sα, sc) := if g.m.count.isSome then (elemTy, cElem) else (α, c)
    let stable ← if g.m.isBitField then
        appNamed ``scalarValue_stable' [("α", ex elemTy), ("w", ex (lit g.m.bits)), ("h0", ex refl),
          ("hw", ex refl), ("h64", ex refl)]
      else do
        appNamed ``stable_of_roundTrip [("α", ex sα), ("c", ex sc),
          ("h", ex (← mkAppOptM ``LawfulCValue.roundTrip #[sα, sc, none]))]
    thm s!"stable_{x}" (← mkAppOptM ``CValue.Stable #[sα, sc]) stable
    unless g.always do continue
    let always ← if g.m.isBitField then
        appNamed ``scalarValue_alwaysCanon' [("α", ex elemTy), ("w", ex (lit g.m.bits)),
          ("h0", ex refl), ("hw", ex refl), ("h64", ex refl)]
      else mkAppOptM ``AlwaysCanonCValue.always #[sα, sc, none]
    let value ← withLocalDeclD `st σ fun st => do
      withLocalDeclD `hcap (← mkEq (← mkAppOptM ``capacity #[σ, none, none, st]) (lit cap)) fun hcap => do
        let p ← match g.m.count with
          | some k => appNamed ``canon_known_elem [("σ", ex σ), ("α", ex sα), ("c", ex sc),
              ("h", ex always), ("st", ex st), ("cap", ex (lit cap)), ("w", ex (lit g.m.bits)),
              ("hcap", ex hcap), ("hw", ex (Lean.mkConst (n s!"ebits_{x}"))),
              ("o", ex (lit g.m.offset)), ("n", ex (lit k)), ("hb", ex refl)]
          | none => appNamed ``canon_known [("σ", ex σ), ("α", ex sα), ("c", ex sc), ("h", ex always),
              ("st", ex st), ("cap", ex (lit cap)), ("w", ex (lit w)), ("hcap", ex hcap),
              ("hw", ex (Lean.mkConst (n s!"bits_{x}"))), ("o", ex (lit g.m.offset)), ("hb", ex refl)]
        mkLambdaFVars #[st, hcap] p
    thm s!"canon_{x}" (← instantiateMVars (← inferType value)) value

/-- `S.wf_set_x : WF st → WF (write st off v)` and `S.wf_setElem_x` for each member, built as terms
for the kernel: elaborating them took most of a struct's time. -/
meta def addWfSets (self : Name) (gs : Array GMember) (cap : Nat) : TermElabM Unit := do
  let n (suffix : String) : Name := self ++ .mkSimple suffix
  let cst (suffix : String) : Expr := Lean.mkConst (n suffix)
  let lit (k : Nat) : Expr := mkNatLit k
  let refl := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let σ := (← inferType (Lean.mkConst (n "storage"))).bindingBody!
  let inst ← synthInstance (mkApp (Lean.mkConst ``CStorage) σ)
  let wf := cst "WF"
  let wfVal := (← getConstInfo (n "WF")).value!
  let inMember := cst "InMember"
  let cgs := gs.zipIdx.filter (·.1.hasConj)
  let parts := 2 + cgs.size
  let infos ← gs.mapM fun g => do
    let framed := cst s!"framed_{g.m.name}"
    let ft ← inferType framed
    let elem ← if g.m.count.isSome then do
        let ebits := cst s!"ebits_{g.m.name}"
        let lhs := (← inferType ebits).appFn!.appArg!
        let (elemTy, ev) := (lhs.appFn!.appArg!, lhs.appArg!)
        let ef ← mkAppOptM ``FramedCValue.framed #[elemTy, ev, none]
        pure (some (elemTy, ev, ef, ebits))
      else pure none
    return {
      g, α := ft.appFn!.appArg!, c := ft.appArg!, framed, bits := cst s!"bits_{g.m.name}",
      stable := cst s!"stable_{g.m.name}", elem : MInfo }
  let infoAt (i : Nat) : MetaM MInfo := do
    let some mi := infos[i]? | throwError "no member {i}"
    return mi
  let andIntro (st : Expr) (proofs : Array Expr) : Expr :=
    let (pairs, _) := wfConjs wfVal st parts
    pairs.zipIdx.foldr (init := proofs.back!) fun ((a, b), i) acc =>
      mkApp4 (Lean.mkConst ``And.intro) a b proofs[i]! acc
  let hyps (st h : Expr) : Array Expr := wfHyps wfVal st h parts
  -- `hP`: bits in `[o, o + w)` lie in member `k`, the `k`th disjunct of `S.InMember`.
  let inThis (k : Nat) : Expr → MetaM Expr := fun ty => forallTelescope ty fun xs body => do
    let some unfolded ← unfoldDefinition? body | throwError "cannot unfold {body}"
    let mut t := unfolded.headBeta
    let mut outer := #[]
    for _ in [0:k] do
      let some (a, b) := t.app2? ``Or | throwError "not an Or: {t}"
      outer := outer.push (a, b)
      t := b
    let mut p ← if k + 1 < gs.size then do
        let some (a, b) := t.app2? ``Or | throwError "not an Or: {t}"
        let some (l, r) := a.app2? ``And | throwError "not an And: {a}"
        pure (mkApp3 (Lean.mkConst ``Or.inl) a b (mkApp4 (Lean.mkConst ``And.intro) l r xs[1]! xs[2]!))
      else do
        let some (l, r) := t.app2? ``And | throwError "not an And: {t}"
        pure (mkApp4 (Lean.mkConst ``And.intro) l r xs[1]! xs[2]!)
    for (a, b) in outer.reverse do
      p := mkApp3 (Lean.mkConst ``Or.inr) a b p
    mkLambdaFVars xs p
  let bound (mi : MInfo) (st hcap : Expr) : MetaM Expr :=
    appNamed ``bnd [("σ", ex σ), ("α", ex mi.α), ("c", ex mi.c), ("st", ex st), ("cap", ex (lit cap)),
      ("w", ex (lit (memberBits mi.g.m))), ("hcap", ex hcap), ("hw", ex mi.bits),
      ("o", ex (lit mi.g.m.offset)), ("h", ex refl)]
  let elemBound (elemTy ev ebits : Expr) (off eb count : Nat) (e he st hcap : Expr) : MetaM Expr :=
    appNamed ``elem_bnd [("σ", ex σ), ("α", ex elemTy), ("c", ex ev), ("st", ex st),
      ("cap", ex (lit cap)), ("w", ex (lit eb)), ("hcap", ex hcap), ("hw", ex ebits),
      ("o", ex (lit off)), ("n", ex (lit count)), ("e", ex e), ("he", ex he), ("h", ex refl)]
  let elemOffset (off eb : Nat) (e : Expr) : MetaM Expr := do mkAdd (lit off) (← mkMul e (lit eb))
  -- Member `mi`, canonical by `h`, stays canonical after the write `w`.
  let keep (mi : MInfo) (h : Expr) (w : EWriter) (st hcap v : Expr) : MetaM Expr := do
    let g := mi.g
    let left := g.m.offset + memberBits g.m ≤ w.start
    let writerBound ← match w.elem with
      | none => appNamed ``bnd [("σ", ex σ), ("α", ex w.β), ("c", ex w.d), ("st", ex st),
          ("cap", ex (lit cap)), ("w", ex (lit w.w)), ("hcap", ex hcap), ("hw", ex w.bits),
          ("o", ex w.o), ("h", ex refl)]
      | some (i, hi, count) => elemBound w.β w.d w.bits w.start w.w count i hi st hcap
    let base := [("σ", ex σ), ("β", ex w.β), ("d", ex w.d), ("hd", ex w.framed), ("st", ex st),
      ("o'", ex w.o), ("v", ex v), ("hb'", ex writerBound)]
    match mi.elem with
    | none =>
      let disj ← match w.elem with
        | none =>
          if left then appNamed ``disj_lt [("α", ex mi.α), ("β", ex w.β), ("c", ex mi.c),
              ("d", ex w.d), ("wc", ex (lit (memberBits g.m))), ("wd", ex (lit w.w)),
              ("hwc", ex mi.bits), ("_hwd", ex w.bits), ("o", ex (lit g.m.offset)), ("o'", ex w.o),
              ("h", ex refl)]
          else appNamed ``disj_gt [("α", ex mi.α), ("β", ex w.β), ("c", ex mi.c), ("d", ex w.d),
              ("wc", ex (lit (memberBits g.m))), ("wd", ex (lit w.w)), ("_hwc", ex mi.bits),
              ("hwd", ex w.bits), ("o", ex (lit g.m.offset)), ("o'", ex w.o), ("h", ex refl)]
        | some (i, hi, count) =>
          appNamed ``disj_elem [("α", ex mi.α), ("β", ex w.β), ("c", ex mi.c), ("d", ex w.d),
            ("wc", ex (lit (memberBits g.m))), ("wd", ex (lit w.w)), ("hwc", ex mi.bits),
            ("hwd", ex w.bits), ("o", ex (lit g.m.offset)), ("o'", ex (lit w.start)),
            ("m", ex (lit count)), ("i", ex i), ("hi", ex hi), ("h", orRfl left)]
      appNamed ``canon_write_disjoint (base ++ [("α", ex mi.α), ("c", ex mi.c),
        ("hc", ex mi.framed), ("o", ex (lit g.m.offset)), ("h", ex h), ("hdisj", ex disj),
        ("hb", ex (← bound mi st hcap))])
    | some (elemTy, ev, ef, ebits) =>
      let count := g.m.count.getD 0
      withLocalDeclD `e (Lean.mkConst ``Nat) fun e => do
      withLocalDeclD `he (← mkLt e (lit count)) fun he => do
        let disj ← match w.elem with
          | none => appNamed ``elem_disj [("α", ex elemTy), ("β", ex w.β), ("c", ex ev),
              ("d", ex w.d), ("wc", ex (lit g.m.bits)), ("wd", ex (lit w.w)), ("hwc", ex ebits),
              ("hwd", ex w.bits), ("o", ex (lit g.m.offset)), ("o'", ex w.o), ("n", ex (lit count)),
              ("e", ex e), ("he", ex he), ("h", orRfl left)]
          | some (i, hi, wcount) => appNamed ``elem_disj_elem [("α", ex elemTy), ("β", ex w.β),
              ("c", ex ev), ("d", ex w.d), ("wc", ex (lit g.m.bits)), ("wd", ex (lit w.w)),
              ("hwc", ex ebits), ("hwd", ex w.bits), ("o", ex (lit g.m.offset)),
              ("o'", ex (lit w.start)), ("n", ex (lit count)), ("m", ex (lit wcount)), ("e", ex e),
              ("i", ex i), ("he", ex he), ("hi", ex hi), ("h", orRfl left)]
        let p ← appNamed ``canon_write_disjoint (base ++ [("α", ex elemTy), ("c", ex ev),
          ("hc", ex ef), ("o", ex (← elemOffset g.m.offset g.m.bits e)), ("h", ex (mkApp2 h e he)),
          ("hdisj", ex disj),
          ("hb", ex (← elemBound elemTy ev ebits g.m.offset g.m.bits count e he st hcap))])
        mkLambdaFVars #[e, he] p
  for (mi, i) in infos.zipIdx do
    let g := mi.g
    -- Writing the whole member.
    withLocalDeclD `st σ fun st => withLocalDeclD `h (mkApp wf st) fun h => do
    withLocalDeclD `v mi.α fun v => do
      let hs := hyps st h
      let (hcap, hpad) := (hs[0]!, hs[1]!)
      let written := mkAppN (Lean.mkConst ``CValue.write) #[mi.α, mi.c, σ, inst, st, lit g.m.offset, v]
      let capProof ← mkEqTrans (← appNamed ``CValue.Framed.capacity_write [("α", ex mi.α),
        ("c", ex mi.c), ("self", ex mi.framed), ("σ", ex σ), ("st", ex st),
        ("o", ex (lit g.m.offset)), ("v", ex v)]) hcap
      let padProof ← appNamed ``pad_write [("σ", ex σ), ("α", ex mi.α), ("c", ex mi.c),
        ("hc", ex mi.framed), ("st", ex st), ("cap", ex (lit cap)), ("o", ex (lit g.m.offset)),
        ("w", ex (lit (memberBits g.m))), ("P", ex inMember), ("hcap", ex hcap), ("hw", ex mi.bits),
        ("hb", ex refl), ("hP", inThis i), ("hpad", ex hpad), ("v", ex v)]
      let writer : EWriter := {
        β := mi.α, d := mi.c, framed := mi.framed, bits := mi.bits,
        w := memberBits g.m, o := lit g.m.offset, start := g.m.offset, width := memberBits g.m }
      let mut proofs := #[capProof, padProof]
      for ((_, i'), k) in cgs.zipIdx do
        let h' := hs[2 + k]!
        proofs := proofs.push <| ← if i' == i then
            match mi.elem with
            | none => appNamed ``canon_write [("σ", ex σ), ("α", ex mi.α), ("c", ex mi.c),
                ("hc", ex mi.framed), ("hs", ex mi.stable), ("st", ex st),
                ("o", ex (lit g.m.offset)), ("v", ex v), ("hb", ex (← bound mi st hcap))]
            | some (elemTy, ev, ef, ebits) =>
              withLocalDeclD `e (Lean.mkConst ``Nat) fun e => do
              withLocalDeclD `he (← mkLt e (lit (g.m.count.getD 0))) fun he => do
                let arrBound ← appNamed ``arr_bnd [("σ", ex σ), ("α", ex elemTy), ("c", ex ev),
                  ("st", ex st), ("cap", ex (lit cap)), ("w", ex (lit g.m.bits)), ("hcap", ex hcap),
                  ("hw", ex ebits), ("o", ex (lit g.m.offset)), ("n", ex (lit (g.m.count.getD 0))),
                  ("h", ex refl)]
                mkLambdaFVars #[e, he] (← appNamed ``array_write_canon [("α", ex elemTy),
                  ("σ", ex σ), ("c", ex ev), ("hc", ex ef), ("hs", ex mi.stable),
                  ("n", ex (lit (g.m.count.getD 0))), ("st", ex st), ("o", ex (lit g.m.offset)),
                  ("xs", ex v), ("hb", ex arrBound), ("e", ex e), ("he", ex he)])
          else keep (← infoAt i') h' writer st hcap v
      let type ← mkForallFVars #[st, h, v] (mkApp wf written)
      let value ← mkLambdaFVars #[st, h, v] (andIntro written proofs)
      addDecl (.thmDecl { name := n s!"wf_set_{g.m.name}", levelParams := [], type, value })
    -- Writing one element of an array member.
    if let (some count, some (elemTy, ev, ef, ebits)) := (g.m.count, mi.elem) then
      withLocalDeclD `st σ fun st => withLocalDeclD `h (mkApp wf st) fun h => do
      withLocalDeclD `i (Lean.mkConst ``Nat) fun iE => do
      withLocalDeclD `hi (← mkLt iE (lit count)) fun hi => do
      withLocalDeclD `v elemTy fun v => do
        let hs := hyps st h
        let (hcap, hpad) := (hs[0]!, hs[1]!)
        let eo ← elemOffset g.m.offset g.m.bits iE
        let written := mkAppN (Lean.mkConst ``CValue.write) #[elemTy, ev, σ, inst, st, eo, v]
        let capProof ← mkEqTrans (← appNamed ``CValue.Framed.capacity_write [("α", ex elemTy),
          ("c", ex ev), ("self", ex ef), ("σ", ex σ), ("st", ex st), ("o", ex eo), ("v", ex v)]) hcap
        let padProof ← appNamed ``pad_write_elem [("σ", ex σ), ("α", ex elemTy), ("c", ex ev),
          ("hc", ex ef), ("st", ex st), ("cap", ex (lit cap)), ("o", ex (lit g.m.offset)),
          ("w", ex (lit g.m.bits)), ("n", ex (lit count)), ("i", ex iE), ("P", ex inMember),
          ("hcap", ex hcap), ("hw", ex ebits), ("hi", ex hi), ("hb", ex refl), ("hP", inThis i),
          ("hpad", ex hpad), ("v", ex v)]
        let writer : EWriter := {
          β := elemTy, d := ev, framed := ef, bits := ebits, w := g.m.bits,
          o := eo, start := g.m.offset, width := memberBits g.m, elem := some (iE, hi, count) }
        let mut proofs := #[capProof, padProof]
        for ((_, i'), k) in cgs.zipIdx do
          let h' := hs[2 + k]!
          proofs := proofs.push <| ← if i' == i then
              appNamed ``canon_write_elem [("σ", ex σ), ("α", ex elemTy), ("c", ex ev),
                ("hc", ex ef), ("hs", ex mi.stable), ("st", ex st), ("cap", ex (lit cap)),
                ("w", ex (lit g.m.bits)), ("hcap", ex hcap), ("hw", ex ebits),
                ("o", ex (lit g.m.offset)), ("n", ex (lit count)), ("hb", ex refl), ("h", ex h'),
                ("i", ex iE), ("hi", ex hi), ("v", ex v)]
            else keep (← infoAt i') h' writer st hcap v
        let type ← mkForallFVars #[st, h, iE, hi, v] (mkApp wf written)
        let value ← mkLambdaFVars #[st, h, iE, hi, v] (andIntro written proofs)
        addDecl (.thmDecl { name := n s!"wf_setElem_{g.m.name}", levelParams := [], type, value })

/-- `S.storage_ext`: well-formed storages whose members read the same are equal. Bit `j` lies in
some member, whose canonical bits agree, or is padding, zero in both. Built as a term. -/
meta def addStorageExt (self : Name) (gs : Array GMember) (cap : Nat) : TermElabM Unit := do
  let n (suffix : String) : Name := self ++ .mkSimple suffix
  let lit (k : Nat) : Expr := mkNatLit k
  let refl := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let σ := (← inferType (Lean.mkConst (n "storage"))).bindingBody!
  let inst ← synthInstance (mkApp (Lean.mkConst ``CStorage) σ)
  let wf := Lean.mkConst (n "WF")
  let wfVal := (← getConstInfo (n "WF")).value!
  let cgs := gs.zipIdx.filter (·.1.hasConj)
  let parts := 2 + cgs.size
  -- Each member's type, `CValue`, and for an array the element's.
  let values ← gs.mapM fun g => do
    let ft ← inferType (Lean.mkConst (n s!"framed_{g.m.name}"))
    let elem ← if g.m.count.isSome then do
        let lhs := (← inferType (Lean.mkConst (n s!"ebits_{g.m.name}"))).appFn!.appArg!
        pure (some (lhs.appFn!.appArg!, lhs.appArg!))
      else pure none
    return (ft.appFn!.appArg!, ft.appArg!, elem)
  withLocalDeclD `st σ fun st => withLocalDeclD `st' σ fun st' => do
  withLocalDeclD `h (mkApp wf st) fun h => withLocalDeclD `h' (mkApp wf st') fun h' => do
    let read (α c s : Expr) (o : Nat) := mkAppN (Lean.mkConst ``CValue.read) #[α, c, σ, inst, s, lit o]
    let eqTypes ← gs.zipIdx.mapM fun (g, i) => do
      let (α, c, _) := values[i]!
      mkEq (read α c st g.m.offset) (read α c st' g.m.offset)
    withLocalDeclsDND (eqTypes.mapIdx fun i t => (Name.mkSimple s!"e{i}", t)) fun es => do
      let hs := wfHyps wfVal st h parts
      let hs' := wfHyps wfVal st' h' parts
      let (hcap, hpad, hcap', hpad') := (hs[0]!, hs[1]!, hs'[0]!, hs'[1]!)
      -- That member `i` is canonical in `s`: from the invariant, or whatever its bits.
      let canon (g : GMember) (i : Nat) (s hcap : Expr) (hs : Array Expr) : Expr :=
        match cgs.findIdx? (·.2 == i) with
        | some k => hs[2 + k]!
        | none => mkApp2 (Lean.mkConst (n s!"canon_{g.m.name}")) s hcap
      let body ← withLocalDeclD `j (Lean.mkConst ``Nat) fun j => do
        withLocalDeclD `hj (← mkLt j (← mkAppOptM ``capacity #[σ, inst, none, st])) fun hj => do
          let hjCap ← mkAppM ``Nat.lt_of_lt_of_eq #[hj, hcap]
          let inMemberJ := mkApp (Lean.mkConst (n "InMember")) j
          let (disjuncts, lastDisjunct) ← inMemberDisjuncts inMemberJ
          let memberProof (g : GMember) (i : Nat) (hm : Expr) : MetaM Expr := do
            let (α, c, elem) := values[i]!
            let common := [("σ", ex σ), ("st", ex st), ("st'", ex st'), ("cap", ex (lit cap)),
              ("o", ex (lit g.m.offset)), ("hcap", ex hcap), ("hcap'", ex hcap'), ("hb", ex refl),
              ("h", ex (canon g i st hcap hs)), ("h'", ex (canon g i st' hcap' hs')), ("hv", ex es[i]!),
              ("j", ex j), ("hj", ex hm)]
            match g.m.count, elem with
            | some k, some (elemTy, ev) =>
              appNamed ``bits_eq_known_elem (common ++ [("α", ex elemTy), ("c", ex ev),
                ("hc", ex (← mkAppOptM ``FramedCValue.framed #[elemTy, ev, none])),
                ("w", ex (lit g.m.bits)), ("n", ex (lit k)),
                ("hw", ex (Lean.mkConst (n s!"ebits_{g.m.name}")))])
            | _, _ =>
              appNamed ``bits_eq_known (common ++ [("α", ex α), ("c", ex c),
                ("hc", ex (Lean.mkConst (n s!"framed_{g.m.name}"))), ("w", ex (lit (memberBits g.m))),
                ("hw", ex (Lean.mkConst (n s!"bits_{g.m.name}")))])
          let goal ← mkEq (← mkAppOptM ``CStorage.readBits #[σ, inst, st, j, lit 1])
            (← mkAppOptM ``CStorage.readBits #[σ, inst, st', j, lit 1])
          -- Peel the disjuncts: member 0, else member 1, ...
          let some lastMember := gs.back? | throwError "a struct needs a member"
          let mut inMember ← withLocalDeclD `hm lastDisjunct fun hm => do
            mkLambdaFVars #[hm] (← memberProof lastMember (gs.size - 1) hm)
          for (((a, b), i), g) in disjuncts.zipIdx.reverse.zip gs.pop.reverse do
            let rest := inMember
            inMember ← withLocalDeclD `hm (mkApp2 (Lean.mkConst ``Or) a b) fun hm => do
              let left ← withLocalDeclD `ha a fun ha => do mkLambdaFVars #[ha] (← memberProof g i ha)
              mkLambdaFVars #[hm] (mkApp6 (Lean.mkConst ``Or.elim) a b goal hm left rest)
          let notIn ← mkAppM ``Not #[inMemberJ]
          let padding ← withLocalDeclD `hm notIn fun hm => do
            let p := mkApp3 hpad j hjCap hm
            let p' := mkApp3 hpad' j hjCap hm
            mkLambdaFVars #[hm] (← mkEqTrans p (← mkEqSymm p'))
          let em := mkApp (Lean.mkConst ``Classical.em) inMemberJ
          mkLambdaFVars #[j, hj] (mkApp6 (Lean.mkConst ``Or.elim) inMemberJ notIn goal em inMember padding)
      let capEq ← mkEqTrans hcap (← mkEqSymm hcap')
      let proof ← appNamed ``storage_eq [("σ", ex σ), ("st", ex st), ("st'", ex st'),
        ("hcap", ex capEq), ("h", ex body)]
      let xs := #[st, st', h, h'] ++ es
      let type ← mkForallFVars xs (← mkEq st st')
      let value ← mkLambdaFVars xs proof
      addDecl (.thmDecl { name := n "storage_ext", levelParams := [], type, value })

/-- `S.above_not_inMember : ∀ j, b ≤ j → ¬ S.InMember j`: the bits of a struct of up to 8 bytes
from its width `b` on lie in no member. Built as a term. -/
meta def addAboveLemma (self : Name) (gs : Array GMember) (b : Nat) : TermElabM Unit := do
  let n (suffix : String) : Name := self ++ .mkSimple suffix
  let lit (k : Nat) : Expr := mkNatLit k
  let refl := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  withLocalDeclD `j (Lean.mkConst ``Nat) fun j => do
  withLocalDeclD `hj (← mkLe (lit b) j) fun hj => do
    let inMemberJ := mkApp (Lean.mkConst (n "InMember")) j
    let (disjuncts, lastDisjunct) ← inMemberDisjuncts inMemberJ
    let outside (g : GMember) (hm : Expr) : MetaM Expr :=
      appNamed ``not_in_of_ge [("b", ex (lit b)), ("j", ex j), ("o", ex (lit g.m.offset)),
        ("w", ex (lit (memberBits g.m))), ("hj", ex hj), ("h", ex refl), ("hm", ex hm)]
    let falseE := Lean.mkConst ``False
    let some lastMember := gs.back? | throwError "a struct needs a member"
    let mut proof ← withLocalDeclD `hm lastDisjunct fun hm => do
      mkLambdaFVars #[hm] (← outside lastMember hm)
    for ((a, b'), g) in disjuncts.reverse.zip gs.pop.reverse do
      let rest := proof
      proof ← withLocalDeclD `hm (mkApp2 (Lean.mkConst ``Or) a b') fun hm => do
        let left ← withLocalDeclD `ha a fun ha => do mkLambdaFVars #[ha] (← outside g ha)
        mkLambdaFVars #[hm] (mkApp6 (Lean.mkConst ``Or.elim) a b' falseE hm left rest)
    let type ← mkForallFVars #[j, hj] (mkNot inMemberJ)
    let value ← mkLambdaFVars #[j, hj] proof
    addDecl (.thmDecl { name := n "above_not_inMember", levelParams := [], type, value })

/-- Elaborates `cmds` in order. With `CSTYLE_DEBUG` set, each error is followed by its command. -/
meta def elabCmds (cmds : Array (TSyntax `command)) : CommandElabM Unit := do
  let debug := (← IO.getEnv "CSTYLE_DEBUG").isSome
  for cmd in cmds do
    let before := (← get).messages.toList.length
    elabCommand cmd
    if debug then
      let msgs := (← get).messages.toList.drop before
      if msgs.any (·.severity == .error) then
        logInfo m!"errors above come from:\n{cmd}"

/-- What every struct gets after its own declarations (`cmds`, elaborated first): `Repr`, its
layout, the C side, its typedef name and its spellings. -/
meta def structTail (cmds : Array (TSyntax `command)) (name : Ident) (self : Name) (layout : Layout)
    (members : Array (Member × String)) (typedef : Option (Option Ident)) (kw tag : String)
    (small : Bool) (size : Nat) (backingC : String) (storage zero : Term) (packed : Bool)
    (words : Bool) (convert? : Option String := none) :
    CommandElabM Unit := do
  let sub (suffix : String) : Ident := mkIdentFrom name (name.getId ++ .mkSimple suffix)
  let mut cmds := cmds
  let named := layout.members.map fun m => mkIdentFrom name (.mkSimple m.name)
  cmds := cmds.push (← liftMacroM <| structRepr name named)
  cmds := cmds.push (← `(@[expose] public def $(sub "cLayout") : String := $(Syntax.mkStrLit layout.encode)))
  cmds := cmds ++ (← cSide name kw tag (typedef.isSome) small size backingC storage zero layout members
    packed words convert?)
  if let some (some t) := typedef then
    if t.getId != name.getId then
      cmds := cmds.push (← `(public abbrev $t := $name))
  -- `T *`: `NULL` or an object holding the struct, one allocation (`ptrDecls`).
  unless layout.isUnion do
    let ptr := mkIdentFrom name (name.getId ++ `«*»)
    let v := mkIdent `v
    let sub (s : Name) : Ident := mkIdentFrom ptr (ptr.getId ++ s)
    let (null, mk) := (sub `null, sub `mk)
    cmds := cmds ++ #[
      ← `(public inductive $ptr where | $(mkIdent `null):ident | $(mkIdent `mk):ident ($v : $name)),
      ← `(public instance $(sub `instInhabited):ident : Inhabited $ptr := ⟨$null⟩),
      ← `(@[expose, inline, simp] public def $(sub `isSome) (p : $ptr) : Bool :=
            match p with | $null:ident => false | $mk:ident _ => true),
      ← `(@[expose, inline, simp] public def $(sub `get) (p : $ptr) : $name :=
            match p with | $null:ident => default | $mk:ident $v => $v),
      ← `(@[expose, inline] public def $(sub `modify) (p : $ptr) (g : $name → $name) : $ptr :=
            match p with | $null:ident => $null | $mk:ident $v => $mk (g $v)),
      ← `(public instance $(sub `instCPtr):ident : CPtr $ptr $name :=
            ⟨$null, $(sub `isSome), $(sub `get), $(sub `modify), $mk⟩)]
  -- How C may spell the type: by its tag with the keyword, by a typedef name without.
  match typedef with
  | none => cmds := cmds.push (← spellingCmd name [kw])
  | some none => cmds := cmds.push (← spellingCmd name ["typedef"])
  | some (some t) =>
    if t.getId == name.getId then cmds := cmds.push (← spellingCmd name [kw, "typedef"])
    else cmds := cmds ++ #[← spellingCmd t [kw], ← spellingCmd name ["typedef"]]
  elabCmds cmds

/-! ## Typed structs -/


/-- How Lean holds a member in a constructor object: in `bytes` of the scalar area, in a `usize`
slot, as an unboxed struct of `bytes` (inline in another unboxed struct, an object otherwise), or
as an object. -/
inductive LeanRepr where
  | scalar (bytes : Nat)
  | usize
  | sstruct (bytes : Nat)
  | object

/-- The scalar or struct the type `n` names, through typedefs and enums. -/
meta partial def resolveType (env : Environment) (n : Name) : Name :=
  if (getLayout? env n).isSome || (scalarOfName? n).isSome then n else
  match env.find? n with
  | some (.defnInfo d) => match d.value.consumeMData with
    | .const next _ => resolveType env next
    | _ => n
  | _ => n

meta def leanRepr (env : Environment) (n : Name) : Option LeanRepr :=
  let n := resolveType env n
  if let some l := getLayout? env n then
    some <| match l.repr with
      | "u8" => .scalar 1 | "u16" => .scalar 2 | "u32" => .scalar 4 | "u64" => .scalar 8
      | "sstruct" => .sstruct l.size
      | _ => .object
  else match scalarOfName? n with
    | some "size_t" | some "ssize_t" => some .usize
    | some c => (scalarInfo c).bind (·.2) |>.map (.scalar <| · / 8)
    | none => none

/-- Whether an array member of type `n` can be a fixed array (`cstyle_fixed_array%`): the
compiler has `unboxed_array`, and `n` is a scalar of fixed size or an unboxed struct. -/
meta def fixedElement (env : Environment) (n : Name) : Bool :=
  isAttribute env `unboxed_array &&
    let r := resolveType env n
    match scalarOfName? r with
    | some c => !["size_t", "ssize_t"].contains c
    | none => (getLayout? env r).any (·.repr == "sstruct")

/-- Whether the compiler can keep a struct of these members as an unboxed value with C's layout:
it has `[unboxed_struct]`, and every member is a scalar other than `size_t` and `ssize_t` (whose
size Lean leaves to the platform) or an unboxed struct. A struct of up to 8 bytes in raw storage
is a scalar of its storage's size, which C agrees with only when that is also its alignment. -/
meta def unboxable (env : Environment) (layout : Layout) : Bool :=
  isAttribute env `unboxed_struct && layout.members.all fun m =>
    (m.count.isNone || fixedElement env m.type) &&
    match leanRepr env m.type with
    | some (.scalar _) => (getLayout? env (resolveType env m.type)).all fun l => l.size == l.align
    | some (.sstruct _) => true
    | _ => false

/-- Whether a struct is a Lean structure of its members rather than raw storage: a struct of
whole, aligned members (no bit fields or arrays, not packed, not a union) of up to `8 * maxWords`
bytes, over 8 of them unless the compiler keeps it unboxed. A smaller one is otherwise stored in a
scalar, which needs no allocation. -/
meta def isTyped (env : Environment) (union packed : Bool) (layout : Layout) : Bool :=
  !union && !packed && layout.size ≤ 8 * maxWords &&
    -- An array member is a fixed array, which only an unboxed struct holds by value.
    layout.members.all (fun m => !m.isBitField && (m.count.isNone || unboxable env layout)) &&
    (8 < layout.size || unboxable env layout)

/-- The name C's conversion functions for a type spelled `cType` start with. -/
meta def convertName (cType : String) : String := (cType.splitOn " ").getLast!

/-- `lean_sstruct_<n>`, the C type an unboxing compiler gives a `n`-byte struct, declared once
per translation unit. -/
meta def sstructDecl (n : Nat) : String :=
  s!"#ifndef LEAN_SSTRUCT_{n}_DEFINED
#define LEAN_SSTRUCT_{n}_DEFINED
typedef struct \{ _Alignas(8) uint8_t data[{n}]; } lean_sstruct_{n};
#endif
"

/-- The C conversion functions of a typed struct: a copy of its bytes when it is an unboxed
struct, and otherwise member by member to and from the constructor object, which orders members
as Lean does (objects, then `usize`s, then scalars by decreasing size). -/
meta def typedConvert (env : Environment) (kw cName fn : String) (layout : Layout)
    (reprs : Array LeanRepr) (unboxed : Bool) : String := Id.run do
  let ty := s!"{kw} {cName}"
  if unboxed then
    let n := layout.size
    return sstructDecl n ++ s!"
static inline {ty} {fn}_from_lean(lean_sstruct_{n} raw) \{
  {ty} s;
  memcpy(&s, raw.data, sizeof s);
  return s;
}

static inline lean_sstruct_{n} {fn}_to_lean({ty} s) \{
  lean_sstruct_{n} raw;
  memset(&raw, 0, sizeof raw);
  memcpy(raw.data, &s, sizeof s);
  return raw;
}
"
  -- Where Lean puts each member: object index, `usize` slot, or scalar offset.
  let mut objs := 0
  let mut slots := #[]
  for r in reprs do
    match r with
    | .object | .sstruct _ => slots := slots.push objs; objs := objs + 1
    | _ => slots := slots.push 0
  let mut usizes := 0
  for (r, i) in reprs.zipIdx do
    if r matches .usize then slots := slots.set! i (objs + usizes); usizes := usizes + 1
  let mut off := 0
  for bytes in [8, 4, 2, 1] do
    for (r, i) in reprs.zipIdx do
      if let .scalar b := r then
        if b == bytes then slots := slots.set! i off; off := off + b
  let mut from_ := ""
  let mut to_ := ""
  for ((m, r), i) in (layout.members.zip reprs).zipIdx do
    let x := m.name
    let k := slots[i]!
    let inner := (getLayout? env (resolveType env m.type)).map (convertName ·.cType)
    match r, inner with
    | .scalar b, some f =>
      from_ := from_ ++ s!"  \{ uint{8 * b}_t r; memcpy(&r, sc + {k}, {b}); s.{x} = {f}_from_lean(r); }\n"
      to_ := to_ ++ s!"  \{ uint{8 * b}_t r = {f}_to_lean(s.{x}); memcpy(sc + {k}, &r, {b}); }\n"
    | .scalar b, none =>
      from_ := from_ ++ s!"  memcpy(&s.{x}, sc + {k}, {b});\n"
      to_ := to_ ++ s!"  memcpy(sc + {k}, &s.{x}, {b});\n"
    | .usize, _ =>
      from_ := from_ ++ s!"  \{ size_t r = lean_ctor_get_usize(o, {k}); memcpy(&s.{x}, &r, sizeof r); }\n"
      to_ := to_ ++ s!"  \{ size_t r; memcpy(&r, &s.{x}, sizeof r); lean_ctor_set_usize(o, {k}, r); }\n"
    | .sstruct n, some f =>
      from_ := from_ ++ s!"  \{ lean_sstruct_{n} r; memcpy(r.data, lean_ctor_scalar_cptr(lean_ctor_get(o, {k})), {n}); s.{x} = {f}_from_lean(r); }\n"
      to_ := to_ ++ s!"  \{ lean_sstruct_{n} r = {f}_to_lean(s.{x}); lean_object *b = lean_alloc_ctor(0, 0, {n}); memcpy(lean_ctor_scalar_cptr(b), r.data, {n}); lean_ctor_set(o, {k}, b); }\n"
    | _, some f =>
      from_ := from_ ++ s!"  s.{x} = {f}_from_lean(lean_ctor_get(o, {k}));\n"
      to_ := to_ ++ s!"  lean_ctor_set(o, {k}, {f}_to_lean(s.{x}));\n"
    | _, none => pure ()
  let sstructs := reprs.filterMap fun | .sstruct n => some n | _ => none
  return String.join (sstructs.toList.eraseDups.map sstructDecl) ++ s!"
static inline {ty} {fn}_from_lean(b_lean_obj_arg o) \{
  {ty} s;
  uint8_t *sc = (uint8_t *)lean_ctor_obj_cptr(o) + sizeof(void *) * {objs + usizes};
  memset(&s, 0, sizeof s);
{from_}  return s;
}

static inline lean_obj_res {fn}_to_lean({ty} s) \{
  lean_object *o = lean_alloc_ctor(0, {objs}, sizeof(size_t) * {usizes} + {off});
  uint8_t *sc = (uint8_t *)lean_ctor_obj_cptr(o) + sizeof(void *) * {objs + usizes};
{to_}  return o;
}
"

/-- `S.y_modify_x : (s.modify_x f).y = s.y` and `S.x_modify_x : (s.modify_x f).x = f s.x`, all by
`rfl`, built as terms. -/
meta def addTypedModifyLemmas (self : Name) (layout : Layout) : TermElabM Unit := do
  let n (suffix : String) : Name := self ++ .mkSimple suffix
  withLocalDeclD `s (Lean.mkConst self) fun s => do
    for mx in layout.members do
      let α := (← inferType (Lean.mkConst (n mx.name))).bindingBody!
      withLocalDeclD `f (← mkArrow α α) fun f => do
        let modified := mkApp2 (Lean.mkConst (n s!"modify_{mx.name}")) s f
        for my in layout.members do
          let get := Lean.mkConst (n my.name)
          let rhs := if my.name == mx.name then mkApp f (mkApp get s) else mkApp get s
          let type ← mkForallFVars #[s, f] (← mkEq (mkApp get modified) rhs)
          let name := n s!"{my.name}_modify_{mx.name}"
          addDecl (.thmDecl { name, levelParams := [], type,
                              value := ← mkLambdaFVars #[s, f] (← mkEqRefl rhs) })
          addSimpTheorem simpExtension name (post := true) (inv := false) .global (eval_prio default)

/-- The facts about a typed struct's raw form that make it a faithful member: `S.read_toRaw_x`
(each member reads back from the raw form), `S.ofRaw_toRaw`, `S.toRaw_pad` (bits outside members
are zero) and `S.toRaw_ofRaw` (zero storage converts back to itself). Built as terms whose side
conditions are `Nat.ble` of literals the kernel evaluates. -/
meta def addTypedRawLemmas (self : Name) (layout : Layout) (cap : Nat)
    (allZero : Nat → Nat → MetaM Expr) : TermElabM Unit := do
  let n (suffix : String) : Name := self ++ .mkSimple suffix
  let lit (k : Nat) : Expr := mkNatLit k
  let refl := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  let toRaw := Lean.mkConst (n "toRaw")
  let ofRaw := Lean.mkConst (n "ofRaw")
  let σ := (← inferType toRaw).bindingBody!
  let zero := (← inferType (← allZero 0 0)).appFn!.appFn!.appArg!
  let ms := layout.members
  let names := ms.map (·.name)
  let offsets := ms.map (·.offset)
  let widths := ms.map memberBits
  let tys ← ms.mapM fun m => return (← inferType (Lean.mkConst (n m.name))).bindingBody!
  let cs ← tys.mapM fun α => synthInstance (mkApp (Lean.mkConst ``CValue) α)
  let write (i : Nat) (st v : Expr) : MetaM Expr :=
    mkAppOptM ``CValue.write #[tys[i]!, cs[i]!, σ, none, st, lit offsets[i]!, v]
  let read (i : Nat) (st : Expr) : MetaM Expr :=
    mkAppOptM ``CValue.read #[tys[i]!, cs[i]!, σ, none, st, lit offsets[i]!]
  -- `capacity st = cap` by `rfl`: the capacity of words or a scalar is that of its type. Bounds
  -- on `cap` are closed, so the kernel evaluates them; bounds on `capacity st` mention `s`.
  let hcap ← mkEqRefl (lit cap)
  let thm (name : Name) (type value : Expr) : MetaM Unit :=
    addDecl (.thmDecl { name, levelParams := [], type, value })
  withLocalDeclD `s (Lean.mkConst self) fun s => do
    -- The raw form after writing the first `k` members.
    let mut states := #[zero]
    for i in [0:ms.size] do
      states := states.push (← write i states[i]! (mkApp (Lean.mkConst (n names[i]!)) s))
    -- Member `i` reads back: its own write, then each later write is past it.
    for i in [0:ms.size] do
      let get := mkApp (Lean.mkConst (n names[i]!)) s
      let mut p ← appNamed ``read_write_self_cap [("α", ex tys[i]!), ("σ", ex σ),
        ("st", ex states[i]!), ("cap", ex (lit cap)), ("hcap", ex hcap),
        ("o", ex (lit offsets[i]!)), ("v", ex get), ("h", ex refl)]
      for k in [i + 1:ms.size] do
        let step ← appNamed ``read_write_after_cap [("α", ex tys[k]!), ("β", ex tys[i]!),
          ("σ", ex σ), ("st", ex states[k]!), ("cap", ex (lit cap)), ("hcap", ex hcap),
          ("o", ex (lit offsets[k]!)), ("o'", ex (lit offsets[i]!)),
          ("v", ex (mkApp (Lean.mkConst (n names[k]!)) s)), ("hd", ex refl), ("h", ex refl),
          ("h'", ex refl)]
        p ← mkEqTrans step p
      thm (n s!"read_toRaw_{names[i]!}")
        (← mkForallFVars #[s] (← mkEq (← read i (mkApp toRaw s)) get)) (← mkLambdaFVars #[s] p)
    let back := mkApp ofRaw (mkApp toRaw s)
    let ext := mkAppN (Lean.mkConst (n "ext")) (#[back, s] ++
      ms.map fun m => mkApp (Lean.mkConst (n s!"read_toRaw_{m.name}")) s)
    thm (n "ofRaw_toRaw") (← mkForallFVars #[s] (← mkEq back s)) (← mkLambdaFVars #[s] ext)
    -- A bit in no member is zero: no write touches it.
    withLocalDeclD `j (Lean.mkConst ``Nat) fun j => do
    withLocalDeclD `hj (← mkLt j (lit cap)) fun hj => do
    let inMember := mkApp (Lean.mkConst (n "InMember")) j
    withLocalDeclD `hn (mkNot inMember) fun hn => do
      let (pairs, last) ← inMemberDisjuncts inMember
      let readBit (st : Expr) : MetaM Expr :=
        mkAppOptM ``CStorage.readBits #[σ, none, st, j, lit 1]
      let mut p := mkAppN (← allZero 0 cap) #[j, ← mkAppM ``Nat.zero_le #[j], hj]
      for i in [0:ms.size] do
        -- Bit `j` is not in member `i`: that would be the `i`th disjunct of `S.InMember j`.
        let hout ← withLocalDeclD `h ((pairs[i]?.map (·.1)).getD last) fun h => do
          let mut inj := h
          if h : i < pairs.size then
            inj := mkApp3 (Lean.mkConst ``Or.inl) pairs[i].1 pairs[i].2 inj
          for k in (List.range (min i pairs.size)).reverse do
            inj := mkApp3 (Lean.mkConst ``Or.inr) pairs[k]!.1 pairs[k]!.2 inj
          mkLambdaFVars #[h] (mkApp hn inj)
        let step ← appNamed ``readBit_write_outside_cap [("α", ex tys[i]!), ("σ", ex σ),
          ("st", ex states[i]!), ("cap", ex (lit cap)), ("hcap", ex hcap),
          ("o", ex (lit offsets[i]!)),
          ("v", ex (mkApp (Lean.mkConst (n names[i]!)) s)), ("j", ex j), ("hb", ex refl),
          ("hj", ex hj), ("hout", ex hout)]
        p ← mkEqTrans step p
      thm (n "toRaw_pad")
        (← mkForallFVars #[s, j, hj, hn] (← mkEq (← readBit (mkApp toRaw s)) (toExpr (0 : UInt64))))
        (← mkLambdaFVars #[s, j, hj, hn] p)
  -- Zero storage converts to the struct of what its members read, which writes back as zero.
  let mut q ← mkEqRefl zero
  let mut st := zero
  for i in [0:ms.size] do
    let w := widths[i]!
    let hz ← allZero offsets[i]! w
    q ← appNamed ``write_zero_canon [("α", ex tys[i]!), ("σ", ex σ), ("st", ex st), ("z", ex zero),
      ("h", ex q), ("o", ex (lit offsets[i]!)), ("hb", ex refl), ("hz", ex hz)]
    st ← write i st (← read i zero)
  thm (n "toRaw_ofRaw") (← mkEq (mkApp toRaw (mkApp ofRaw zero)) zero) q

/-- A typed struct (`isTyped`): a Lean structure of its members, marked `[unboxed_struct]` when
the compiler has the attribute and every member is a scalar or unboxed struct laid out as in C.
Its raw form, the members written into zero words, makes it a member of other structs. -/
meta def elabTypedStruct (name : Ident) (self : Name) (layout : Layout)
    (members : Array (Member × String)) (typedef : Option (Option Ident)) (kw tag : String)
    (packed : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let size := layout.size
  -- The raw form: the scalar or words raw storage would be.
  let cap := capacityOf size
  let sizeLit := numLit size
  let capLit := numLit cap
  let (wordsTy, zero, allZeroName) ← if size ≤ 8 then
      let ty := mkCIdent (.mkSimple s!"uint{cap}_t")
      pure (ty, ← `((0 : $ty)), Name.str `CStyle s!"allZero_uint{cap}")
    else
      let ty := mkCIdent (.str `CStyle s!"Words{cap / 64}")
      pure (ty, ← `((Words.zero : $ty)), ``allZero_words)
  let σ ← liftTermElabM <| elabType wordsTy
  let allZero (o n : Nat) : MetaM Expr :=
    if size ≤ 8 then pure (mkApp2 (Lean.mkConst allZeroName) (mkNatLit o) (mkNatLit n))
    else appNamed ``allZero_words [("σ", ex σ), ("o", ex (mkNatLit o)), ("n", ex (mkNatLit n))]
  let reprs ← layout.members.mapM fun m => do
    let some r := leanRepr env m.type | throwError "member `{m.name}` has no Lean representation"
    return r
  let unboxed := unboxable env layout
  let layout := { layout with repr := if unboxed then "sstruct" else "boxed" }
  let sub (suffix : String) : Ident := mkIdentFrom name (name.getId ++ .mkSimple suffix)
  let xs := layout.members.map fun m => mkIdentFrom name (.mkSimple m.name)
  -- An array member is a fixed array of its length, declared first.
  let tys ← layout.members.mapM fun m => do
    let elem ← typeTerm m.type
    match m.count with
    | some k => `(c_arrty% ($elem) $(numLit k))
    | none => pure elem
  let fixedCmds ← layout.members.filterMapM fun m => do
    let some k := m.count | return none
    return some (← `(cstyle_fixed_array% ($(← typeTerm m.type)) $(numLit k)))
  elabCmds fixedCmds
  let vals ← (layout.members.zip tys).mapM fun (m, ty) =>
    if m.count.isSome then `((inferInstance : CValue $ty)) else memberValue m
  let offs := layout.members.map fun m => numLit m.offset
  let structCmd ← if unboxed then
      `(@[unboxed_struct] public structure $name where $[$xs:ident : $tys]*)
    else `(public structure $name where $[$xs:ident : $tys]*)
  let s := mkIdent `s
  let raw := mkIdent `raw
  let j := mkIdent `j
  let toRawBody ← (xs.zip (vals.zip offs)).foldlM (init := zero) fun acc (x, v, o) =>
    `(($v).write $acc $o ($s |>.$x:ident))
  let reads ← (vals.zip offs).mapM fun (v, o) => `(($v).read $raw $o)
  let inMemberBody ← mkOrT (← layout.members.mapM fun m =>
    `($(numLit m.offset) ≤ $j ∧ $j < $(numLit m.offset) + $(numLit (memberBits m))))
  let t := mkIdent `t
  let es := xs.mapIdx fun i _ => mkIdent (.mkSimple s!"e{i}")
  let eBinders ← (xs.zip es).mapM fun (x, e) =>
    `(Lean.Parser.Term.bracketedBinderF| ($e : ($s |>.$x:ident) = ($t |>.$x:ident)))
  let eqs (a b : Ident) : CommandElabM Term := do
    mkAnd (← xs.mapM fun x => `(($a |>.$x:ident) = ($b |>.$x:ident)))
  let h := mkIdent `h
  let defaults : Array Term := xs.map fun _ => ⟨(mkIdent `default).raw⟩
  let mut cmds := #[structCmd,
    ← `(public instance : Inhabited $name := ⟨⟨$defaults,*⟩⟩)]
  for (x, ty) in xs.zip tys do
    cmds := cmds.push (← `(@[expose, inline] public def $(sub s!"modify_{x.getId}") ($s : $name)
        (f : $ty → $ty) : $name := { $s with $x:ident := f ($s |>.$x:ident) }))
  cmds := cmds ++ #[
    ← `(public theorem $(sub "ext") ($s $t : $name) $eBinders* : $s = $t := by
          cases $s:ident; cases $t:ident; dsimp only at *; subst_vars; rfl),
    ← `(public theorem $(sub "ext_iff") {$s $t : $name} : $s = $t ↔ $(← eqs s t) :=
          ⟨fun h => by subst h; exact $(← mkTuple (xs.map fun _ => (⟨(mkIdent `rfl).raw⟩ : Term))),
           fun $h:ident => $(sub "ext") $s $t $(← conjParts h xs.size)*⟩),
    ← `(open CStyle.FloatEq in
        public instance : DecidableEq $name := fun a b =>
          decidable_of_iff _ ($(sub "ext_iff") (s := a) (t := b)).symm),
    ← `(/-- The members of a `$name`, written into zero words where C puts them. -/
        @[expose, noinline] public def $(sub "toRaw") ($s : $name) : $wordsTy := $toRawBody),
    ← `(/-- The `$name` whose members are in raw words. -/
        @[expose, noinline] public def $(sub "ofRaw") ($raw : $wordsTy) : $name := ⟨$reads,*⟩),
    ← `(/-- Bit `j` of a `$name`'s raw form lies in a member. -/
        @[expose] public def $(sub "InMember") ($j : Nat) : Prop := $inMemberBody),
    ← `(public instance : CCast $name $wordsTy := ⟨$(sub "toRaw")⟩),
    ← `(public instance : CCast $wordsTy $name := ⟨$(sub "ofRaw")⟩),
    ← `(public instance : CValue $name := copiedValue $sizeLit $(sub "toRaw") $(sub "ofRaw") $zero),
    ← `(public instance : FramedCValue $name := ⟨copied_framed $sizeLit rfl _ _ _⟩),
    ← `(public instance : CCast $name ByteArray :=
          ⟨fun s => ⟨(arrayValue (inferInstance : CValue UInt8) $sizeLit).read ($(sub "toRaw") s) 0⟩⟩),
    ← `(public instance : CCast ByteArray $name :=
          ⟨fun b => $(sub "ofRaw") ((arrayValue (inferInstance : CValue UInt8) $sizeLit).write $zero 0 b.data)⟩)]
  elabCmds cmds
  liftTermElabM do
    addTypedModifyLemmas self layout
    addTypedRawLemmas self layout cap allZero
  -- `S.x_read`, as for structs stored as their bytes: the raw form is the copied bytes.
  let (st, o, h) := (mkIdent `st, mkIdent `o, mkIdent `h)
  elabCmds <| ← (xs.zip (tys.zip (vals.zip offs))).mapM fun (x, ty, v, off) =>
    `(public theorem $(sub s!"{x.getId}_read") {σ : Type} [CStorage σ] [LawfulCStorage σ]
        ($st : σ) ($o : Nat) ($h : $o + $(numLit (8 * size)) ≤ capacity $st) :
        $(mkIdentFrom name (name.getId ++ x.getId)) (CValue.read $st $o : $name) =
          ($v).read $st ($o + $off) :=
      read_of_copied (FramedCValue.framed (α := $ty)) $sizeLit $zero rfl $st $o $off rfl $h)
  let hm := mkIdent `hm
  let allZeroAll ← if size ≤ 8 then `($(mkCIdent allZeroName) 0 $capLit)
    else `(allZero_words (σ := $wordsTy) 0 $capLit)
  let faithful ← `(public instance : FaithfulCValue $name where
      framed := copied_framed $sizeLit rfl _ _ _
      roundTrip := copied_roundTrip $sizeLit rfl $(sub "toRaw") $(sub "ofRaw") $zero (cap := $capLit)
        (P := $(sub "InMember")) rfl rfl (fun _ $hm:ident => by unfold $(sub "InMember"):ident at $hm:ident; omega)
        (fun $j:ident hj _ => $allZeroAll $j (Nat.zero_le _) (by omega))
        (fun _ => rfl) $(sub "toRaw_pad") $(sub "ofRaw_toRaw")
      zeroCanon := copied_zeroCanon $sizeLit rfl _ _ _ rfl ($(mkCIdent allZeroName) 0 _) $(sub "toRaw_ofRaw"))
  let convert := typedConvert env kw tag (if typedef.isSome then name.getId.getString! else tag)
    layout reprs unboxed
  structTail #[faithful] name self layout members typedef kw tag false size "" wordsTy zero packed
    true (some convert)
where
  mkOrT (ts : Array Term) : CommandElabM Term := do
    let some last := ts.back? | `(False)
    ts.pop.foldrM (fun t acc => `($t ∨ $acc)) last

/-- A path into a struct through a nested struct, as `walk` folds it into one read: where it ends,
the read's offset, the subscripts and their bounds, the value Lean reads it as, and the rewrites
from that value to the read. -/
structure PathLemma where
  name : String
  /-- The struct's own member it goes through. -/
  top : String
  /-- The nested struct whose member `member` is; `none` for the struct's own members. -/
  owner : Option Name := none
  /-- `T.xs_size` for the array the last subscript is into. -/
  size? : Option Ident := none
  member : Member
  isElement : Bool
  offset : Nat
  /-- Each subscript: its variable, the element's bits, and the array's length. -/
  subs : Array (Ident × Nat × Nat)
  rhs : Term
  rewrites : Array Term
  /-- Field steps past the struct's own member. -/
  depth : Nat
  /-- In a typed struct, whose array members are fixed arrays rather than `Array`s. -/
  inTyped : Bool
  /-- Into a member of a union, so its read is marked `throughUnion` (as `walk` marks it). -/
  viaUnion : Bool := false

/-- `S.read_a_b`, `S.read_xs_elem_b`, and so on for deeper paths: C's read of a member of a
nested struct (or of an element of an array in one) is a single read of `S`'s storage at the sum
of the offsets. Each lemma rewrites that read to the member of the member, through the inner
structs' `T.x_read` and `arrayValue_getElem_bits`. A path with one subscript also gets a
`_checked` form, with C's bounds check, when its member is an integer or `bool`, whose zero
reads as `default`. -/
meta def pathReadLemmas (env : Environment) (name : Ident) (layout : Layout) (capLit : NumLit) :
    CommandElabM (Array (TSyntax `command)) := do
  let sub (suffix : String) : Ident := mkIdentFrom name (name.getId ++ .mkSimple suffix)
  let s := mkIdent `s
  let idx (k : Nat) : Ident :=
    mkIdent (.mkSimple (#["i", "j", "k", "l"][k]?.getD s!"i{k}"))
  let hIdx (k : Nat) : Ident := mkIdent (.mkSimple s!"h{(idx k).getId}")
  -- Paths are expanded breadth first; each pass extends the last ones by one step.
  let mut todo : Array PathLemma ← layout.members.mapM fun m =>
    return { name := m.name, top := m.name, member := m, isElement := false, offset := m.offset,
             subs := #[], rhs := ← `($(sub m.name) $s), rewrites := #[], depth := 0,
             inTyped := false }
  let mut done : Array PathLemma := #[]
  while !todo.isEmpty do
    let mut next := #[]
    for p in todo do
      match p.member.count, p.isElement with
      | some n, false =>
        -- A typed struct's array member is a fixed array, which `walk` reads as an `Array`.
        if p.inTyped then continue
        let k := p.subs.size
        let i := idx k
        next := next.push { p with
          name := p.name ++ "_elem", isElement := true,
          subs := p.subs.push (i, p.member.bits, n), rhs := ← `(($(p.rhs))[$i]!),
          size? := some <| match p.owner with
            | some t => mkCIdent (t ++ .mkSimple s!"{p.member.name}_size")
            | none => sub s!"{p.member.name}_size",
          rewrites := p.rewrites.push
            (← `(arrayValue_getElem_bits _ _ _ _ _ $(hIdx k) $(numLit p.member.bits) rfl)) }
      | _, _ =>
        let some inner := getLayout? env p.member.type | continue
        for m in inner.members do
          let get := mkCIdent (p.member.type ++ .mkSimple m.name)
          next := next.push { p with
            name := p.name ++ "_" ++ m.name, owner := some p.member.type, member := m,
            isElement := false,
            offset := p.offset + m.offset, rhs := ← `($get $(p.rhs)),
            rewrites := p.rewrites.push (mkCIdent (p.member.type ++ .mkSimple s!"{m.name}_read")),
            depth := p.depth + 1, inTyped := inner.isTyped,
            viaUnion := p.viaUnion || layout.isUnion || inner.isUnion }
    done := done ++ next.filter (·.depth ≥ 1)
    todo := next
  let mut cmds := #[]
  for p in done do
    if p.inTyped && p.member.count.isSome && !p.isElement then continue
    -- The offset as `walk` builds it and `simp` leaves it: `0 + e` becomes `e`.
    let dyn ← p.subs.mapM fun (i, b, _) => `(elemOffset $i $(numLit b))
    let offset ← if p.offset == 0 && !dyn.isEmpty then
        dyn[1:].foldlM (fun acc t => `($acc + $t)) dyn[0]!
      else dyn.foldlM (fun acc t => `($acc + $t)) (numLit p.offset)
    let read ← `(($(← memberValue p.member p.isElement)).read ($s).storage $offset)
    let read ← if p.viaUnion then `(throughUnion $(Syntax.mkStrLit p.name) $read) else pure read
    let binders ← p.subs.zipIdx.mapM fun ((i, _, n), k) =>
      `(Lean.Parser.Term.bracketedBinderF| ($(hIdx k) : $i < $(numLit n)))
    let idxBinders ← p.subs.mapM fun (i, _, _) => `(Lean.Parser.Term.bracketedBinderF| ($i : Nat))
    let thmName := sub s!"read_{p.name}"
    cmds := cmds.push (← `(
      @[simp] public theorem $thmName ($s : $name) $idxBinders* $binders* : $read = $(p.rhs) := by
        have : capacity ($s).storage = $capLit := ($s).wf.1
        try unfold throughUnion
        unfold $(sub p.top):ident
        rw [$[$(p.rewrites):term],*]
        all_goals (try unfold elemOffset); first | omega | (congr 1 <;> omega)))
    -- With C's bounds check: past the end it reads zero, which is the member's `default`.
    if let (#[(i, _, n)], some size) := (p.subs, p.size?) then
      if (p.member.count.isNone || p.isElement) && !p.member.isBitField &&
          isInteger p.member.type then
        cmds := cmds.push (← `(
          @[simp] public theorem $(sub s!"read_{p.name}_checked") ($s : $name) ($i : Nat) :
              (if $i < $(numLit n) then $read else default) = $(p.rhs) := by
            split
            · exact $thmName $s $i ‹_›
            · rw [getElem!_neg _ _ (by rw [$size:ident]; assumption)]
              all_goals first | rfl | decide))
  return cmds
where
  /-- A fixed-width integer or `bool`, whose zero the kernel decides is `default`. -/
  isInteger (n : Name) : Bool :=
    (scalarOfName? (resolveType env n)).any (· ∉ ["float", "double", "size_t", "ssize_t"])

/-- The struct's definitions and proofs. -/
meta def elabCStruct (name : Ident) (packed : Bool) (fields : Array Field)
    (typedef : Option (Option Ident) := none) (union := false) : CommandElabM Unit := do
  let self := (← getCurrNamespace) ++ name.getId
  let selfNames := name.getId :: (match typedef with | some (some t) => [t.getId] | _ => [])
  let (layout, members) ← cLayout packed fields self selfNames union
  let kw := if union then "union" else "struct"
  -- A member's getter `S.x` would collide with these declarations of the struct's own.
  let reserved := ["storage", "wf", "mk", "WF", "InMember", "ext", "ext_iff", "cast_self",
    "storage_ext", "storage_size", "cap_zero", "wf_zero", "cLayout", "cDecl", "cCheck", "cBytes",
    "cTypeDecl", "cTypeUses",
    "ofRaw", "ofRaw_wf", "above_not_inMember"]
  for m in layout.members do
    if reserved.contains m.name then
      throwErrorAt name "member `{m.name}` of `{name.getId}` has a name CStyle uses for the struct's own declarations; rename the member"
  -- C names: the struct's tag, and how C code spells the type.
  let tag := match typedef with
    | some (some t) => t.getId.getString!
    | _ => name.getId.getString!
  let layout := { layout with
    cType := if typedef.isSome then name.getId.getString! else s!"{kw} {tag}" }
  let size := layout.size
  let small := size ≤ 8
  let sizeLit := numLit size
  let bitsLit := numLit (8 * size)
  let backingC := if size ≤ 1 then "uint8_t" else if size ≤ 2 then "uint16_t"
    else if size ≤ 4 then "uint32_t" else "uint64_t"
  let backingLean := if size ≤ 1 then "UInt8" else if size ≤ 2 then "UInt16"
    else if size ≤ 4 then "UInt32" else "UInt64"
  -- Over 8 bytes, a struct is stored in words, and past `maxWords` of them in bytes.
  let words := !small && size ≤ 8 * maxWords
  let wordsTy := mkCIdent (.str `CStyle s!"Words{(size + 7) / 8}")
  let cap := capacityOf size
  let capLit := numLit cap
  let storage : Term ← if small then pure (mkCIdent (.mkSimple backingC))
    else if words then pure wordsTy else `(ByteArray)
  let zero ← if small then `((0 : $storage)) else if words then `((Words.zero : $wordsTy))
    else `(zeroBytes $sizeLit)
  let allZero (o n : Term) : CommandElabM Term :=
    if small then `($(mkCIdent (.str `CStyle s!"allZero_{backingC.dropEnd 2}")) $o $n)
    else if words then `(allZero_words (σ := $wordsTy) $o $n)
    else `(allZero_bytes $sizeLit $o $n)
  if isTyped (← getEnv) union packed layout then
    return ← elabTypedStruct name self layout members typedef kw tag packed
  let layout := { layout with
    repr := if small then backingLean.toLower.replace "uint" "u" else if words then "words" else "bytes" }
  let gs ← layout.members.mapM (mkGMember name union)
  let sub (suffix : String) : Ident := mkIdentFrom name (name.getId ++ .mkSimple suffix)
  let wfName := sub "WF"
  let capZero := sub "cap_zero"
  let wfZero := sub "wf_zero"
  let j := mkIdent `j
  let st := mkIdent `st
  -- `j` lies in some member.
  -- `j` lies in some member: a definition, since proofs mention it once per member.
  let inMemberName := sub "InMember"
  let inMemberBody ← mkOr (← gs.mapM fun g => `($(g.off) ≤ $j ∧ $j < $(g.off) + $(g.width)))
  let inMember ← `($inMemberName $j)
  -- Members the invariant says are canonical; the others are canonical whatever their bits, or
  -- not covered.
  let cgs := gs.zipIdx.filter (·.1.hasConj)
  let conjs ← cgs.mapM (canonConj ·.1 st)
  let mut cmds : Array (TSyntax `command) := #[]
  liftTermElabM <| addMemberFacts self gs storage cap
  cmds := cmds.push (← `(
    /-- Bit `j` of a `$name`'s storage lies in a member. -/
    @[expose] public def $inMemberName ($j : Nat) : Prop := $inMemberBody))
  -- The invariant: capacity, zero padding, canonical members.
  cmds := cmds.push (← `(
    /-- The invariant of a `$name`'s storage: its capacity, zero padding and canonical members. -/
    @[expose] public def $wfName ($st : $storage) : Prop :=
      $(← mkAnd (#[← `(capacity $st = $capLit),
        ← `(∀ $j:ident, $j < $capLit → ¬ ($inMember) → CStorage.readBits $st $j 1 = 0)] ++ conjs))))
  let capProof ← if small || words then `(rfl) else `(capacity_zeroBytes $sizeLit)
  cmds := cmds.push (← `(public theorem $capZero : capacity $zero = $capLit := $capProof))
  -- Zero storage is well formed.
  let zeroConjs ← cgs.mapM fun (g, _) => do
    match g.m.count with
    | some _ => `(fun e he => $(g.zeroCanon) $zero ($(g.off) + e * $(g.eb))
        (elem_bnd $capZero $(g.ebitsId) he rfl) ($(← allZero (← `(_)) (← `(_)))))
    | none => `($(g.zeroCanon) $zero $(g.off) (bnd $capZero $(g.bitsId) rfl)
        ($(← allZero (← `(_)) (← `(_)))))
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
  elabAll cmds
  liftTermElabM <| addWfSets self gs cap
  cmds := #[]
  -- Getters, and writes that keep the invariant (`addWfSets`).
  for g in gs do
    let get := sub g.m.name
    cmds := cmds.push (← `(@[expose, inline] public def $get (s : $name) : $(g.ty) :=
        ($(g.val)).read s.storage $(g.off)))
    let wfSet := sub s!"wf_set_{g.m.name}"
    let modify := mkIdentFrom name (name.getId ++ (modifyName g.x).getId)
    cmds := cmds.push (← `(@[expose, inline] public def $modify (s : $name) (f : $(g.ty) → $(g.ty)) :
        $name := ⟨($(g.val)).write s.storage $(g.off) (f ($get s)), $wfSet s.storage s.wf (f ($get s))⟩))
    -- Writing one element of an array member.
    if let some n := g.m.count then
      let iI := mkIdent `i
      let hi := mkIdent `hi
      let eo ← `($(g.off) + $iI * $(g.eb))
      let wfSetElem := sub s!"wf_setElem_{g.m.name}"
      let modifyElem := sub s!"modifyElem_{g.m.name}"
      let elem ← typeTerm g.m.type
      cmds := cmds ++ #[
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
  -- A union's members overlap: copying them one by one would make the last one canonical and
  -- change the others' bits, so it copies the bits up to its largest member instead. Not whole
  -- bytes: past a bit field that ends within a byte is padding.
  let unionBits := numLit (layout.members.foldl (fun b m => max b (memberBits m)) 0)
  let unionCopy (raw : Term) : CommandElabM Term :=
    `(copyBits $zero 0 $raw 0 $unionBits (($unionBits + 63) / 64))
  let ofRawWf := sub "ofRaw_wf"
  if union then
    cmds := cmds.push (← `(
      public theorem $ofRawWf ($rawI : $storage) : $wfName $(← unionCopy rawI) :=
        bits_copy_wf $unionBits $zero $rawI $capZero rfl
          (fun _ _ _ => by unfold $inMemberName:ident; omega)
          $(← `(fun $j:ident hj _ => $(← allZero (← `(0)) capLit) $j (Nat.zero_le _) (by omega)))))
  let ofRawBody ← if union then
      `(⟨$(← unionCopy rawI), $ofRawWf $rawI⟩)
    else fromRaw rawI
  cmds := cmds ++ #[
    ← `(public instance : CCast $name $storage := ⟨fun s => s.storage⟩),
    -- `noinline`, so the conversion is compiled here once rather than again in every function
    -- that inlines the instance, such as the `CValue` decoder.
    ← `(/-- Raw storage as a `$name`: each member copied, which clears padding and makes members
        canonical. -/
        @[expose, noinline] public def $(sub "ofRaw") ($rawI : $storage) : $name := $ofRawBody),
    ← `(public instance : CCast $storage $name := ⟨$(sub "ofRaw")⟩)]
  if small then
    cmds := cmds ++ #[
      ← `(public instance : CValue $name :=
            bitsValue $bitsLit (fun s => CBitField.toBits s.storage)
              (fun x => CCast.cast (CBitField.ofBits 64 x : $storage))),
      ← `(public instance : FramedCValue $name := ⟨bitsValue_framed $bitsLit _ _ (by decide) (by decide)⟩)]
  else if words then
    cmds := cmds ++ #[
      ← `(public instance : CValue $name :=
            copiedValue $sizeLit (fun s => s.storage) (fun x => CCast.cast x) $zero),
      ← `(public instance : FramedCValue $name := ⟨copied_framed $sizeLit rfl _ _ _⟩),
      -- Raw bytes convert as for structs stored in bytes.
      ← `(public instance : CCast $name ByteArray :=
            ⟨fun s => ⟨(arrayValue (inferInstance : CValue UInt8) $sizeLit).read s.storage 0⟩⟩),
      ← `(public instance : CCast ByteArray $name :=
            ⟨fun b => CCast.cast ((arrayValue (inferInstance : CValue UInt8) $sizeLit).write $zero 0 b.data)⟩)]
  else
    cmds := cmds ++ #[
      ← `(public instance : CValue $name :=
            mapValue (arrayValue (inferInstance : CValue UInt8) $sizeLit) (fun s => s.storage.data)
              (fun a => CCast.cast (ByteArray.mk a))),
      ← `(public instance : FramedCValue $name :=
            ⟨mapValue_framed _ (arrayValue_framed _ FramedCValue.framed $sizeLit (by decide)) _ _⟩)]
  elabAll cmds
  liftTermElabM do
    addSelfLemmas self gs cap
    -- A union's members overlap, so writing one changes the others.
    unless union do addDisjointLemmas self gs cap
  -- Writing one element of an array member, `modifyElem_x`: it changes that element of `x` as
  -- `Array.modify` would, and (outside unions) no other member. Few structs have arrays, so these
  -- are elaborated rather than built as terms.
  let mut elemCmds := #[]
  for g in gs do
    let some _ := g.m.count | continue
    let x := g.m.name
    let get := sub x
    let modifyElem := sub s!"modifyElem_{x}"
    let ebits := sub s!"ebits_{x}"
    let size := sub s!"{x}_size"
    let elem ← typeTerm g.m.type
    -- The element's offset as simp leaves the compiled read: `0 + e` becomes `e`.
    let at_ ← if g.m.offset == 0 then `(elemOffset i $(g.eb))
      else `($(g.off) + elemOffset i $(g.eb))
    let getElem ← `(by
      have h := arrayValue_getElem! $(g.ev) $(numLit g.m.count.get!) s.storage $(g.off) i ‹_›
      try simp only [Nat.zero_add] at h
      exact h.symm)
    -- C's `s.x[i]` reads the element's bits directly; proofs see it as an element of `s.x`.
    elemCmds := elemCmds.push (← `(
      @[simp] public theorem $(sub s!"read_{x}_elem") (s : $name) (i : Nat) (hi : i < $(numLit g.m.count.get!)) :
          ($(g.ev)).read s.storage $at_ = ($get s)[i]! :=
        $getElem))
    -- The read as C does it, with its bounds check: past the end it reads zero.
    elemCmds := elemCmds.push (← `(
      @[simp] public theorem $(sub s!"read_{x}_elem_checked") (s : $name) (i : Nat) :
          (if i < $(numLit g.m.count.get!) then ($(g.ev)).read s.storage $at_
            else default) = ($get s)[i]! := by
        split
        · exact $getElem
        · rw [getElem!_neg _ _ (by rw [$size:ident]; assumption)] <;> rfl))
    elemCmds := elemCmds.push (← `(
      @[simp] public theorem $(sub s!"{x}_modifyElem_{x}") (s : $name) (i : Nat) (f : $elem → $elem) :
          $get ($modifyElem s i f) = ($get s).modify i f := by
        unfold $modifyElem:ident
        split
        · exact arrayValue_read_writeElem _ FramedCValue.framed LawfulCValue.roundTrip _ _ _ _ ‹_› f
            (arr_bnd s.wf.1 $ebits:ident rfl)
        · exact (modify_of_not_lt _ _ _ (by rw [$size:ident]; assumption)).symm))
  elabAll elemCmds
  unless union do liftTermElabM <| addElemDisjointLemmas self gs cap
  let (beforeCast, afterCast) ← extDecls name gs wfZero small sizeLit bitsLit backingLean
    (if words then some (wordsTy, capLit) else none)
  if union then
    -- Members that overlap do not determine a union, so there is no extensionality; converting
    -- well-formed storage copies it unchanged.
    let x := mkIdent `x
    let h := mkIdent `h
    elabAll #[← `(public theorem $(sub "cast_self") ($x : $storage) ($h : $wfName $x) :
        (CCast.cast $x : $name) = ⟨$x, $h⟩ := by
      show $(sub "ofRaw") $x = _
      unfold $(sub "ofRaw"):ident
      congr 1
      exact bits_copy_self $unionBits $zero $x $capZero ($h).1 rfl
        (fun _ hm => by unfold $inMemberName:ident at hm; omega)
        $(← `(fun $j:ident hj _ => $(← allZero (← `(0)) capLit) $j (Nat.zero_le _) (by omega)))
        ($h).2)]
  else
    liftTermElabM <| addStorageExt self gs cap
    elabAll beforeCast
    liftTermElabM <| addCastSelf self gs cap
  if small || words then liftTermElabM <| addAboveLemma self gs (8 * size)
  -- `S.x_read`: member `x` of a `S` read from other storage is read straight from that storage,
  -- as C reads `s.a.x` for a member `a` of type `S`.
  let (st, o, h) := (mkIdent `st, mkIdent `o, mkIdent `h)
  let raw ← if small then `((CBitField.ofBits 64 (CStorage.readBits $st $o $bitsLit) : $storage))
    else if words then `(copyBits $zero 0 $st $o ($sizeLit * 8) (($sizeLit + 7) / 8))
    else `(ByteArray.mk ((arrayValue (inferInstance : CValue UInt8) $sizeLit).read $st $o))
  let rawCap ← if small || words then `(rfl) else `(capacity_bytes_read $sizeLit $st $o)
  let rawBound ← if small || words then `(Nat.le_of_ble_eq_true rfl)
    else `(by rw [capacity_bytes_read]; decide)
  let zeroBound ← if small || words then `(Nat.le_of_ble_eq_true rfl)
    else `(by rw [capacity_zeroBytes]; decide)
  let mut readCmds := #[]
  for g in gs do
    let x := g.m.name
    let framed := sub s!"framed_{x}"
    let fromRaw ← if small then
        `(read_of_word $framed $bitsLit rfl
            $(mkCIdent (.str `CStyle s!"readBit_ofBits_{backingLean}")) rfl (fun _ => rfl) $st $o
            $(g.off) rfl $h)
      else if words then `(read_of_copied $framed $sizeLit $zero rfl $st $o $(g.off) rfl $h)
      else `(read_of_bytes $framed $sizeLit $st $o $(g.off) rfl $h)
    -- A union's conversion copies the bits once more.
    let proof ← if union then
        `((read_of_unionCopy $framed $unionBits $zero $raw $zeroBound
            $rawBound $(g.off) rfl).trans $fromRaw)
      else `(($(sub s!"{x}_ofRaw") $raw $rawCap).trans $fromRaw)
    let W := if small then bitsLit else numLit (8 * size)
    readCmds := readCmds.push (← `(
      public theorem $(sub s!"{x}_read") {σ : Type} [CStorage σ] [LawfulCStorage σ] ($st : σ)
          ($o : Nat) ($h : $o + $W ≤ capacity $st) :
          $(sub x) (CValue.read $st $o : $name) = ($(g.val)).read $st ($o + $(g.off)) :=
        $proof))
  elabAll readCmds
  elabAll (← pathReadLemmas (← getEnv) name layout capLit)
  structTail afterCast name self layout members typedef kw tag small size backingC storage zero
    packed words
where
  elabAll (cmds : Array (TSyntax `command)) : CommandElabM Unit := elabCmds cmds
  mkOr (ts : Array Term) : CommandElabM Term := do
    let some last := ts.back? | `(False)
    ts.pop.foldrM (fun t acc => `($t ∨ $acc)) last

@[command_elab cdeclCmd] meta def elabCStructCmd : CommandElab := fun stx => do
  let d := normalizeNames stx[0]
  -- C completes a struct declared without members; here its pointers are already handles.
  let names := if d.isOfKind ``dStruct then #[d[3]]
    else if d.isOfKind ``dTypedefStruct then #[d[10]] ++ (optional? d[5]).toArray else #[]
  for x in names do
    let some n ← (try some <$> liftCoreM (resolveGlobalConstNoOverload x) catch _ => pure none)
      | continue
    if (← liftTermElabM (incompleteType? (mkConst n))).isSome then
      throwErrorAt x "`{x.getId}` was declared incomplete, so pointers to it are handles: it cannot be given members"
  if d.isOfKind ``dStruct then
    let packed ← liftMacroM <| packedAttr #[d[2], d[7]] #[d[0]]
    elabCStruct ⟨d[3]⟩ packed (d[5].getArgs.map parseField) (union := firstAtom? d[1] == some "union")
  else if d.isOfKind ``dTypedefStruct then
    let packed ← liftMacroM <| packedAttr #[d[4], d[9]] #[d[0], d[2], d[11]]
    elabCStruct ⟨d[10]⟩ packed (d[7].getArgs.map parseField) (some ((optional? d[5]).map (⟨·⟩)))
      (union := firstAtom? d[3] == some "union")
  else throwUnsupportedSyntax

/-! ## Member access -/

inductive Step where
  | field (name : Ident)
  | index (i : Term)
  /-- `*`: through a pointer; nothing for a reference, which is already the value. `ref` is the
  expression it comes from, for errors. -/
  | deref (ref : Syntax)

meta def parseStep (s : Syntax) : Step :=
  let s := if s.getNumArgs == 1 then s[0] else s
  if s.isToken "^" || s[0].isToken "^" then .deref s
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
  /-- The path's name in its read lemma, `top_x_elem_y` (see `pathReadLemmas`). -/
  path : String
  /-- Whether the path goes into a member of a union (see `throughUnion`). -/
  viaUnion : Bool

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
    { offset := m.offset, dynamic := #[], guards := #[], member := m, isElement := false, top := m,
      path := m.name, viaUnion := false }
  let mut rest := rest
  repeat
    match rest, place with
    | .index i :: rest', { member := { count := some n, .. }, isElement := false, .. } =>
      let i' ← `(($i : Nat))
      let bits := Syntax.mkNumLit (toString place.member.bits)
      place := { place with dynamic := place.dynamic.push (← `(elemOffset $i' $bits)),
                            guards := place.guards.push (← `(decide ($i' < $(Syntax.mkNumLit (toString n))))),
                            isElement := true, path := place.path ++ "_elem" }
      rest := rest'
    | .field f :: rest', _ =>
      if place.member.count.isSome && !place.isElement then break
      let some inner := getLayout? env place.member.type | break
      let some m := inner.members.find? (·.name == f.getId.toString)
        | throwErrorAt f "no member `{f.getId}`"
      -- Into a member of a union: the struct itself, or a member on the way.
      let viaUnion := place.viaUnion || layout.isUnion || inner.isUnion
      place := { place with offset := place.offset + m.offset, member := m, isElement := false,
                            path := place.path ++ "_" ++ m.name, viaUnion }
      rest := rest'
    | _, _ => break
  return (some place, rest)

/-- How the place `p` is stored. -/
meta def Place.value (p : Place) : TermElabM Term := memberValue p.member p.isElement

/-- Reads the place `p` of the struct `s`. -/
meta def readPlace (s : Term) (p : Place) : TermElabM Term := do
  let read ← `(($(← p.value)).read ($s).storage $(← p.offsetTerm))
  let read ← if p.viaUnion then `(throughUnion $(Syntax.mkStrLit p.path) $read) else pure read
  match ← p.guard? with
  | some g => `(if $g then $read else default)
  | none => return read

meta def layoutOf? (e : Expr) : TermElabM (Option (Name × Layout)) := do
  let ty ← whnfR (← instantiateMVars (← inferType e))
  let .const n _ := ty.getAppFn | return none
  return (getLayout? (← getEnv) n).map (n, ·)

/-- The type a pointer `e` points to (`CPtr`). -/
meta def pointee? (e : Expr) : TermElabM (Option Expr) := do
  ptrTarget? (← inferType e)

meta def isPointer (e : Expr) : TermElabM Bool := return (← pointee? e).isSome

/-- Fails if `e` is a handle (`CHandle`), which has no object behind it to read or write. -/
meta def checkNotHandle (e : Expr) : TermElabM Unit := do
  let ty ← instantiateMVars (← inferType e)
  if ← isHandle ty then
    throwError "`{e}` is a pointer to an incomplete struct, a handle: it cannot be dereferenced or subscripted"

/-! ## Fixed arrays

A local array of scalars, `uint32_t a[256]`, is under a compiler with `@[unboxed_array]` a structure
of its elements, `data : Array uint32_t` with `data.size = 256`, which that compiler keeps as their
bytes, as C keeps the array, instead of an array object of boxed elements. Its meaning is the
array. A structure is declared per element type and length a module uses. -/

/-- The fixed array of `n` `elem`s, if `elem` is a scalar and the compiler supports them. -/
meta def fixedArrayName? (elem : Expr) (n : Nat) : MetaM (Option Name) := do
  unless isAttribute (← getEnv) `unboxed_array do return none
  let .const c [] ← whnfR elem | return none
  -- Scalars, and structs passed by value (typed structs on a compiler with `unboxed_struct`).
  unless [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``Int8, ``Int16, ``Int32, ``Int64, ``Float,
      ``Float32, ``Bool].contains c ||
      (getLayout? (← getEnv) c).any (·.repr == "sstruct") do return none
  if n == 0 then return none
  return some ((← getMainModule) ++ Name.mkSimple s!"_cstyle_{c.toString.replace "." "_"}_{n}")

/-- The value of the `Nat` term `t`, if Lean can compute it. -/
meta def evalLength? (t : Term) : TermElabM (Option Nat) := do
  let e ← elabTermEnsuringType t (some (mkConst ``Nat))
  synthesizeSyntheticMVarsNoPostponing
  let r ← withTransparency .all <| whnf (← instantiateMVars e)
  return r.rawNatLit? <|> r.nat?

/-- The fixed array a local array of `n` `elem`s is, if any. -/
meta def localFixedArray? (elem n : Term) : TermElabM (Option Name) := do
  let some k ← evalLength? n | return none
  let some name ← fixedArrayName? (← elabType elem) k | return none
  return if (← getEnv).contains name then some name else none

/-- The C index `CIndex.toNat x` as a `USize`, when `x` is a `uint8_t` … `uint32_t` or `size_t`, whose
values are all `USize`s on every platform. -/
meta def usizeIndex? (i : Term) : TermElabM (Option Term) := do
  -- The index arrives as `CIndex.toNat x`, quoted in `CStyle.Syntax` (so with macro scopes).
  unless i.raw.isOfKind ``Lean.Parser.Term.app &&
      [`CIndex.toNat, ``CIndex.toNat].contains i.raw[0].getId.eraseMacroScopes &&
      i.raw[1].getNumArgs == 1 do
    return none
  let x : Term := ⟨i.raw[1][0]⟩
  let ty ← whnfR (← instantiateMVars (← inferType (← elabTerm x none)))
  if ty.isConstOf ``USize then return some x
  if [``UInt8, ``UInt16, ``UInt32].any ty.isConstOf then return some (← `(($x).toUSize))
  return none

/-- The fixed array whose value `e` is, if it is one. -/
meta def fixedArrayOf? (e : Expr) : MetaM (Option Name) := do
  let .const c [] ← whnfR (← instantiateMVars (← inferType e)) | return none
  let cstyleArray := match c with | .str _ last => last.startsWith "_cstyle_" | _ => false
  if isAttribute (← getEnv) `unboxed_array && cstyleArray &&
      (← getEnv).contains (c ++ `get) then return some c
  return none

/-- A proof of the `i.toNat < n` that `fn`'s argument after `s` and `u` takes, by `c_bounds`
from the hypotheses in scope, with the index as elaborated for it (the access uses that one,
since elaborating `u` again would leave its literals to unify with the proof's); `none` when it
fails, and the access checks the index instead. -/
meta def boundProof? (fn : Ident) (s u : Term) : TermElabM (Option (Term × Term)) := do
  -- The index's literals and casts settled first, so that the goal has no metavariables.
  let ue ← withSynthesize (elabTermEnsuringType u (some (mkConst ``USize)))
  let u ← exprToSyntax (← instantiateMVars ue)
  let partial_ ← elabTerm (← `($fn $s $u)) none
  let .forallE _ goal _ _ ← whnfR (← instantiateMVars (← inferType partial_)) | return none
  if goal.hasExprMVar then return none
  -- The conditions in scope (`h : c = true`), as premises of their own: later code may depend on
  -- a hypothesis (through a proof an earlier access used), and `simp` does not rewrite those.
  let mut hyps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Eq 3 && ty.appArg!.isConstOf ``Bool.true && !ty.hasExprMVar then
      hyps := hyps.push d.toExpr
  let premised ← instantiateMVars (← hyps.foldrM (init := goal) fun h acc => do
    mkArrow (← instantiateMVars (← inferType h)) acc)
  -- Local definitions, such as `uint32_t i = y * 32 + x;`, as what they are: the bounds are on
  -- their parts. The loop's variables become projections of its state, the same in the goal and
  -- the conditions.
  -- A local's value may hold literals whose type waits on default instances (`uint32_t j = i &
  -- 7;`), unassigned until elaboration ends; settled here, as they would be then.
  let premised ← zetaReduce premised
  let premised ← if premised.hasExprMVar then
      (do synthesizeSyntheticMVarsUsingDefault; instantiateMVars premised) <|> pure premised
    else pure premised
  if premised.hasExprMVar then return none
  -- Proved closed, over the variables it mentions as plain ones: in the function's context they
  -- are `let`s of the loop's state, which the tactics would otherwise unfold.
  let fvs := (collectFVars {} premised).fvarIds
  let lctx ← getLCtx
  let fvs := fvs.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index
  let closed ← fvs.foldrM (init := premised) fun fv acc => do
    let d := lctx.get! fv
    return .forallE d.userName d.type (acc.abstract #[.fvar fv]) .default
  if closed.hasFVar then return none
  let saved ← saveState
  try
    let pf ← withLCtx {} {} do
      let mvar ← mkFreshExprMVar closed
      let goals ← Lean.Elab.Tactic.run mvar.mvarId!
        (Lean.Elab.Tactic.evalTactic (← `(tactic| (intros; c_bounds))))
      unless goals.isEmpty do throwError "unproved"
      instantiateMVars mvar
    if pf.hasExprMVar then saved.restore; return none
    -- A theorem of its own, which elaboration does not unfold: `omega`'s proofs of the wrapping
    -- arithmetic reduce slowly.
    let thm ← mkAuxTheorem closed pf
    return some (u, ← exprToSyntax (mkAppN thm (fvs.map Expr.fvar ++ hyps)))
  catch _ =>
    saved.restore
    return none

/-- Whether `e` is a C array parameter, of a type the function takes as a `CArray`. -/
meta def isCArrayParam (e : Expr) : TermElabM Bool := do
  let ty ← whnfR (← instantiateMVars (← inferType e))
  -- An array parameter's storage, or a heap array kept unboxed (`CHeapArray`).
  return ty.isFVar || (!ty.isAppOfArity ``Array 1 && (← heapArrElem? ty).isSome)

@[command_elab cFixedArrayCmd] meta def elabFixedArrayCmd : CommandElab := fun stx => do
  let some (name, n, bytes) ← liftTermElabM do
      let some n ← evalLength? ⟨stx[2]⟩ | return none
      let elem ← elabType stx[1]
      let some name ← fixedArrayName? elem n | return none
      let bytes := match ← whnfR elem with
        | .const c [] => c == ``UInt8 || c == ``Int8
        | _ => false
      return some (name, n, bytes)
    | return
  if (← getEnv).contains name then return
  let id := mkIdent name
  let ty : Term := ⟨stx[1]⟩
  let nLit := Syntax.mkNumLit (toString n)
  let sub (s : Name) := mkIdent (name ++ s)
  elabCommand (← `(/-- $(mkDocComment s!"{n} elements, kept as their bytes."):docComment -/
    @[unboxed_array] public structure $id where
      data : Array $ty
      size_eq : data.size = $nLit))
  for cmd in #[
      ← `(@[expose, inline] public def $(sub `get) (a : $id) (i : Nat) : $ty :=
            if h : i < $nLit then a.data[i]'(by rw [a.size_eq]; exact h) else a.data[i]!),
      ← `(@[expose, inline] public def $(sub `set) (a : $id) (i : Nat) (v : $ty) : $id :=
            if h : i < $nLit then ⟨a.data.set i v (by rw [a.size_eq]; exact h), by simp [a.size_eq]⟩
            else a),
      ← `(@[expose, inline] public def $(sub `modify) (a : $id) (i : Nat) (f : $ty → $ty) : $id :=
            a.set i (f (a.get i))),
      -- Not inlined: once a fixed array is its constructor, reads of its `data` simplify to the
      -- `Array`, a boxed one, and a constant table is no longer a fixed array.
      ← `(@[expose, noinline] public def $(sub `ofArray) (xs : Array $ty) : $id :=
            ⟨Array.ofFn (n := $nLit) fun j => xs[j.val]?.getD default, by simp⟩),
      -- With a `USize` index, as a `uint32_t` or `size_t` C index is: compared and converted
      -- without `Nat`, which would box it.
      ← `(@[expose, inline] public def $(sub `getU) (a : $id) (i : USize) : $ty :=
            if h : i < $nLit then a.data.uget i (by rw [a.size_eq]; simpa [USize.lt_iff_toNat_lt] using h)
            -- What `get` reads out of bounds, without the `Nat` index and `Array` it would build.
            else default),
      ← `(@[expose, inline] public def $(sub `setU) (a : $id) (i : USize) (v : $ty) : $id :=
            if h : i < $nLit then
              ⟨a.data.uset i v (by rw [a.size_eq]; simpa [USize.lt_iff_toNat_lt] using h),
                by simp [a.size_eq]⟩
            -- What `set` does out of bounds, without the `Nat` index.
            else a),
      ← `(@[expose, inline] public def $(sub `modifyU) (a : $id) (i : USize) (f : $ty → $ty) : $id :=
            a.setU i (f (a.getU i))),
      ← `(@[simp] public theorem $(sub `getU_eq) (a : $id) (i : USize) : a.getU i = a.get i.toNat := by
            unfold $(sub `getU):ident $(sub `get):ident
            by_cases h : i < $nLit
            · have h' : i.toNat < $nLit := by simpa [USize.lt_iff_toNat_lt] using h
              simp [h, h', Array.uget]
            · have h' : ¬ i.toNat < $nLit := by simpa [USize.lt_iff_toNat_lt] using h
              simp [h, h', a.size_eq]),
      ← `(@[simp] public theorem $(sub `setU_eq) (a : $id) (i : USize) (v : $ty) :
            a.setU i v = a.set i.toNat v := by
            unfold $(sub `setU):ident $(sub `set):ident
            by_cases h : i < $nLit
            · have h' : i.toNat < $nLit := by simpa [USize.lt_iff_toNat_lt] using h
              simp [h, h', Array.uset]
            · have h' : ¬ i.toNat < $nLit := by simpa [USize.lt_iff_toNat_lt] using h
              simp [h, h']),
      ← `(@[simp] public theorem $(sub `modifyU_eq) (a : $id) (i : USize) (f : $ty → $ty) :
            a.modifyU i f = a.modify i.toNat f := by
            simp [$(sub `modifyU):ident, $(sub `modify):ident]),
      -- With the index proved in bounds (`c_bounds`): no check, as C has none.
      ← `(@[expose, inline] public def $(sub `getUP) (a : $id) (i : USize) (h : i.toNat < $nLit) : $ty :=
            a.data.uget i (by rw [a.size_eq]; exact h)),
      ← `(@[expose, inline] public def $(sub `setUP) (a : $id) (i : USize) (v : $ty)
            (h : i.toNat < $nLit) : $id :=
            ⟨a.data.uset i v (by rw [a.size_eq]; exact h), by simp [a.size_eq]⟩),
      ← `(@[expose, inline] public def $(sub `modifyUP) (a : $id) (i : USize) (f : $ty → $ty)
            (h : i.toNat < $nLit) : $id :=
            a.setUP i (f (a.getUP i h)) h),
      ← `(@[simp] public theorem $(sub `getUP_eq) (a : $id) (i : USize) (h : i.toNat < $nLit) :
            a.getUP i h = a.get i.toNat := by
            simp [$(sub `getUP):ident, $(sub `get):ident, h, Array.uget]),
      ← `(@[simp] public theorem $(sub `setUP_eq) (a : $id) (i : USize) (v : $ty)
            (h : i.toNat < $nLit) : a.setUP i v h = a.set i.toNat v := by
            simp [$(sub `setUP):ident, $(sub `set):ident, h, Array.uset]),
      ← `(@[simp] public theorem $(sub `modifyUP_eq) (a : $id) (i : USize) (f : $ty → $ty)
            (h : i.toNat < $nLit) : a.modifyUP i f h = a.modify i.toNat f := by
            simp [$(sub `modifyUP):ident, $(sub `modify):ident]),
      ← `(public instance : Inhabited $id := ⟨$(sub `ofArray) #[]⟩),
      ← `(public instance : Coe $id (Array $ty) := ⟨(·.data)⟩),
      ← `(public instance : Coe (Array $ty) $id := ⟨$(sub `ofArray)⟩),
      -- A string's length, by C's `strnlen` where the compiler has `c_call`. Not inlined, which
      -- would replace the call with the loop.
      ← if bytes && isAttribute (← getEnv) `c_call then
          `(@[noinline, c_call $(mkIdent `strnlen)] public def $(sub `strnlen) (a : $id) (n : USize) : USize :=
              strnlenBy $(sub `getU) (fun _ => $nLit) a n)
        else
          `(@[expose, inline] public def $(sub `strnlen) [BEq $ty] [OfNat $ty 0] (a : $id) (n : USize) :
              USize :=
              strnlenBy $(sub `getU) (fun _ => $nLit) a n),
      -- Comparisons of byte arrays, by C's `memcmp` and `strncmp` likewise.
      ← if bytes && isAttribute (← getEnv) `c_call then
          `(@[noinline, c_call $(mkIdent `memcmp)] public def $(sub `memcmp) (a b : $id) (n : USize) :
              int32_t :=
              bytesCmpBy false $(sub `getU) (fun _ => $nLit) a b n)
        else
          `(@[expose, inline] public def $(sub `memcmp) [CByte $ty] (a b : $id) (n : USize) : int32_t :=
              bytesCmpBy false $(sub `getU) (fun _ => $nLit) a b n),
      ← if bytes && isAttribute (← getEnv) `c_call then
          `(@[noinline, c_call $(mkIdent `strncmp)] public def $(sub `strncmp) (a b : $id) (n : USize) :
              int32_t :=
              bytesCmpBy true $(sub `getU) (fun _ => $nLit) a b n)
        else
          `(@[expose, inline] public def $(sub `strncmp) [CByte $ty] (a b : $id) (n : USize) : int32_t :=
              bytesCmpBy true $(sub `getU) (fun _ => $nLit) a b n),
      ← `(public instance : CArray $id $ty :=
            ⟨$(sub `get), $(sub `modify), $(sub `getU), $(sub `modifyU), (·.data), fun _ => $nLit,
              fun s n => $(sub `strnlen) s n, fun a b n => $(sub `memcmp) a b n,
              fun a b n => $(sub `strncmp) a b n⟩),
      -- As a member of a typed struct: its elements, stored as an array member is.
      ← `(public theorem $(sub `data_ofArray) (xs : Array $ty) (h : xs.size = $nLit) :
            ($(sub `ofArray) xs).data = xs := by
            apply Array.ext
            · simp [$(sub `ofArray):ident, h]
            · intro i h1 h2
              simp [$(sub `ofArray):ident, Array.getElem?_eq_getElem h2]),
      ← `(public theorem $(sub `ofArray_data) (a : $id) : $(sub `ofArray) a.data = a := by
            cases a with
            | mk d hd =>
              have := $(sub `data_ofArray) d hd
              simp only [$(sub `ofArray):ident] at this ⊢
              congr),
      ← `(public instance : CValue $id :=
            mapValue (arrayValue (inferInstance : CValue $ty) $nLit) (·.data) $(sub `ofArray)),
      ← `(open CStyle.FloatEq in
          public instance : DecidableEq $id := fun a b =>
            decidable_of_iff (a.data = b.data) (by cases a; cases b; simp)),
      ← `(public instance : Repr $id := ⟨fun a n => reprPrec a.data n⟩),
      ← `(@[simp] public theorem $(sub `data_size) (a : $id) : a.data.size = $nLit := a.size_eq),
      ← `(public instance : FaithfulCValue $id where
            framed := fixed_framed $nLit rfl _ _
            roundTrip := fixed_roundTrip $nLit _ _ (fun s => s.size_eq) $(sub `ofArray_data)
            zeroCanon := fixed_zeroCanon $nLit _ _ $(sub `data_ofArray))] do
    elabCommand cmd

@[term_elab cArrTy] meta def elabCArrTy : TermElab := fun stx _ => do
  match ← localFixedArray? ⟨stx[1]⟩ ⟨stx[2]⟩ with
  | some name => return mkConst name
  | none => elabType (← `(Array $(⟨stx[1]⟩)))

@[term_elab cArrMk] meta def elabCArrMk : TermElab := fun stx expected? => do
  match ← localFixedArray? ⟨stx[1]⟩ ⟨stx[2]⟩ with
  | some name => elabTermEnsuringType (← `($(mkIdent (name ++ `ofArray)) $(⟨stx[3]⟩))) expected?
  | none => elabTermEnsuringType stx[3] expected?

/-- A read of member `m`: a bit field's records its width, which C's arithmetic promotes by (see
`c_arith%`). -/
meta def bitFieldRead (m : Member) (e : Expr) : Expr :=
  if m.isBitField then .mdata (KVMap.empty.insert bitFieldKey (.ofNat m.bits)) e else e

/-- Fails on `*` of what is reached through a member or element and is not a pointer. Only the
variable a path starts from can be a reference, already the value (see `Step.deref`). -/
meta def checkDerefRoot (ref : Syntax) (root : Bool) : TermElabM Unit := do
  unless root do throwErrorAt ref "a member or element that is not a pointer cannot be dereferenced"

/-- Fails on `.f` of `base`, which has no C layout, where `base` is an array, a pointer or a scalar:
Lean's dot notation would otherwise give `x.toUInt64` of a scalar or `a.size` of an array a meaning
C does not have. A `lean struct` or `lean union` has its members looked up by Lean. -/
meta def checkHasMembers (base : Expr) (f : Ident) : TermElabM Unit := do
  let ty ← instantiateMVars (← inferType base)
  let m := f.getId.eraseMacroScopes
  if let .fvar x := ty then
    if let some h := structOfVar? (← getEnv) (← x.getUserName) then
      throwErrorAt f "`{m}` is no member: each provider decides what is in a `{h.name}`, and only the \
        header's calls say of it"
  if (← fixedArrayOf? base).isSome || (← isCArrayParam base) || (← whnfR ty).isAppOf ``Array then
    throwErrorAt f "an array has no members: `{m}` is not one"
  if ← isPointer base then
    throwErrorAt f "a pointer has no members: the member it points to is reached with `->`"
  if (← arithTy? ty).isSome then
    throwErrorAt f "`{ty}` is not a struct or union: it has no member `{m}`"
  if (← whnfR ty).isConstOf ``Bool then
    throwErrorAt f "`bool` is not a struct or union: it has no member `{m}`"

/-- `base` with the steps applied, as a C rvalue. `root` says whether `base` is the variable the
path starts from. -/
meta partial def elabPathRead (base : Expr) (steps : List Step) (root := true) :
    TermElabM Expr := do
  if steps.isEmpty then return base
  let s ← exprToSyntax base
  if steps matches .deref _ :: _ | .index _ :: _ then checkNotHandle base
  match steps with
  | .deref ref :: rest =>
    -- A reference is already the value; a pointer's object is read, zero for `NULL`.
    if ← isPointer base then
      return ← elabPathRead (← elabTerm (← `(CPtr.get $s)) none) rest false
    checkDerefRoot ref root
    return ← elabPathRead base rest false
  | .index _ :: _ =>
    if ← isPointer base then
      throwError "a pointer to one object cannot be subscripted; allocate an array with `calloc`"
  | _ => pure ()
  if let some (_, layout) ← layoutOf? base then
    -- A direct member reads through its getter, which keeps proof goals readable. So does every
    -- member of a typed struct, which is a field.
    if let .field f :: rest := steps then
      if rest.isEmpty || layout.isTyped then
        let e ← elabTerm (← `($s |>.$f:ident)) none
        if rest.isEmpty then
          if let some m := layout.members.find? (·.name == f.getId.eraseMacroScopes.toString) then
            return bitFieldRead m e
        return ← elabPathRead e rest false
    let (some place, rest) ← walk (← getEnv) layout steps
      | throwError "a struct can only be followed by `.member`"
    let e ← elabTerm (← readPlace s place) none
    if rest.isEmpty then return bitFieldRead place.member e
    return ← elabPathRead e rest false
  match steps with
  | .field f :: rest =>
    checkHasMembers base f
    elabPathRead (← elabTerm (← `($s |>.$f:ident)) none) rest false
  | .index i :: rest =>
    if let some arr ← fixedArrayOf? base then
      if let some u ← usizeIndex? i then
        if let some (u, pf) ← boundProof? (mkIdent (arr ++ `getUP)) s u then
          let e ← elabTerm (← `($(mkIdent (arr ++ `getUP)) $s $u $pf)) none
          return ← elabPathRead e rest false
        return ← elabPathRead (← elabTerm (← `($(mkIdent (arr ++ `getU)) $s $u)) none) rest false
      return ← elabPathRead (← elabTerm (← `($(mkIdent (arr ++ `get)) $s $i)) none) rest false
    if ← isCArrayParam base then
      if let some u ← usizeIndex? i then
        return ← elabPathRead (← elabTerm (← `(CArray.getU $s $u)) none) rest false
      return ← elabPathRead (← elabTerm (← `(CArray.get $s $i)) none) rest false
    elabPathRead (← elabTerm (← `($s[$i]!)) none) rest false
  | .deref _ :: rest => elabPathRead base rest
  | [] => return base

/-- `base` with the part the steps name replaced by `g` of it. -/
meta partial def elabPathUpdate (base : Expr) (steps : List Step) (g : Term) (root := true) :
    TermElabM Expr := do
  let ty ← instantiateMVars (← inferType base)
  let s ← exprToSyntax base
  if steps.isEmpty then
    -- `g` knowing the type it returns: a value stored through a pointer, `*p = A`, converts to
    -- it as one stored to a variable does.
    return (mkApp (← elabTermEnsuringType g (← mkArrow ty ty)) base).headBeta
  if steps matches .deref _ :: _ | .index _ :: _ then checkNotHandle base
  if let .deref ref :: rest := steps then
    -- A write through a pointer updates its object, and does nothing to `NULL`. The object is
    -- bound under a fresh name here and below: `g` is the user's value, and a local named `x`
    -- would capture a variable `x` in it.
    if let some α := ← pointee? base then
      let h ← withLocalDeclD (← mkFreshUserName `x) α fun x => do
        mkLambdaFVars #[x] (← elabPathUpdate x rest g false)
      return ← elabTermEnsuringType (← `(CPtr.modify $s $(← exprToSyntax h))) ty
    checkDerefRoot ref root
    return ← elabPathUpdate base rest g false
  -- A struct with C's layout: a member through `modify_f`, an element of an array member through
  -- `modifyElem_f`, both of which keep the struct's invariant. An element write is in place; a
  -- path into a nested struct reads it, updates it and writes it back.
  if let some (_, layout) ← layoutOf? base then
    if let [.field f] := steps then
      -- A bit field's new value is elaborated knowing the width it is stored to: C narrows an
      -- `int` result to a bit field narrower than `int` as to a narrower type (see `c_arith%`).
      if let some m := layout.members.find? (·.name == f.getId.eraseMacroScopes.toString) then
        if m.isBitField then
          let α ← inferType (← elabTerm (← `($s |>.$f:ident)) none)
          let g ← exprToSyntax (← elabTermEnsuringType g (← mkArrow α (bitFieldRead m α)))
          return ← elabTermEnsuringType (← `($s |>.$(modifyName f):ident $g)) ty
      return ← elabTermEnsuringType (← `($s |>.$(modifyName f):ident $g)) ty
    let (part, rest, mk) ← match steps with
      -- A typed struct's array member is a fixed array, updated through `modify_f` like any.
      | .field f :: .index i :: rest =>
        if layout.isTyped then
          pure (← `($s |>.$f:ident), .index i :: rest,
            fun (h : Term) => `($s |>.$(modifyName f):ident $h))
        else
          pure (← `(($s |>.$f:ident)[$i]!), rest,
            fun (h : Term) => `($s |>.$(mkIdentFrom f (.mkSimple s!"modifyElem_{f.getId}")):ident $i $h))
      | .field f :: rest =>
        pure (← `($s |>.$f:ident), rest, fun (h : Term) => `($s |>.$(modifyName f):ident $h))
      | _ => throwError "a struct can only be followed by `.member`"
    let partTy ← inferType (← elabTerm part none)
    let h ← withLocalDeclD (← mkFreshUserName `x) partTy fun x => do
      mkLambdaFVars #[x] (← elabPathUpdate x rest g false)
    return ← elabTermEnsuringType (← mk (← exprToSyntax h)) ty
  -- A `lean struct` or Lean array: update the part in place through `modify`.
  let (step, rest) ← match steps with
    | step :: rest => pure (step, rest)
    | [] => throwError "empty path"
  let part ← match step with
    | .field f => checkHasMembers base f; `($s |>.$f:ident)
    | .index i =>
      if let some arr ← fixedArrayOf? base then `($(mkIdent (arr ++ `get)) $s $i)
      else if ← isCArrayParam base then `(CArray.get $s $i)
      else `($s[$i]!)
    | .deref _ => return ← elabPathUpdate base rest g
  let partTy ← inferType (← elabTerm part none)
  let h ← withLocalDeclD (← mkFreshUserName `x) partTy fun x => do
    mkLambdaFVars #[x] (← elabPathUpdate x rest g false)
  let h ← exprToSyntax h
  let modified ← match step with
    | .field f => `($s |>.$(modifyName f):ident $h)
    | .index i =>
      match ← fixedArrayOf? base, ← usizeIndex? i with
      | some arr, some u =>
        match ← boundProof? (mkIdent (arr ++ `getUP)) s u with
        | some (u, pf) => `($(mkIdent (arr ++ `modifyUP)) $s $u $h $pf)
        | none => `($(mkIdent (arr ++ `modifyU)) $s $u $h)
      | _, u? =>
        if ← isCArrayParam base then
          match u? with
          | some u => `(CArray.modifyU $s $u $h)
          | none => `(CArray.modify $s $i $h)
        else `($s |>.modify $i $h)
    | .deref _ => pure h
  elabTermEnsuringType modified ty

/-- The variable a path starts from. `p.x.y` is one identifier: if `p` is a local variable, its
members follow; otherwise the name is resolved as usual. -/
meta partial def pathBase (base : Term) (steps : List Step) : TermElabM (Term × List Step) := do
  -- `c_path% (s.h) [j]` arrives parenthesized; without looking inside, `s.h[j]` would read all of
  -- `s.h` and index the copy.
  if base.raw.isOfKind ``Lean.Parser.Term.paren then
    return ← pathBase ⟨base.raw[1]⟩ steps
  if base.raw.isIdent && !base.raw.getId.hasMacroScopes then
    -- Split with each part's own source position: the unused-variable linter only counts a use
    -- whose syntax is original, and hovering over `p` then shows the variable.
    if let root :: fields@(_ :: _) := base.raw.identComponents then
      if (← getLCtx).findFromUserName? root.getId |>.isSome then
        return (⟨root⟩, fields.map (.field ⟨·⟩) ++ steps)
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
  if (getLayout? env n).any (·.isUnion) && vals.size > 1 then
    throwErrorAt stx "a union is initialized with one value, for its first member"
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

@[term_elab cUpdate] meta def elabCUpdate : TermElab := fun stx _ => do
  let (base, steps) ← pathBase ⟨stx[1]⟩ (stx[2].getArgs.map parseStep).toList
  let e ← elabPathUpdate (← elabTerm base none) steps ⟨stx[4]⟩
  -- The value bound before the assignment (`let rhs := ...`) waits for the type its use here
  -- gives it. Resumed now rather than at the end of the function: until then each later
  -- statement's binding would close over it, which grows with every statement.
  synthesizeSyntheticMVars (postpone := .yes)
  return e

end CStyle

end
