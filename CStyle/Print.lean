module

public meta import Lean.Elab.Command
public import CStyle.CSem
public meta import CStyle.CSem
public import CStyle.Implements
public meta import CStyle.Implements
public meta import CStyle.Header

/-!
# Printing implementations as C

`c_source% M` is a C file of the implementations in the module `M` and of the functions they call:
ordinary C, with no trace of Lean, which builds in a kernel module as in a program. It is the other
way to run an implementation, next to `c_glue%`, whose functions call the code Lean compiles.

Each function's C syntax, recorded where it was declared, is translated to a program of
`CStyle.CAst`, by C's own typing rules and not through the Lean definition, and that program is
printed. What the core defines and C does not is made explicit: an index that may be out of bounds
is tested, a shift count masked, a divisor compared with 0. Interval facts from the conditions
around an operation, and from the invariant a module's refinements prove where its implementations
begin, leave out the tests that cannot fail. `c_source_info%` lists each test it adds. Under
`set_option printed.strict true` where a function is declared, it adds none: each is an error
naming what C needs there, which the source then tests, proves with an `assert` its callers meet
or with the refinements' invariant, or spells as a function of `CStyle.Checked`. `strlen` stays
as the core reads it, at most the array: the source cannot show the zero C's would stop at.

A construct whose C would not mean what the core says is an error that names it.
-/

public section

namespace CStyle

open Lean Elab Term
open CStyle.CAst (Ty E S Fn)

namespace Print

/-! ### State -/

/-- What a C name in a function stands for. -/
meta inductive VarKind where
  | scalar
  /-- An array of `n` elements. An array parameter `T a[]` is a pointer to its first element, `n` a
  parameter after it. -/
  | array (n : CAst.Len)
  /-- A pointer parameter to a scalar: `x` is the pointer, `*x` the variable. -/
  | out
  deriving BEq, Inhabited

meta structure Var where
  c : String
  t : Ty
  kind : VarKind
  static : Bool := false
  isConst : Bool := false
  deriving Inhabited

/-- A function as its callers see it. -/
meta structure Callee where
  c : String
  /-- The result's type and its C spelling; `none` for `void`. -/
  ret : Option (Ty × String)
  /-- The parameters, as the function names them. -/
  params : Array Var
  /-- It writes nothing its caller can see, and calls nothing that does. -/
  pure : Bool
  /-- Its preconditions, over its parameters' names, which each call must be known to meet. -/
  pre : Array E := #[]
  deriving Inhabited

/-- A test or value the printer adds where the core defines what C does not: what the printed C
relies on the core's meaning for. -/
meta structure Guard where
  fn : String
  construct : String
  /-- `index`, `divisor`, `division overflow`, `shift count`, `strnlen bound` or
  `uninitialized`. -/
  kind : String
  /-- What C needs to hold there, as C; `none` for a variable not given a value where it is
  declared. -/
  needs : Option String
  /-- The array parameter whose length `needs` is about, which the source cannot name. -/
  unnamed : Option String := none
  /-- Why strict printing refuses it, where `needs` is false and no test can show it. -/
  never : Option String := none
  deriving Inhabited

/-- Why strict printing refuses the construct `g` is about: what the source must show. -/
meta def Guard.reason (g : Guard) : String :=
  let checked := ["divisor", "division overflow", "shift count"].contains g.kind
  if let some why := g.never then why else
  match g.needs, g.unnamed with
  | some c, some a =>
    let way := if g.kind == "index" then "index it with a constant, a mask or a bound from \
      `strnlen`" else "call `strlen`, which reads at most the array"
    s!"needs `{c}`, but the source cannot name the length of `{a}`: {way}"
  | some c, none =>
    s!"needs `{c}`, which the printer cannot show: test it first\
      {if checked then ", or call a function of `CStyle.Checked`" else ""}"
  | none, _ => "needs a value where it is declared: C leaves the variable indeterminate, and the \
      core reads 0"

meta structure PrintState where
  /-- The modules printed. -/
  mods : Array Name := #[]
  fns : Array Fn := #[]
  callees : Std.HashMap (Name × Name) Callee := {}
  /-- Functions being translated, to find recursion. -/
  open_ : Array (Name × Name) := #[]
  /-- Functions called by another before they are defined, which therefore need a prototype. -/
  forward : Array (Name × Name) := #[]
  /-- By module and name. -/
  statics : Std.HashMap (Name × Name) Var := {}
  staticDecls : Array String := #[]
  /-- Why each static variable of the modules that cannot be printed is refused, by module and
  name. -/
  staticRefusals : Std.HashMap (Name × Name) String := {}
  /-- The static variables' initial values. -/
  globals : CAst.Globals := {}
  consts : Array (Name × String × String) := #[]
  /-- Each `extern` called: its name, prototype, result and parameters. -/
  externs : Array (String × String × Option (Ty × String) × Array Var) := #[]
  /-- The types used, for their declarations. -/
  types : Array Name := #[]
  /-- Names functions declare, which no macro may share. -/
  locals : Std.HashSet String := {}
  /-- The structs and unions used, by the name of the declaration with their layout. -/
  aggs : Std.HashMap Name Ty := {}
  /-- Their layouts, by C spelling. -/
  layouts : Std.HashMap String Layout := {}
  /-- Their members' names, which no macro may share either. -/
  members : Std.HashSet String := {}
  /-- The element types of the arrays `E.strnlen` reads, whose functions the file defines. -/
  strnlens : Array Ty := #[]
  /-- The tests and values the printer adds where the core defines what C does not. -/
  guards : Array Guard := #[]
  /-- The functions the file exports, which C calls: those `printFns` is given. -/
  exported : Array CSource := #[]
  /-- What holds where each implementation of a module begins, by module (`invariantOf`). -/
  invariants : Std.HashMap Name (Array E) := {}

/-- What is known of a function's variables, by their C names. -/
meta structure Facts where
  /-- The values a variable is known to have: between the two. -/
  ranges : Std.HashMap String (Int × Int) := {}
  /-- The pairs `(x, y)` of variables where `x < y`: an index below an array parameter's length,
  which no interval shows. -/
  below : Std.HashSet (String × String) := {}
  deriving Inhabited

meta def Facts.getD (f : Facts) (x : String) (r : Int × Int) : Int × Int := f.ranges.getD x r

/-- `f` where `x` is known to be in `r`. -/
meta def Facts.insert (f : Facts) (x : String) (r : Int × Int) : Facts :=
  { f with ranges := f.ranges.insert x r }

/-- `f` without what it knows of `x`, for a write to it. -/
meta def Facts.erase (f : Facts) (x : String) : Facts :=
  { ranges := f.ranges.erase x, below := f.below.filter fun (a, b) => a != x && b != x }

/-- `f` without what it knows of the variables not kept. -/
meta def Facts.filter (f : Facts) (keep : String → Bool) : Facts :=
  { ranges := f.ranges.filter fun x _ => keep x, below := f.below.filter fun (a, b) => keep a && keep b }

meta structure FnState where
  src : CSource
  ret : Option (Ty × String) := none
  vars : Std.HashMap Name Var := {}
  /-- The C names declared in the C scopes around here. -/
  visible : Std.HashSet String := {}
  facts : Facts := {}
  /-- Statements that go before the one being translated. -/
  pre : Array S := #[]
  /-- The steps of the `for` whose body this is, with the variables and facts of its line, where
  they are made at the end of the body and before each `continue` instead of in the line. -/
  steps : Option (Array Syntax × Std.HashMap Name Var × Facts) := none
  /-- The facts where the innermost loop goes back to its top: at the end of its body and at each
  `continue`, before a `for`'s steps. -/
  edges : Array Facts := #[]
  /-- The facts at each `break` of the innermost loop. -/
  breaks : Array Facts := #[]

meta abbrev PrintM := StateRefT PrintState TermElabM
meta abbrev FnM := StateRefT FnState PrintM

meta instance : Inhabited (FnM α) := ⟨throwError "unreachable"⟩

/-- The text of `s`, for a message. -/
meta def stxText (s : Syntax) : String := " ".intercalate (cTokens s)

meta def isChar (t : Syntax) : Bool := t.isOfKind ``tyName && t[0].getId == `char

/-- The type `t` as the printed C spells it: `char` as `int8_t`, which it is in the core. -/
meta def tyText (t : Syntax) : String := if isChar t then "int8_t" else stxText t

/-- A construct the printer refuses: the function it is in and its text, unless it is about the
whole file, and why. -/
meta structure Refusal where
  fn : Option String := none
  construct : Option String := none
  reason : String

/-- The tag of a refusal's message. The components after it are the refusal's, `""` for none: a
refusal is told apart from the printer's other errors, which are failures (see `c_source_info%`). -/
meta def refusalTag : Name := `CStyle.Print.refusal

/-- Throws the refusal `r`. -/
meta def throwRefusal (r : Refusal) : TermElabM α := do
  let text := match r.fn, r.construct with
    | some f, some c => s!"cannot print `{f}` as C: `{c}`: {r.reason}"
    | some f, none => s!"cannot print `{f}` as C: {r.reason}"
    | _, _ => s!"cannot print as C: {r.reason}"
  let tag := ((refusalTag.str (r.fn.getD "")).str (r.construct.getD "")).str r.reason
  throwError (MessageData.tagged tag text)

/-- The refusal the exception `e` is, if it is one. -/
meta def refusalOf? (e : Exception) : Option Refusal :=
  match e with
  | .error _ m => go m
  | .internal .. => none
where
  go : MessageData → Option Refusal
    | .tagged (.str (.str (.str t f) c) why) m =>
      if t == refusalTag then
        some { fn := if f.isEmpty then none else f, construct := if c.isEmpty then none else c,
               reason := why }
      else go m
    | .withContext _ m | .withNamingContext _ m => go m
    | _ => none

/-- An error about `s` in the function being printed. Its position is in the file that declared
it, so the message quotes it. -/
meta def refuse (s : Syntax) (why : String) : FnM α := do
  throwRefusal { fn := toString (← get).src.name, construct := stxText s, reason := why }

/-- Records the guard of `kind` the printer adds to `s`, where C needs `needs`, about the length
of the array parameter `unnamed` if given. -/
meta def guard (s : Syntax) (kind : String) (needs : Option String) (unnamed : Option String := none)
    (never : Option String := none) : FnM Unit := do
  let fn := toString (← get).src.name
  modifyThe PrintState fun st =>
    { st with guards := st.guards.push { fn, construct := stxText s, kind, needs, unnamed, never } }

meta def seqOf (ss : Array S) : S :=
  if ss.isEmpty then .skip else ss.pop.foldr (fun a b => .seq a b) ss.back!

/-! ### Types -/

/-- In the scope the function was declared in. -/
meta def inScope (src : CSource) (x : TermElabM α) : TermElabM α :=
  withTheReader Core.Context (fun c => { c with currNamespace := src.ns, openDecls := src.opens }) x

/-! ### Structs and unions -/

/-- Which bytes of a value of the type `n` hold its members, rather than padding. A scalar's are
all its bytes: `#[]`, read with `getD true`. -/
meta partial def dataBytes (env : Environment) (n : Name) : Array Bool :=
  match getLayout? env (resolveType env n) with
  | none => #[]
  | some l => l.members.foldl (init := Array.replicate l.size false) fun mask m =>
    let set (mask : Array Bool) (j : Nat) := if j < mask.size then mask.set! j true else mask
    if m.isBitField then
      (List.range ((m.offset + m.bits + 7) / 8 - m.offset / 8)).foldl
        (fun mask j => set mask (m.offset / 8 + j)) mask
    else
      let sub := dataBytes env m.type
      let size := m.bits / 8
      (List.range (size * m.count.getD 1)).foldl (fun mask j =>
        if sub[j % size]?.getD true then set mask (m.offset / 8 + j) else mask) mask

/-- The bytes a member takes up from the byte it starts in: an array's elements', and those a bit
field touches. -/
meta def _root_.CStyle.Member.extent (m : Member) : Nat :=
  if m.isBitField then (m.offset % 8 + m.bits + 7) / 8 else m.bits / 8 * m.count.getD 1

/-- Whether byte `j` of the member `m`, below its extent, holds data rather than padding. -/
meta def memberData (env : Environment) (m : Member) : Nat → Bool :=
  let sub := dataBytes env m.type
  fun j => m.isBitField || sub[j % (m.bits / 8)]?.getD true

/-- Whether the member `m` of the union `l` holds every byte that one of its members holds. Clang
leaves the bytes of a static union outside the member initialized `undef`, so a static is given
through such a member. -/
meta def coversUnion (env : Environment) (l : Layout) (m : Member) : Bool :=
  let data := memberData env m
  (List.range l.size).all fun j =>
    (j < m.extent && data j) || l.members.all fun k => !(j < k.extent && memberData env k j)

/-- The struct or union the type `n` names, after checking that the printed C gives its bytes the
values the core does. A store to a member of a union leaves the bytes outside it as they were: GCC
and Clang do, although ISO C leaves them unspecified (C11 6.2.6.1p7), and the printed C relies on
it. But they leave a struct's padding unspecified where the core has zeros: a union where one
member's padding lies under another member's value is refused. -/
meta partial def aggTy (s : Syntax) (n : Name) : FnM Ty := do
  let env ← getEnv
  let r := resolveType env n
  if let some t := (← getThe PrintState).aggs[r]? then return t
  let some l := getLayout? env r |
    refuse s s!"`{n}` has no C layout: it is a `lean struct`, or holds pointers"
  if l.cType.isEmpty then refuse s s!"`{n}` has no C spelling"
  let mut unions := l.isUnion
  for m in l.members do
    if (getLayout? env (resolveType env m.type)).isSome then
      if let .agg _ u ← aggTy s m.type then unions := unions || u
  if l.isUnion then
    let masks := l.members.map (memberData env)
    for (m, i) in l.members.zipIdx do
      for (m', k) in l.members.zipIdx do
        if i == k || m.isBitField then continue
        if (List.range (min m.extent m'.extent)).any fun j => !masks[i]! j && masks[k]! j then
          refuse s s!"in `{l.cType}`, the padding of `{m.name}` lies under `{m'.name}`: C leaves \
            padding unspecified, where the core has zeros"
  let t := Ty.agg l.cType unions
  modifyThe PrintState fun st => { st with
    aggs := st.aggs.insert r t, layouts := st.layouts.insert l.cType l, members := l.members.foldl (·.insert ·.name) st.members }
  return t

meta def layoutOf (t : Ty) : FnM Layout := do
  let some l := (← getThe PrintState).layouts[t.c]? | throwError "unreachable: no layout for `{t.c}`"
  return l

/-- The type of the member `m`. -/
meta def memberTy (s : Syntax) (m : Member) : FnM Ty := do
  if let some ty ← tyOfLean? (Lean.mkConst m.type) then return ty
  if (scalarOfName? (resolveType (← getEnv) m.type)).isSome then
    refuse s "floating-point types are not supported"
  aggTy s m.type

/-- The alignment of `t`, in bytes. -/
meta def alignOf (t : Ty) : FnM Nat := do
  if t.isAgg then return (← layoutOf t).align
  return max 1 (t.bits / 8)

/-- The C type `t` with `stars` pointers, and its spelling. `none` for `void`. -/
meta def transTy (t : Syntax) (stars : Nat) : FnM (Option (Ty × String)) := do
  let star (s : String) := s ++ " *"
  if let some s := scalarName? ⟨t⟩ then
    if stars > 0 then refuse t "a pointer to a scalar is supported only as a parameter"
    if s == "void" then return none
    let some ty := (scalarInfo s).bind (tyOfName? <| match ·.1 with
        | ``uint8_t => ``UInt8 | ``uint16_t => ``UInt16 | ``uint32_t => ``UInt32
        | ``uint64_t | ``uintptr_t => ``UInt64 | ``int8_t => ``Int8 | ``int16_t => ``Int16
        | ``int32_t => ``Int32 | ``int64_t => ``Int64 | ``size_t => ``USize | ``ssize_t => ``ISize
        | n => n)
      | refuse t "floating-point types are not supported"
    -- The file includes `<sys/types.h>` for `ssize_t` (`declareType`).
    if ty == .ssize then modifyThe PrintState fun st => { st with types := st.types.push ``ssize_t }
    -- `char` is unsigned in the kernel and on ARM64 Linux, and signed in the core.
    return some (ty, if s == "char" then "int8_t" else s)
  let src := (← get).src
  let mut uses := #[]
  let name ← inScope src (realizeGlobalConstNoOverload (typeRefs t)[0]!)
  uses := uses.push name
  modifyThe PrintState fun s => { s with types := s.types ++ uses }
  let spelled := stxText t
  if stars == 1 then
    let handle ← inScope src do
      let ty ← elabType (← liftMacroM (ptrType ⟨t⟩))
      synthesizeSyntheticMVarsNoPostponing
      isHandle ty
    unless handle do refuse t "a pointer to a struct is supported only as a parameter"
    return some (.ptr spelled, star spelled)
  if let some ty ← tyOfLean? (Lean.mkConst name) then return some (ty, spelled)
  return some (← aggTy t name, spelled)

meta def valueTy (t : Syntax) (stars : Nat) : FnM (Ty × String) := do
  let some r ← transTy t stars | refuse t "`void` is not a value's type"
  return r

/-! ### Intervals -/

meta def tyRange (t : Ty) : Int × Int := (t.min, t.max)

/-- An interval holding every value of `e`. -/
meta partial def rangeOf (facts : Facts) (e : E) : Int × Int :=
  let within (t : Ty) (r : Int × Int) := if t.min ≤ r.1 && r.2 ≤ t.max then r else tyRange t
  match e with
  | .lit _ v _ | .named _ _ v => (v, v)
  | .var t x => facts.getD x (tyRange t)
  | .index t .. | .call t .. | .load t _ | .zero t | .init t _ => tyRange t
  | .strnlen _ _ n => (0, (rangeOf facts n).2)
  | .field t _ w sg =>
    if t == .bool then (0, 1) else if sg then (-2 ^ (w - 1), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)
  | .neg t a => let (l, h) := rangeOf facts a; within t (-h, -l)
  | .compl t _ => tyRange t
  | .not _ | .cmp .. | .land .. | .lor .. => (0, 1)
  | .cast t _ a => within t (rangeOf facts a)
  | .cond _ _ a b =>
    let (a, b) := (rangeOf facts a, rangeOf facts b)
    (min a.1 b.1, max a.2 b.2)
  | .bin op t a b =>
    let ((al, ah), (bl, bh)) := (rangeOf facts a, rangeOf facts b)
    match op with
    | .add => within t (al + bl, ah + bh)
    | .sub => within t (al - bh, ah - bl)
    | .mul =>
      let ps := [al * bl, al * bh, ah * bl, ah * bh]
      within t (ps.foldl min ps.head!, ps.foldl max ps.head!)
    | .div => if al ≥ 0 && bl > 0 then (0, ah / bl) else tyRange t
    | .mod => if bl > 0 then
        if al ≥ 0 then (0, min ah (bh - 1)) else (-(bh - 1), bh - 1)
      else tyRange t
    | .and =>
      if al ≥ 0 && bl ≥ 0 then (0, min ah bh) else if al ≥ 0 then (0, ah)
      else if bl ≥ 0 then (0, bh) else tyRange t
    | .or | .xor =>
      if al ≥ 0 && bl ≥ 0 then (0, 2 ^ ((max ah bh).toNat.log2 + 1) - 1) else tyRange t
    | .shr => if al ≥ 0 && bl ≥ 0 && bh < t.bits then (0, ah >>> bl.toNat) else tyRange t
    | .shl => tyRange t

/-- The variable `e` reads, through conversions that keep its value. -/
meta partial def factVar? : E → Option (Ty × String)
  | .var t x => some (t, x)
  | .cast t s a => if t.holds s then factVar? a else none
  | _ => none

/-- A variable whose value is at least `e`'s: `e` itself, or the bound of `strnlen` or of
`b < n ? b : n`. -/
meta partial def boundVar? (e : E) : Option String :=
  match factVar? e, e with
  | some (_, x), _ => some x
  | none, .strnlen _ _ n => boundVar? n
  | none, .cond _ (.cmp .lt _ b n) b' n' => if b == b' && n == n' then boundVar? n else none
  | none, _ => none

/-- `facts` where `c` is true, or false for `holds := false`. -/
meta partial def assume (facts : Facts) (c : E) (holds : Bool) : Facts :=
  match c with
  | .not a => assume facts a (!holds)
  | .land a b => if holds then assume (assume facts a true) b true else facts
  | .lor a b => if holds then facts else assume (assume facts a false) b false
  | .cmp op _ a b =>
    let op := if holds then op else match op with
      | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt | .eq => .ne | .ne => .eq
    let refine (facts : Facts) (x : E) (f : Int × Int → Int × Int) : Facts :=
      match factVar? x with
      | some (t, x) =>
        let r := facts.getD x (tyRange t)
        facts.insert x (f r)
      | none => facts
    let (ra, rb) := (rangeOf facts a, rangeOf facts b)
    let below (facts : Facts) (a b : E) (ra rb : Int × Int) (k : Int) :=
      refine (refine facts a fun (l, h) => (l, min h (rb.2 - k))) b
        fun (l, h) => (max l (ra.1 + k), h)
    let less (facts : Facts) (a b : E) : Facts :=
      match factVar? a, boundVar? b with
      | some (_, x), some y => if x == y then facts else { facts with below := facts.below.insert (x, y) }
      | _, _ => facts
    match op with
    | .lt => less (below facts a b ra rb 1) a b
    | .le => below facts a b ra rb 0
    | .gt => less (below facts b a rb ra 1) b a
    | .ge => below facts b a rb ra 0
    | .eq => refine (refine facts a fun (l, h) => (max l rb.1, min h rb.2)) b
        fun (l, h) => (max l ra.1, min h ra.2)
    | .ne =>
      let drop (facts : Facts) (x : E) (r : Int × Int) := if r.1 != r.2 then facts else
        refine facts x fun (l, h) =>
          (if l == r.1 then l + 1 else l, if h == r.1 then h - 1 else h)
      drop (drop facts a rb) b ra
  | _ => facts

meta def joinFacts (a b : Facts) : Facts where
  ranges := a.ranges.fold (init := {}) fun out x (l, h) =>
    match b.ranges[x]? with
    | some (l', h') => out.insert x (min l l', max h h')
    | none => out
  below := a.below.filter b.below.contains

/-- Whether `facts` show that the condition `c` is true, or false for `holds := false`, by the
intervals of its operands. -/
meta partial def known (facts : Facts) (c : E) (holds : Bool) : Bool :=
  match c with
  | .not a => known facts a !holds
  | .land a b =>
    if holds then known facts a true && known (assume facts a true) b true
    else known facts a false || known (assume facts a true) b false
  | .lor a b =>
    if holds then known facts a true || known (assume facts a false) b true
    else known facts a false && known (assume facts a false) b false
  | .cmp op _ a b =>
    let op := if holds then op else match op with
      | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt | .eq => .ne | .ne => .eq
    let ((al, ah), (bl, bh)) := (rangeOf facts a, rangeOf facts b)
    let byRanges := match op with
      | .lt => ah < bl | .le => ah ≤ bl | .gt => al > bh | .ge => al ≥ bh
      | .eq => al == ah && bl == bh && al == bl | .ne => ah < bl || bh < al
    -- An expression without effects equals itself.
    let same := a == b && op matches .le | .ge | .eq
    byRanges || same
  | _ =>
    let (l, h) := rangeOf facts c
    if holds then l > 0 || h < 0 else l == 0 && h == 0

/-! ### Expressions -/

/-- An expression and its type. -/
meta structure Typed where
  e : E
  t : Ty
  deriving Inhabited

/-- Whether `t` holds every value of a bit field `w` bits wide, `signed` or not. -/
meta def holdsField (t : Ty) (w : Nat) (signed : Bool) : Bool :=
  !(t == .bool || t.isPtr || t.isAgg) && (if t.signed then w < t.bits || signed && w == t.bits
    else !signed && w ≤ t.bits)

meta def conv (x : Typed) (t : Ty) : E :=
  if x.t == t then x.e
  else match x.e with
    | .lit _ v hex => if t.isPtr then .cast t x.t x.e else .lit t (t.wrap v) hex
    | .field _ p w sg => if holdsField t w sg then .field t p w sg else .cast t x.t x.e
    | e => .cast t x.t e

/-- C's integer promotion. -/
meta def promote (x : Typed) : Typed :=
  if x.t.bits < 32 && x.t != .bool then ⟨conv x .i32, .i32⟩ else x

/-- The type of `a op b` for promoted operands, by C's usual arithmetic conversions. -/
meta def commonTy (a b : Ty) : Ty :=
  if a == b then a
  else if a.signed == b.signed then
    -- `size_t` and `uint64_t` are one type in C, or of one rank.
    if b.bits > a.bits then b else a
  else
    let (u, s) := if a.signed then (b, a) else (a, b)
    if u.bits ≥ s.bits then u else s

/-- Refuses `s`, which names `x`, if `x` is a static variable that cannot be printed, with why. -/
meta def checkUnprinted (s : Syntax) (x : Name) : FnM Unit := do
  if let some why := (← getThe PrintState).staticRefusals[((← get).src.mod, x)]? then
    refuse s s!"the static variable `{x}` cannot be printed: {why}"

/-- A global name in an expression: a constant or an enumerator. -/
meta def transGlobal (s : Syntax) (x : Name) : FnM Typed := do
  let src := (← get).src
  let n ← try inScope src (realizeGlobalConstNoOverload (mkIdent x)) catch _ => do
    checkUnprinted s x
    refuse s "not a variable, a constant or an enumerator"
  let env ← getEnv
  let c := x.getString!
  if reservedWords.contains c then refuse s s!"`{c}` is a word of C or its headers: rename it"
  if let some v := enumeratorValue? env n then
    -- Its enum's declaration declares it.
    if let some ty := (← getConstInfo n).type.constName? then
      modifyThe PrintState fun s => { s with types := s.types.push ty }
    return ⟨.named c .i32 v, .i32⟩
  let some t ← tyOfLean? (← getConstInfo n).type | refuse s "its type is not supported yet"
  let some v ← constValue? n t | refuse s "its value is not a constant"
  let st ← getThe PrintState
  match st.consts.find? (·.2.1 == c) with
  | some (m, _) => unless m == n do refuse s s!"two constants are named `{c}`"
  | none =>
    modifyThe PrintState fun s => { s with consts := s.consts.push (n, c, constMacroText t v) }
  return ⟨.named c t v, t⟩

mutual

/-- Whether `e` calls a function. -/
meta partial def hasCall : E → Bool
  | .lit .. | .named .. | .zero _ | .var .. => false
  | .call .. => true
  | .index _ _ _ a | .neg _ a | .compl _ a | .not a | .cast _ _ a => hasCall a
  | .bin _ _ a b | .cmp _ _ a b | .land a b | .lor a b => hasCall a || hasCall b
  | .cond _ c a b => hasCall c || hasCall a || hasCall b
  | .load _ p | .field _ p .. => placeHasCall p
  | .init _ ms => ms.any (hasCall ·.2)
  | .strnlen _ p n => placeHasCall p || hasCall n

meta partial def placeHasCall : CAst.Place → Bool
  | .var _ | .deref _ => false
  | .member p _ => placeHasCall p
  | .index p _ i => placeHasCall p || hasCall i

end

/-- Whether `e` reads nothing but constants and the variables `xs`. -/
meta partial def readsOnly (xs : Array String) : E → Bool
  | .lit .. | .named .. => true
  | .var _ x => xs.contains x
  | .neg _ a | .compl _ a | .not a | .cast _ _ a => readsOnly xs a
  | .bin _ _ a b | .cmp _ _ a b | .land a b | .lor a b => readsOnly xs a && readsOnly xs b
  | .cond _ c a b => readsOnly xs c && readsOnly xs a && readsOnly xs b
  | _ => false

/-- `e`, which `readsOnly` accepts, with each variable `x` that `σ` maps replaced by `σ x`. -/
meta partial def substE (σ : String → Option E) : E → E
  | .var t x => (σ x).getD (.var t x)
  | .neg t a => .neg t (substE σ a)
  | .compl t a => .compl t (substE σ a)
  | .not a => .not (substE σ a)
  | .cast t s a => .cast t s (substE σ a)
  | .bin op t a b => .bin op t (substE σ a) (substE σ b)
  | .cmp op t a b => .cmp op t (substE σ a) (substE σ b)
  | .land a b => .land (substE σ a) (substE σ b)
  | .lor a b => .lor (substE σ a) (substE σ b)
  | .cond t c a b => .cond t (substE σ c) (substE σ a) (substE σ b)
  | e => e

/-- The variable a place is in: `*p` for one reached through the pointer `p`. -/
meta def _root_.CStyle.CAst.Place.root : CAst.Place → String
  | .var x => x
  | .deref p => "*" ++ p
  | .member p _ | .index p _ _ => p.root

/-- The indexes in a place. -/
meta def _root_.CStyle.CAst.Place.indexes : CAst.Place → List E
  | .var _ | .deref _ => []
  | .member p _ => p.indexes
  | .index p _ i => p.indexes ++ [i]

meta def staticNames : FnM (Std.HashSet String) := do
  return (← getThe PrintState).statics.fold (fun s _ v => s.insert v.c) {}

meta def forget (xs : List String) : FnM Unit :=
  modify fun s => { s with facts := xs.foldl (·.erase ·) s.facts }

/-- Forgets what is known of everything a call may write besides its arguments. -/
meta def forgetShared : FnM Unit := do
  let statics ← staticNames
  modify fun s => { s with facts := s.facts.filter fun x => !statics.contains x && !x.startsWith "*" }

meta def declareName (s : Syntax) (x : String) : FnM String := do
  if reservedWords.contains x then refuse s s!"`{x}` is a word of C or its headers: rename it"
  let st ← get
  let used (y : String) := st.visible.contains y
  let mut y := x
  if used x then
    let mut k := 1
    while used s!"{x}_{k}" do k := k + 1
    y := s!"{x}_{k}"
  modify fun st => { st with visible := st.visible.insert y }
  modifyThe PrintState fun st => { st with locals := st.locals.insert y }
  return y

/-- A static variable of the module the function is in. -/
meta def static? (x : Name) : FnM (Option Var) := do
  return (← getThe PrintState).statics[((← get).src.mod, x)]?

meta def lookup? (x : Name) : FnM (Option Var) := do
  if let some v := (← get).vars[x]? then return some v
  static? x

/-- `x`, a pointer or `NULL`, as the pointer type `t`. -/
meta def asPtr (x : Typed) (t : Ty) : E :=
  if x.t == .ptr "void" then .lit t 0 else x.e

/-- What `x` adds before the statement being translated, and its result. -/
meta def hoisting (x : FnM α) : FnM (Array S × α) := do
  let old := (← get).pre
  modify fun s => { s with pre := #[] }
  let r ← x
  let pre := (← get).pre
  modify fun s => { s with pre := old }
  return (pre, r)

/-- Checks that making the calls `pre` before evaluating `es` changes nothing `es` reads. The
elaborator refuses to read beside a call what the call writes, through its arguments or as a static
variable (see docs/printing-c.md). It allows a call beside it of a function that reads a static
variable the call writes, which the core makes in turn. -/
meta def checkOrder (s : Syntax) (pre : Array S) (es : List E) : FnM Unit := do
  if !pre.isEmpty && es.any hasCall then
    refuse s "it calls a function that writes something, and beside it another function, which \
      may read what the first writes: make it two statements"

/-- Translates `s` as an inner C scope: its declarations, and what is learned of them, end with
it. -/
meta def innerScope (x : FnM α) : FnM α := do
  let st ← get
  let r ← x
  modify fun s => { s with vars := st.vars, visible := st.visible }
  return r

/-- Records the facts here as where the innermost loop goes back to its top. -/
meta def backEdge : FnM Unit := modify fun s => { s with edges := s.edges.push s.facts }

meta def learn (x : String) (t : Ty) (e? : Option E) : FnM Unit :=
  modify fun s => { s with facts := match e? with
    | some e =>
      let r := rangeOf s.facts e
      if r == tyRange t then s.facts.erase x else (s.facts.erase x).insert x r
    | none => s.facts.erase x }

/-- The compound operator of the assignment `s`, if it is one. -/
meta def compound? (s : Syntax) : Option String :=
  if s.isOfKind ``assign then none
  else
    let op := if s[1].isAtom then s[1].getAtomVal else s[1][0].getAtomVal
    some (op.trimAscii.dropEnd 1).toString

meta def opOf? : String → Option CAst.Op
  | "+" => some .add | "-" => some .sub | "*" => some .mul | "/" => some .div | "%" => some .mod
  | "<<" => some .shl | ">>" => some .shr | "&" => some .and | "^" => some .xor | "|" => some .or
  | _ => none

/-- The ranges a loop's top is translated assuming the variables it writes keep, by C name, with
each one's type. -/
meta abbrev Kept := Std.HashMap String (Ty × Int × Int)

/-- What is known at the top of every iteration of a loop: of what it writes, only what `kept`
says. -/
meta def enterLoop (parts : Array Syntax) (kept : Kept) : FnM Unit := do
  let xs := parts.flatMap assignedVars
  let vars ← xs.filterMapM lookup?
  forget (vars.toList.flatMap fun v => [v.c, "*" ++ v.c])
  if parts.any (containsKind ``eCall []) then forgetShared
  modify fun s => { s with facts := kept.fold (fun f x (_, r) => f.insert x r) s.facts }

/-- The ranges known before a loop of the variables `parts` of it write. -/
meta def keptAtEntry (parts : Array Syntax) : FnM Kept := do
  let facts := (← get).facts
  let vars ← (parts.flatMap assignedVars).filterMapM lookup?
  return vars.foldl (init := {}) fun k v =>
    [v.c, "*" ++ v.c].foldl (init := k) fun k x =>
      match facts.ranges[x]? with
      | some r => k.insert x (v.t, r)
      | none => k

/-- `kept`, each range widened to its type's bound on each side some fact of `edges` goes past. -/
meta def widen (kept : Kept) (edges : Array Facts) : Kept :=
  kept.fold (init := {}) fun out x (t, l, h) =>
    let rs := edges.map (·.getD x (tyRange t))
    let l := if rs.any (·.1 < l) then t.min else l
    let h := if rs.any (·.2 > h) then t.max else h
    if (l, h) == tyRange t then out else out.insert x (t, l, h)

/-- `facts` after `s`, a `for`'s step, if it is one whose effect on them is known. -/
meta partial def stepFacts (facts : Facts) : S → Option Facts
  | .skip | .store .. | .set .. => some facts
  | .assign x e | .decl _ _ x e => some ((facts.erase x).insert x (rangeOf facts e))
  | .seq a b => do stepFacts (← stepFacts facts a) b
  | .ite c a b => do
    return joinFacts (← stepFacts (assume facts c true) a) (← stepFacts (assume facts c false) b)
  | _ => none

/-- Translates a loop with `x`, which is given what the loop's top keeps (see `enterLoop`) and
gives the facts at every place control goes back to the top from. A variable the loop writes keeps
the range it has before the loop, on each side no such fact goes past: `x` is translated again from
the state before it, keeping less, until none does. What is known after the loop is what `x` leaves
known joined with what each `break` knows.

This is sound only if those facts cover every way back to the top, each after everything that runs
on the way: in a `while`, the end of the body and each `continue` (`backEdge`); in a `for`, the same
after its steps; in a `do`-`while`, after its condition, where it holds, which runs after the end
of the body and each `continue`. A new loop or jump has to say where its ways back are. Likewise
what `x` leaves known has to hold where the loop ends because its condition fails, after the
condition's calls, as each `break`'s facts hold where it leaves. -/
meta partial def loopWith (parts : Array Syntax) (x : Kept → FnM (α × Array Facts)) : FnM α := do
  let st ← get
  let ps ← getThe PrintState
  let rec go (kept : Kept) : FnM α := do
    set st
    modifyThe PrintState fun _ => ps
    modify fun s => { s with edges := #[], breaks := #[] }
    let (r, edges) ← x kept
    let wider := widen kept edges
    unless wider.size == kept.size && kept.fold (fun ok y r => ok && wider[y]? == some r) true do
      return ← go wider
    modify fun s => { s with
      facts := s.breaks.foldl joinFacts s.facts, edges := st.edges, breaks := st.breaks }
    return r
  go (← keptAtEntry parts)

/-- Whether `s` writes nothing but its function's own variables, and makes no call that does. -/
meta partial def pureS (statics : Std.HashSet String) (s : S) : Bool :=
  let own (x : String) := !statics.contains x && !x.startsWith "*"
  match s with
  | .skip | .decl .. | .declArr .. | .declStr .. | .brk | .cont | .ret _ => true
  | .assign x _ => own x
  | .store _ a _ _ _ => own a
  | .set _ p _ => own p.root
  | .call .. => false
  | .seq a b | .ite _ a b => pureS statics a && pureS statics b
  | .while _ b | .doWhile b _ => pureS statics b
  | .for i _ st b => pureS statics i && st.all (pureS statics) && pureS statics b
  | .switch _ cs d => cs.all (pureS statics ·.2) && d.all (pureS statics)

/-- Whether `e` is `x | c` for a constant `c` that keeps it from being 0. -/
meta def setsBit : E → Bool
  | .bin .or _ a b => a.const?.any (· != 0) || b.const?.any (· != 0)
  | _ => false

meta def arith (s : Syntax) (op : CAst.Op) (a b : Typed) : FnM Typed := do
  let (a, b) := (promote a, promote b)
  let facts := (← get).facts
  if op matches .shl | .shr then
    let (l, h) := rangeOf facts b.e
    if l ≥ 0 && h < a.t.bits then return ⟨.bin op a.t a.e b.e, a.t⟩
    let below := s!"{b.e.text.1} < {a.t.bits}"
    guard s "shift count" (some (if l ≥ 0 then below else s!"{b.e.text.1} >= 0 && {below}"))
    -- The core takes the count modulo the width.
    if let .lit t v _ := b.e then
      return ⟨.bin op a.t a.e (.lit t (v % a.t.bits)), a.t⟩
    return ⟨.bin op a.t a.e (.bin .and b.t b.e (.lit b.t (a.t.bits - 1))), a.t⟩
  let t := commonTy a.t b.t
  let (a, b) := (conv a t, conv b t)
  if op matches .div | .mod then
    let (l, h) := rangeOf facts b
    let zero := E.cmp .eq t b (.lit t 0)
    -- The least value divided by -1 overflows, which traps even with `-fwrapv`.
    let overflow := t.signed && l ≤ -1 && h ≥ -1 && (rangeOf facts a).1 == t.min
    let byZero := l ≤ 0 && h ≥ 0 && !setsBit b
    if byZero then guard s "divisor" (some (E.cmp .ne t b (.lit t 0)).text.1)
    if overflow then
      guard s "division overflow" (some s!"{(E.cmp .ne t b (.lit t (-1))).text.1} || \
        {(E.cmp .ne t a (.lit t t.min)).text.1}")
    let mut e := E.bin op t a b
    if overflow then
      e := .cond t (.cmp .eq t b (.lit t (-1))) (if op == .div then .neg t a else .lit t 0) e
    -- The core divides by zero to 0, with the dividend as the remainder.
    if byZero then
      e := .cond t zero (if op == .div then .lit t 0 else a) e
    return ⟨e, t⟩
  return ⟨.bin op t a b, t⟩

/-! ### Objects -/

/-- An object an expression names, as `transPlace` finds it. -/
meta structure PlaceT where
  p : CAst.Place
  t : Ty
  /-- The tests that its indexes are in bounds. -/
  guards : Array E := #[]
  root : Var
  /-- Its length, if it is an array. -/
  count : Option CAst.Len := none
  /-- Whether it has its type's alignment, which a member of a packed struct may not have. -/
  aligned : Bool := true
  /-- Its width, if it is a bit field. -/
  width : Option Nat := none
  deriving Inhabited

meta def zeroOf (t : Ty) : E := if t.isAgg then .zero t else .lit t 0

meta def allOf (gs : Array E) : E := (gs.extract 1).foldl .land gs[0]!

/-- The value at `p`, of type `t`, as the plainest expression. -/
meta def placeE (p : CAst.Place) (t : Ty) : E :=
  match p with
  | .var x => .var t x
  | .deref x => if t.isAgg then .load t p else .var t ("*" ++ x)
  | .index (.var a) n i => .index t a n i
  | p => .load t p

/-- The type a bit field of type `t` and width `w` is read as: `int` where that holds its values,
as the core promotes it, whatever `t` is. -/
meta def fieldTy (t : Ty) (w : Nat) : Ty :=
  if t != .bool && w < (if t.signed then 33 else 32) then .i32 else t

/-- The value of `pl`, where its indexes are in bounds. -/
meta def PlaceT.value (pl : PlaceT) : Typed :=
  match pl.width with
  | some w => let t := fieldTy pl.t w; ⟨.field t pl.p w pl.t.signed, t⟩
  | none => ⟨placeE pl.p pl.t, pl.t⟩

/-- The value of `pl`: zero where an index is out of bounds, as in the core. -/
meta def PlaceT.read (pl : PlaceT) : Typed :=
  let v := pl.value
  if pl.guards.isEmpty then v else ⟨.cond v.t (allOf pl.guards) v.e (zeroOf v.t), v.t⟩

/-- `e`, of the type `t` of a bit field of width `w`, as stored to it. C keeps its low bits, but
GCC warns where it folds `e` to a constant the field does not hold, even through a variable's
`& 0u`: so a constant is printed as the one the field keeps, and a value `facts` do not show the
field holds is reduced to its width first. -/
meta def fieldValue (facts : Facts) (t : Ty) (w : Nat) (e : E) : E := Id.run do
  if t == .bool then return e
  let (lo, hi) : Int × Int := if t.signed then (-2 ^ (w - 1), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)
  let keep (v : Int) : Int := let low := v % 2 ^ w; if low > hi then low - 2 ^ w else low
  if let some v := e.const? then
    return .lit t (keep v) (match e with | .lit _ _ hex => hex | _ => false)
  let (l, h) := rangeOf facts e
  if lo ≤ l && h ≤ hi then return e
  -- In `int` for a type narrower than it, which C promotes to anyway.
  let u := if t.bits < 32 then .i32 else t
  let low := E.bin .and u (conv ⟨e, t⟩ u) (.lit u (2 ^ w - 1) true)
  if !t.signed then return conv ⟨low, u⟩ t
  -- The low bits, sign extended: `(x & 0xf ^ 0x8) - 0x8`, which stays within the field's range.
  let sign := E.lit u (2 ^ (w - 1)) true
  return conv ⟨.bin .sub u (.bin .xor u low sign) sign, u⟩ t

/-- The C name of the scalar variable `pl` is, if it is one: what facts are about. -/
meta def PlaceT.scalarName? (pl : PlaceT) : Option String :=
  if pl.t.isAgg then none else match pl.p with
    | .var x => some x
    | .deref x => some ("*" ++ x)
    | _ => none

/-- `pl` as where a call's result goes. -/
meta def PlaceT.dest (pl : PlaceT) : CAst.Dest :=
  match pl.scalarName?, pl.p with
  | some x, _ | none, .var x => .var x
  | none, p => .place p

/-- `pl = e`, which writes nothing where an index is out of bounds, as in the core. A bit field is
given `e` as `fieldValue` reduces it under `facts`. -/
meta def PlaceT.write (pl : PlaceT) (facts : Facts) (e : E) : S :=
  let e := match pl.width with
    | some w => fieldValue facts pl.t w e
    | none => e
  let st := match pl.p with
    | .var x => .assign x e
    | .deref x => if pl.t.isAgg then .set pl.t pl.p e else .assign ("*" ++ x) e
    | .index (.var a) n i => .store pl.t a n i e
    | p => .set pl.t p e
  if pl.guards.isEmpty then st else .ite (allOf pl.guards) st .skip

meta def nameText (x : Syntax) : String := x.getId.eraseMacroScopes.toString (escape := false)

/-- The member `m` of `pl`. -/
meta def memberStep (s : Syntax) (pl : PlaceT) (m : String) : FnM PlaceT := do
  let l ← layoutOf pl.t
  -- The elaborator lets through the core's own field `storage` of a struct or union value.
  let some mem := l.members.find? (·.name == m) | refuse s s!"`{pl.t.c}` has no member `{m}`"
  let t ← memberTy s mem
  let align ← alignOf t
  return { pl with p := .member pl.p m, t, count := mem.count.map .const,
                   width := if mem.isBitField then some mem.bits else none,
                   aligned := pl.aligned && l.align ≥ align && (mem.offset / 8) % align == 0 }

/-- The members `x` names in `pl`, one for each part of a dotted name: `p->a.b`. -/
meta def members (s : Syntax) (pl : PlaceT) (x : Syntax) : FnM PlaceT :=
  x.getId.eraseMacroScopes.components.foldlM (fun pl m => memberStep s pl (m.toString (escape := false))) pl

meta def isBrace (s : Syntax) : Bool := s.getNumArgs == 3 && s[0].isToken "{"

meta def isZeroLit (s : Syntax) : Bool :=
  (unparen s).isOfKind ``eNum && (unparen s)[0].isNatLit? == some 0

/-- The members the values `items` of a braced initializer give, designated or in order. -/
meta def initPairs (s : Syntax) (items : Array Syntax) (l : Layout) :
    FnM (Array (Member × Syntax)) := do
  let mut out := #[]
  if items.any (·.isOfKind ``cfieldInit) then
    for f in items do
      let x := nameText f[1]
      let some m := l.members.find? (·.name == x) | refuse f s!"`{l.cType}` has no member `{x}`"
      if out.any (·.1.name == x) then refuse f s!"`{x}` is given twice"
      out := out.push (m, f[3])
  else
    out := l.members.zip items
  if l.isUnion && out.size > 1 then refuse s "a union is given one member"
  return out

/-- `x` stored as a `t`. -/
meta def convTo (x : Typed) (t : Ty) : E :=
  if t.isAgg then x.e else if t.isPtr then asPtr x t else conv x t

/-- Whether `s` allocates, which C does with a function that may fail and needs `free`. -/
meta partial def allocates (s : Syntax) : Bool :=
  (s.isOfKind ``eCall && [`malloc, `calloc, `realloc, `free].contains s[0].getId) ||
    s.getArgs.any allocates

meta def allocMessage : String :=
  "`malloc` and `free` cannot be printed: the core's allocation never fails, and its memory is \
    freed when the last reference goes"

/-- The function written in C that `g` names where it is called, if it names one. -/
meta def sourceOf? (g : Name) : FnM (Option CSource) := do
  let src := (← get).src
  let st := sourceExt.getState (← getEnv)
  let find (kind : String) (ns : Name) : Option CSource :=
    let p (e : CSource) := e.name == ns ++ g && e.kind == kind
    (st.2.find? p) <|> st.1.findSome? (·.find? p)
  let rec scopes (n : Name) : List Name := match n with
    | .str p _ => n :: scopes p
    | _ => [.anonymous]
  let nss := scopes src.ns ++ src.opens.filterMap fun
    | .simple n _ => some n
    | _ => none
  -- An export with an implementation is that, as C would call it.
  return nss.findSome? fun ns => find "implements" ns <|> find "function" ns

/-- The functions and static variables recorded in the module `m`, this one or one imported. -/
meta def sourcesOfModule (env : Environment) (m : Name) : Array CSource :=
  if m == env.mainModule then (sourceExt.getState env).2 else
    match env.getModuleIdx? m with
    | some idx => (sourceExt.getState env).1[idx.toNat]?.getD #[]
    | none => #[]

/-- The conjuncts of the condition `s`: its operands of `&&`. -/
meta partial def conjuncts (s : Syntax) : Array Syntax :=
  let s := unparen s
  if binaryOp? ⟨s⟩ == some "&&" then conjuncts s[0] ++ conjuncts s[2] else #[s]

mutual

/-- `x` as a condition. -/
meta partial def transCondE (s : Syntax) : FnM E := do
  let x ← transE s
  if x.t == .bool then return x.e
  return .cmp .ne x.t x.e (.lit x.t 0)

/-- The index `i` of the element `e` of an array of `n`, in a type that holds it, and the test it
needs, if any. -/
meta partial def transIndex (e s : Syntax) (n : CAst.Len) : FnM (E × Option E) := do
  let i := promote (← transE s)
  let facts := (← get).facts
  let (l, h) := rangeOf facts i.e
  -- A negative index is 0 in the core.
  if l < 0 then guard e "index" (some (E.cmp .ge i.t i.e (.lit i.t 0)).text.1)
  let (i, l) : Typed × Int := if l ≥ 0 then (i, l) else
    (⟨.cond i.t (.cmp .lt i.t i.e (.lit i.t 0)) (.lit i.t 0) i.e, i.t⟩, 0)
  match n with
  | .const n =>
    if l ≥ 0 && h < n then return (i.e, none)
    let test := E.cmp .lt i.t i.e (.lit i.t n)
    guard e "index" (some test.text.1)
    return (i.e, some test)
  -- An array parameter's length is known only when the function runs. The index is not negative
  -- here, so it converts to `uint64_t` with its value, as `size_t` does on any target.
  | .var len =>
    if l ≥ 0 && (factVar? i.e).any fun (_, x) => facts.below.contains (x, len) then
      return (i.e, none)
    guard e "index" (some s!"{i.e.text.1} < {len}") (unnamed := stxText e[0])
    return (i.e, some (.cmp .lt .u64 (conv i .u64) (conv ⟨.var .size len, .size⟩ .u64)))

/-- The object `s` names: a variable, a member, an element or `*p`. -/
meta partial def transPlace (s : Syntax) : FnM PlaceT := do
  let s := unparen s
  match s.getKind with
  | ``eVar =>
    let cs := s[0].getId.components
    let some v ← lookup? cs.head! | do checkUnprinted s cs.head!; refuse s "unknown variable"
    let pl : PlaceT ← match v.kind with
      | .scalar => pure { p := .var v.c, t := v.t, root := v }
      | .array n => pure { p := .var v.c, t := v.t, root := v, count := some n }
      -- The core reads `p.m` as `p->m`; C does not.
      | .out => refuse s "a pointer parameter can only be read and written through, as `*p`"
    cs.tail.foldlM (fun pl m => memberStep s pl (m.toString (escape := false))) pl
  | ``eMember => members s (← transPlace s[0]) s[2]
  | ``eArrow | ``eDeref =>
    let p := unparen s[if s.isOfKind ``eArrow then 0 else 1]
    let v? ← if p.isOfKind ``eVar && p[0].getId.isAtomic then lookup? p[0].getId else pure none
    let some v := v? | refuse s "only a pointer parameter can be dereferenced"
    -- The elaborator rejects `*` and `->` on a variable that is not a pointer.
    unless v.kind == .out do refuse s "a handle cannot be dereferenced"
    let pl : PlaceT := { p := .deref v.c, t := v.t, root := v }
    if s.isOfKind ``eDeref then return pl
    members s pl s[2]
  | ``eIndex =>
    let b := unparen s[0]
    if b.isOfKind ``eVar && b[0].getId.isAtomic then
      if let some v ← lookup? b[0].getId then
        if v.kind == .out then refuse s "its length is not known in C, so it cannot be checked"
    let pl ← transPlace b
    let some n := pl.count | refuse s "only an array can be indexed"
    let (i, test?) ← transIndex s s[2] n
    return { pl with p := .index pl.p n i, guards := pl.guards ++ test?.toArray, count := none }
  | ``eStr => refuse s "strings are not supported yet"
  | _ => refuse s "only a variable, a member, an element or `*p` can be read or written"

/-- The value of the object `s` names. -/
meta partial def readPlace (s : Syntax) : FnM Typed := do
  let pl ← transPlace s
  -- The elaborator lets a member array be compared with `NULL`, as `q.k != NULL`.
  if pl.count.isSome then refuse s "an array can only be indexed"
  return pl.read

/-- The value `s`, stored as a `t`: braces give a struct of that type. -/
meta partial def transValue (s : Syntax) (t : Ty) : FnM E := do
  let s := unparen s
  if t.isAgg && isBrace s then return ← transInit s s[1].getSepArgs t
  return convTo (← transE s) t

/-- The struct or union `t` with the members the initializer values `items` give. One holding a
union is refused unless `unions`: outside a static variable, the bytes of a union outside the
member given are unspecified in C, so such a variable is zeroed with `{}` and then written member by
member (`initWrites`). That those stores keep the other bytes relies on GCC and Clang, not on ISO C
(see `aggTy`). -/
meta partial def transInit (s : Syntax) (items : Array Syntax) (t : Ty) (unions := false) :
    FnM E := do
  if t matches .agg _ true then
    unless unions do
      refuse s "a struct or union holding a union is given its members only where a variable is \
        declared: declare one"
  if items.isEmpty || (items.size == 1 && isZeroLit items[0]!) then return .zero t
  let ms ← (← initPairs s items (← layoutOf t)).mapM fun (m, v) => do
    if m.count.isSome then refuse v "an array member is set by its elements"
    let mt ← memberTy v m
    let v := unparen v
    let e ← if mt.isAgg && isBrace v then transInit v v[1].getSepArgs mt unions
      else if mt.isAgg && isZeroLit v then pure (.zero mt)
      else transValue v mt
    let facts := (← get).facts
    return (m.name, if m.isBitField then fieldValue facts mt m.bits e else e)
  return .init t ms.toList

/-- The writes that give the object `pl`, all zero, the value `s`: a braced initializer's member by
member. -/
meta partial def initWrites (pl : PlaceT) (s : Syntax) : FnM (Array (PlaceT × E)) := do
  let s := unparen s
  unless isBrace s do return #[(pl, ← transValue s pl.t)]
  let items := s[1].getSepArgs
  if items.isEmpty || (items.size == 1 && isZeroLit items[0]!) then return #[]
  let mut out := #[]
  for (m, v) in ← initPairs s items (← layoutOf pl.t) do
    if m.count.isSome then refuse v "an array member is set by its elements"
    let sub ← memberStep v pl m.name
    if sub.t.isAgg && isZeroLit v then continue
    out := out ++ (← initWrites sub v)
  return out

/-- A callee's arguments. -/
meta partial def transArgs (f : Callee) (args : Array Syntax) : FnM (List CAst.Arg) := do
  let mut out := #[]
  for (a, p) in args.zip f.params do
    let a := unparen a
    let t := p.t
    if let .array _ := p.kind then
      -- The core's `NULL` here is an empty array, which C has no value for.
      if a.isOfKind ``eVar && a[0].getId == `NULL then
        refuse a "`NULL` for an array parameter is not printed: pass an array"
      let pl ← transPlace a
      let some n := pl.count | refuse a "not an array"
      unless pl.guards.isEmpty do
        refuse a "an element's array is passed only with its index known to be in bounds: test it first"
      unless pl.aligned do refuse a "a member of a packed struct may not be aligned for its type"
      out := out.push (.arr pl.p n)
      continue
    if p.kind == .scalar then
      out := out.push (.val (← transValue a t))
      continue
    if a.isOfKind ``eAddr then
      let pl ← transPlace a[1]
      if pl.width.isSome then refuse a "a bit field has no address"
      unless pl.guards.isEmpty do
        refuse a "an element's address is passed only with its index known to be in bounds: test it first"
      unless pl.aligned do refuse a "a member of a packed struct may not be aligned for its type"
      out := out.push (match pl.scalarName? with
        | some x => .ref x
        | none => .addr pl.p)
    else if a.isOfKind ``eVar then
      let some v ← lookup? a[0].getId | do checkUnprinted a a[0].getId; refuse a "unknown variable"
      out := out.push (.ref ("*" ++ v.c))
    else refuse a "only a variable's address can be passed"
  return out.toList

/-- `strlen(a)` or `strnlen(a, n)`, of the array `a`. The core reads no element past the array's
end, which C's functions would, so the file has its own: `E.strnlen`. -/
meta partial def transStrnlen (s : Syntax) : FnM Typed := do
  let args := s[2].getSepArgs
  unless args.size == (if s[0].getId == `strlen then 1 else 2) do
    refuse s "the wrong number of arguments"
  let a := unparen args[0]!
  let pl ← transPlace a
  let some n := pl.count | refuse a "not an array"
  if pl.t == .bool || pl.t.isPtr || pl.t.isAgg then refuse a "not an array of integers"
  unless pl.guards.isEmpty do
    refuse a "an element's array is passed only with its index known to be in bounds: test it first"
  unless pl.aligned do refuse a "a member of a packed struct may not be aligned for its type"
  let len : E := match n with
    | .const k => .lit .size k
    | .var x => .var .size x
  -- C's `strnlen` may read `n` elements, which the core keeps to the array: a bound the printer
  -- cannot show is at most its length is reduced to it.
  let bound ← if args.size == 1 then pure len else do
    let b ← transValue args[1]! .size
    let needs := (E.cmp .le .size b len).text.1
    match b.const?, n with
    | some v, .const k =>
      if v > k then
        guard s "strnlen bound" (some needs) (never := s!"the bound {v} is above the length {k} of \
          `{stxText a}`, past which C's `strnlen` may read: give a bound of at most {k}")
      pure (.lit .size (min v k))
    | _, .const k =>
      if (rangeOf (← get).facts b).2 ≤ k then pure b else
        guard s "strnlen bound" (some needs)
        pure (.cond .size (.cmp .lt .size b len) b len)
    | _, .var _ =>
      guard s "strnlen bound" (some needs) (unnamed := stxText a)
      pure (.cond .size (.cmp .lt .size b len) b len)
  modifyThe PrintState fun st =>
    if st.strnlens.contains pl.t then st else { st with strnlens := st.strnlens.push pl.t }
  return ⟨.strnlen pl.t pl.p bound, .size⟩

/-- The call `s`. One with effects becomes a statement before the expression, its result going to
`dest`, or a new variable; this gives the result, `none` for `void` or where `dest` took it. -/
meta partial def transCall (s : Syntax) (dest : Option (Ty → Option CAst.Dest) := none) :
    FnM (Option Typed) := do
  if [`malloc, `calloc, `realloc, `free].contains s[0].getId then
    refuse s allocMessage
  if [`strlen, `strnlen].contains s[0].getId && (← sourceOf? s[0].getId).isNone then
    return some (← transStrnlen s)
  let f ← calleeOf s s[0].getId
  let args ← transArgs f s[2].getSepArgs
  -- Its preconditions, of the arguments, from what is known here.
  let vals := (f.params.toList.zip args).filterMap fun
    | (p, .val e) => some (p.c, e)
    | _ => none
  for c in f.pre do
    let c' := substE (fun x => vals.lookup x) c
    unless known (← get).facts c' true do
      refuse s s!"`{f.c}` assumes `{c.text.1}`, and here that is `{c'.text.1}`, which the printer \
        cannot show: test it before the call"
  if f.pure then
    -- Its parameters are scalars (`transFn`), each passed by value.
    let es := args.filterMap fun | .val e => some e | _ => none
    let some (t, _) := f.ret | return none
    return some ⟨.call t f.c es, t⟩
  -- Made before the statement. The elaborator refuses a call that writes something in an arm of
  -- `?:`, where it may not be made.
  let d? := match dest, f.ret with
    | some d, some (t, _) => d t
    | _, _ => none
  let (d?, r) ← match d?, f.ret with
    | some d, _ => pure (some d, none)
    | none, none => pure (none, none)
    | none, some (t, c) =>
      let x ← declareName s "ret"
      pure (some (.decl t c x), some (⟨.var t x, t⟩ : Typed))
  modify fun st => { st with pre := st.pre.push (.call d? f.c args) }
  forgetShared
  forget (args.filterMap fun | .ref x => some x | _ => none)
  return r

meta partial def transE (s : Syntax) : FnM Typed := do
  if s.isOfKind choiceKind then return ← transE (← resolve s)
  match s.getKind with
  | ``eParen => transE s[1]
  | ``eVar =>
    let x := s[0].getId
    if x == `NULL then return ⟨.lit (.ptr "void") 0, .ptr "void"⟩
    if x == `true then return ⟨.lit .bool 1, .bool⟩
    if x == `false then return ⟨.lit .bool 0, .bool⟩
    if let some v ← lookup? x then
      match v.kind with
      | .scalar => return ⟨.var v.t v.c, v.t⟩
      -- The elaborator lets both be compared with `NULL`.
      | .array _ => refuse s "an array can only be indexed"
      | .out => refuse s "a pointer parameter can only be read and written through, as `*p`"
    if let some root := x.components.head? then
      if !x.isAtomic && (← lookup? root).isSome then return ← readPlace s
    transGlobal s x
  | ``eNum =>
    let n := s[0].isNatLit?.getD 0
    let text := numText s[0]
    let hex := text.startsWith "0x" || text.startsWith "0X"
    let leaf := s[0]
    let t ← match litTy leaf with
      | .ok t => pure ((tyOfName? t.name).getD .i32)
      | .error msg => refuse s msg
    return ⟨.lit t n hex, t⟩
  | ``eSuffixed =>
    let t ← match s[1].getId.toString.toLower with
      | "u" => pure .u32
      | "l" | "ll" => pure .i64
      | "ul" | "lu" | "ull" | "llu" => pure .u64
      | _ => refuse s "floating-point values are not supported"
    let some n := s[0].isNatLit? | refuse s "floating-point values are not supported"
    let text := numText s[0]
    return ⟨.lit t (t.wrap n) (text.startsWith "0x" || text.startsWith "0X"), t⟩
  | ``eSci => refuse s "floating-point values are not supported"
  | ``eChar => return ⟨.lit .i32 (← liftMacroM (charLitValue s[0])), .i32⟩
  | ``eNeg =>
    let x := promote (← transE s[1])
    if let .lit t v hex := x.e then return ⟨.lit t (t.wrap (-v)) hex, t⟩
    return ⟨.neg x.t x.e, x.t⟩
  | ``eCompl =>
    let x := promote (← transE s[1])
    return ⟨.compl x.t x.e, x.t⟩
  | ``eNot =>
    let c ← transCondE s[1]
    return ⟨match c with
      | .cmp .eq t a b => .cmp .ne t a b
      | .cmp .ne t a b => .cmp .eq t a b
      | c => .not c, .bool⟩
  | ``eDeref | ``eIndex | ``eMember | ``eArrow => readPlace s
  | ``eCast =>
    -- `(x) - y` and the like, for a variable `x`, parse as casts.
    let name? := if s[1].isOfKind ``tyName && (scalarName? ⟨s[1]⟩).isNone then some s[1][0].getId
      else none
    if let some x := name? then
      if (← lookup? x).isSome then
        if s[3].isOfKind ``eNeg then
          return ← arith s .sub (← transE (Syntax.node .none ``eVar #[s[1][0]])) (← transE s[3][1])
        refuse s "ambiguous with a cast: write it without the parentheses"
    let (t, _) ← valueTy s[1] 0
    -- `(T){ ... }` parses as a cast too.
    if t.isAgg && isBrace s[3] then return ⟨← transInit s s[3][1].getSepArgs t, t⟩
    return ⟨conv (← transE s[3]) t, t⟩
  | ``ePtrCast =>
    let (t, _) ← valueTy s[2] 1
    let x ← transE s[5]
    if x.t == .ptr "void" then return ⟨.lit t 0, t⟩
    return ⟨if x.t == t then x.e else .cast t .u64 (conv x .u64), t⟩
  | ``eSizeof =>
    if s[3].getNumArgs > 0 then return ⟨.named "sizeof(void *)" .size 8, .size⟩
    let (t, c) ← valueTy s[2] 0
    let size ← if t.isAgg then pure (← layoutOf t).size else pure (if t == .bool then 1 else t.bits / 8)
    return ⟨.named s!"sizeof({c})" .size size, .size⟩
  | ``eCond =>
    let c ← transCondE s[0]
    let facts := (← get).facts
    modify fun st => { st with facts := assume facts c true }
    let a ← transE s[2]
    modify fun st => { st with facts := assume facts c false }
    let b ← transE s[4]
    modify fun st => { st with facts }
    if a.t == .bool && b.t == .bool then return ⟨.cond .bool c a.e b.e, .bool⟩
    if a.t.isAgg then return ⟨.cond a.t c a.e b.e, a.t⟩
    if a.t.isPtr || b.t.isPtr then
      let t := if a.t == .ptr "void" then b.t else a.t
      return ⟨.cond t c (asPtr a t) (asPtr b t), t⟩
    let (a, b) := (promote a, promote b)
    let t := commonTy a.t b.t
    return ⟨.cond t c (conv a t) (conv b t), t⟩
  | ``eCall =>
    -- The elaborator lets an arm of `?:` call a `void` function.
    let some x ← transCall s | refuse s "its result is `void`"
    return x
  | ``eCompound =>
    let (t, _) ← valueTy s[1] 0
    return ⟨← transInit s s[4].getSepArgs t, t⟩
  | ``eBraceInit | ``eBraceList => refuse s "braces need a type here: write `(T){ ... }`"
  | _ =>
    let some op := binaryOp? ⟨s⟩ | refuse s "this expression is not supported"
    if op == "&&" || op == "||" then
      let (preA, a) ← hoisting (transCondE s[0])
      let facts := (← get).facts
      modify fun st => { st with facts := assume facts a (op == "&&") }
      let (preB, b) ← hoisting (transCondE s[2])
      if preB.isEmpty then
        modify fun st => { st with facts, pre := st.pre ++ preA }
        return ⟨if op == "&&" then .land a b else .lor a b, .bool⟩
      -- The right side's calls are made only where the left side does not decide, as in the core:
      -- `bool cond = a; if (cond) { ...; cond = b; }`. What they write is not known after.
      modify fun st => { st with facts := joinFacts facts st.facts }
      checkOrder s[0] preA [a]
      checkOrder s[2] preB [b]
      let x ← declareName s "cond"
      let test := if op == "&&" then .var .bool x else .not (.var .bool x)
      -- A call that is a whole side stores its result itself.
      let preA := match preA.back?, a with
        | some (.call (some (.decl _ _ r)) f args), .var _ r' =>
          if r == r' then preA.pop.push (.call (some (.decl .bool "bool" x)) f args)
          else preA.push (.decl .bool "bool" x a)
        | _, _ => preA.push (.decl .bool "bool" x a)
      let preB := match preB.back?, b with
        | some (.call (some (.decl _ _ r)) f args), .var _ r' =>
          if r == r' then preB.pop.push (.call (some (.var x)) f args) else preB.push (.assign x b)
        | _, _ => preB.push (.assign x b)
      modify fun st => { st with pre := st.pre ++ preA ++ #[.ite test (seqOf preB) .skip] }
      return ⟨.var .bool x, .bool⟩
    let a ← transE s[0]
    let b ← transE s[2]
    let cmp? : Option CAst.Cmp := match op with
      | "<" => some .lt | "<=" => some .le | ">" => some .gt | ">=" => some .ge
      | "==" => some .eq | "!=" => some .ne | _ => none
    if let some c := cmp? then
      if a.t.isAgg || b.t.isAgg then refuse s "C cannot compare structs or unions"
      if a.t.isPtr || b.t.isPtr then
        let t := if a.t == .ptr "void" then b.t else a.t
        return ⟨.cmp c t (asPtr a t) (asPtr b t), .bool⟩
      if a.t == .bool && b.t == .bool then return ⟨.cmp c .bool a.e b.e, .bool⟩
      let (a, b) := (promote a, promote b)
      let t := commonTy a.t b.t
      return ⟨.cmp c t (conv a t) (conv b t), .bool⟩
    let op : CAst.Op ← match op with
      | "+" => pure .add | "-" => pure .sub | "*" => pure .mul | "/" => pure .div
      | "%" => pure .mod | "<<" => pure .shl | ">>" => pure .shr | "&" => pure .and
      | "^" => pure .xor | "|" => pure .or
      | _ => refuse s "this operator is not supported"
    arith s op a b

/-- The alternative of an ambiguous parse that C's declarations choose: `(x) - y` is a cast if `x`
is not a variable. -/
meta partial def resolve (s : Syntax) : FnM Syntax := do
  -- `sizeof(T)` also parses as a call.
  if let some e := sizeofType? s then return e
  let alts := s.getArgs
  let some c := alts.find? (·.isOfKind ``eCast) | refuse s "ambiguous"
  let isVar ← if c[1].isOfKind ``tyName && (scalarName? ⟨c[1]⟩).isNone then
      (·.isSome) <$> lookup? c[1][0].getId
    else pure false
  if !isVar then return c
  let some e := alts.find? (!·.isOfKind ``eCast) | refuse s "ambiguous"
  return e

/-- The function `g` names where it is called, translated if it is not an `extern`. -/
meta partial def calleeOf (s : Syntax) (g : Name) : FnM Callee := do
  let src := (← get).src
  if let some e ← sourceOf? g then
    let key := (e.mod, e.name)
    let st ← getThe PrintState
    if let some c := st.callees[key]? then
      -- A function still being translated, called by another, is printed after its caller.
      if st.open_.contains key && key != (src.mod, src.name) && !st.forward.contains key then
        modifyThe PrintState fun st => { st with forward := st.forward.push key }
      return c
    return ← transFn e
  let some proto ← inScope src (recordOf? (mkIdent g) `cExtern) |
    refuse s "only functions written in C, implementations and `extern`s can be called"
  let .ok d := Parser.runParserCategory (← getEnv) `cdecl proto |
    refuse s "its prototype cannot be read"
  let d := normalizeNames d
  let (ret, params) ← signature d
  if ret.any (·.1.isAgg) || params.any (·.t.isAgg) then
    refuse s "an `extern` taking or returning a struct or union is not supported yet"
  let c := g.getString!
  modifyThe PrintState fun st =>
    if st.externs.any (·.2.1 == proto) then st
    else { st with externs := st.externs.push (c, proto, ret, params) }
  return { c, ret, params, pure := false }

/-- The result and parameters of the function `d`, each parameter named as in C. An array
parameter, `T a[]` or a `T *a` the function subscripts, has its length in a parameter of its own,
`a_len`, which C callers pass after it. -/
meta partial def signature (d : Syntax) : FnM (Option (Ty × String) × Array Var) := do
  let ret ← transTy d[2] d[3].getNumArgs
  let mut out := #[]
  let mut names : Std.HashSet String := d[6].getSepArgs.foldl (init := {}) fun ns p =>
    if p[3].getNumArgs > 0 then ns.insert p[3][0].getId.toString else ns
  let paramNames := d[6].getSepArgs.filterMap fun p => (optional? p[3]).map (·.getId)
  let body := renameShadowed paramNames d[8]
  for p in d[6].getSepArgs do
    if isVoidParam p then continue
    let stars := p[2].getNumArgs
    let x := (optional? p[3]).map (·.getId.toString) |>.getD ""
    let isConst := (optional? p[0]).isSome
    -- `T *p` subscripted, `p[i]`, is an array in the core, as `T p[]` is. The core tests the body
    -- with inner variables named like a parameter renamed, so `p[0]` of a local `p` is not `p`'s.
    let subscripted := stars == 1 && p[3].getNumArgs > 0 && p[3][1].getNumArgs == 0 &&
      subscripts p[3][0].getId body
    if subscripted || (p[3].getNumArgs > 0 && p[3][1].getNumArgs > 0) then
      if stars > 0 && !subscripted then refuse p "an array of pointers is not supported"
      let (t, _) ← valueTy p[1] 0
      let mut len := x ++ "_len"
      let mut k := 1
      while names.contains len do
        len := s!"{x}_len_{k}"
        k := k + 1
      names := names.insert len
      out := out.push { c := x, t, kind := .array (.var len), isConst }
      continue
    -- `T *p` is a handle for an incomplete `T`, and otherwise a pointer to a `T`.
    let scalar := (scalarName? ⟨p[1]⟩).isSome
    let value? ← if stars == 0 || (stars == 1 && !scalar) then
        try some <$> valueTy p[1] stars catch ex =>
          if stars == 0 then throw ex else pure none
      else pure none
    match value? with
    | some (t, _) => out := out.push { c := x, t, kind := .scalar }
    | none =>
      let (t, _) ← valueTy p[1] (stars - 1)
      out := out.push { c := x, t, kind := .out, isConst }
  return (ret, out)

meta partial def transBlock (s : Syntax) : FnM S := innerScope (seqOf <$> transStmtM s)

/-- `x`, a loop's body, whose `continue`s make the `for` steps `steps` first. -/
meta partial def withSteps (steps : Option (Array Syntax × Std.HashMap Name Var × Facts))
    (x : FnM α) : FnM α := do
  let old := (← get).steps
  modify fun st => { st with steps }
  let r ← x
  modify fun st => { st with steps := old }
  return r

/-- The steps of the `for` around, made here: translated again at each place, so that what they
declare has a name of its own, and in the scope of the `for`'s line, not of a variable of the body
that shadows one. -/
meta partial def stepsHere : FnM (Array S) := do
  let some (steps, vars, facts) := (← get).steps | return #[]
  let st ← get
  modify fun s => { s with vars, facts }
  let ss ← steps.foldlM (fun acc a => (acc ++ ·) <$> transAssignS a) #[]
  modify fun s => { s with vars := st.vars, facts := st.facts }
  return ss

/-- The value `s`, stored as a `t`; a call may store it itself, through `dest`. -/
meta partial def storing (s : Syntax) (t : Ty) (dest : CAst.Dest) : FnM (Array S × Option E) := do
  let s := unparen s
  let (pre, e?) ← hoisting do
    if s.isOfKind ``eCall then
      let r ← transCall s (some fun t' => if t' == t then some dest else none)
      return r.map (convTo · t)
    return some (← transValue s t)
  if let some e := e? then checkOrder s pre [e]
  return (pre, e?)

meta partial def transAssignS (s : Syntax) : FnM (Array S) := do
  unless s.isOfKind ``assign || s.isOfKind ``compoundAssign do
    refuse s "this statement is not supported"
  let lv := unparen s[0]
  let op? ← match compound? s with
    | some o => match opOf? o with
      | some op => pure (some op)
      | none => refuse s "this operator is not supported"
    | none => pure none
  let (pre, (pl, e?)) ← hoisting do
    let pl ← transPlace lv
    if pl.count.isSome then refuse lv "an array cannot be assigned"
    match op? with
    | none =>
      let rhs := unparen s[2]
      -- A call stores its result itself, unless the place may be out of bounds, since the call is
      -- made either way, or has an index that is not a constant: C leaves open whether the index is
      -- computed before the call or after, and the core computes it after. The elaborator refuses
      -- an index that reads what the call writes, as in `a[j] = f(&j);`, but a temporary keeps the
      -- printed C from depending on that.
      if rhs.isOfKind ``eCall && pl.guards.isEmpty && pl.p.indexes.all (·.const?.isSome) then
        let r ← transCall rhs (some fun t' => if t' == pl.t then some pl.dest else none)
        return (pl, r.map (convTo · pl.t))
      return (pl, some (← transValue rhs pl.t))
    -- The write is made only in bounds, where the read needs no test.
    | some op =>
      return (pl, some (conv (← arith s op pl.value (← transE s[2])) pl.t))
  if let some e := e? then checkOrder s pre (pl.p.indexes ++ [e])
  if let some x := pl.scalarName? then learn x pl.t e?
  let facts := (← get).facts
  return match e? with
    | some e => pre.push (pl.write facts e)
    | none => pre

/-- The constant the syntax `s` is. -/
meta partial def constOf (s : Syntax) : FnM Int := do
  let some v := (← transE s).e.const? | refuse s "not a constant"
  return v

meta partial def transDecls (d : Syntax) : FnM (Array S) := do
  let mut out := #[]
  for decl in d[2].getSepArgs do
    let x := decl[1].getId
    let init := (if decl[3].getNumArgs == 2 then some decl[3][1] else none).map (·[0])
    if init.any allocates then refuse decl allocMessage
    let (t, c) ← valueTy d[1] decl[0].getNumArgs
    let brace := init.filter isBrace
    let isArray := decl[2].getNumArgs > 0
    if isArray then
      -- An array without an initializer is all zero in the core.
      if init.isNone then guard decl "uninitialized" none
      if let some (n, bs) ← stringInit? decl t then
        let y ← declareName decl x.toString
        modify fun st => { st with
          vars := st.vars.insert x { c := y, t, kind := .array (.const n) } }
        -- With no room for the zero, GCC warns that the string does not end in one (`-Wextra`):
        -- its bytes are given as elements.
        out := out.push <| if bs.length < n then .declStr c y n bs
          else .declArr t c y n (bs.map fun b => .lit t (t.wrap b.toNat))
        continue
      if t matches .agg _ true then
        -- As for a union variable: the array is zeroed with `{}`, and its elements' members
        -- written.
        let (n, items) ← arrayInit decl
        let y ← declareName decl x.toString
        let root : Var := { c := y, t, kind := .array (.const n) }
        let (pre, ws) ← hoisting <| items.zipIdx.flatMapM fun (a, k) =>
          initWrites { p := .index (.var y) (.const n) (.lit .i32 k), t, root } a
        unless pre.isEmpty do refuse decl "a call that writes something in an initializer"
        modify fun st => { st with vars := st.vars.insert x root }
        let facts := (← get).facts
        out := (out.push (.declArr t c y n [])) ++ ws.map fun (pl, e) => pl.write facts e
        continue
      let (n, es) ← arrayDecl decl t
      let y ← declareName decl x.toString
      modify fun st => { st with vars := st.vars.insert x { c := y, t, kind := .array (.const n) } }
      out := out.push (.declArr t c y n es)
      continue
    -- The initializer is in the scope before the variable, where `int x = x;` reads the outer one.
    let y ← declareName decl x.toString
    match init, brace, t with
    | some i, some _, .agg _ true =>
      -- C leaves the bytes of a union outside the member initialized unspecified: the variable is
      -- zeroed with `{}`, and its members written.
      let pl : PlaceT := { p := .var y, t, root := { c := y, t, kind := .scalar } }
      let (pre, ws) ← hoisting (initWrites pl i)
      checkOrder i pre (ws.toList.map (·.2))
      let facts := (← get).facts
      out := out ++ pre.push (.decl t c y (.zero t)) ++ ws.map fun (pl, e) => pl.write facts e
    | some i, _, _ =>
      let (pre, e?) ← storing i t (.decl t c y)
      out := out ++ pre
      if let some e := e? then out := out.push (.decl t c y e)
      learn y t e?
    -- An uninitialized variable reads as zero in the core.
    | none, _, _ =>
      guard decl "uninitialized" none
      out := out.push (.decl t c y (zeroOf t))
      learn y t (some (zeroOf t))
    modify fun st => { st with vars := st.vars.insert x { c := y, t, kind := .scalar } }
  return out

/-- The length of the array that `decl` declares: the one it gives, or `k`. -/
meta partial def arrayLen (decl : Syntax) (k : Nat) : FnM Nat := do
  let n ← match optional? decl[2][1] with
    | some n => do
      let v ← constOf n
      if v ≤ 0 then refuse decl "an array needs a length"
      pure v.toNat
    | none => pure k
  if n == 0 then refuse decl "an array needs a length"
  return n

/-- The length of the array that `decl` declares, and the elements its initializer gives. -/
meta partial def arrayInit (decl : Syntax) : FnM (Nat × Array Syntax) := do
  let init := (if decl[3].getNumArgs == 2 then some decl[3][1] else none).map (·[0])
  let items ← match init with
    | none => pure #[]
    | some i =>
      unless isBrace i do refuse decl "an array is initialized only with braces or a string"
      pure i[1].getSepArgs
  let n ← arrayLen decl items.size
  if items.size > n then refuse decl "more elements than the array holds"
  return (n, items)

/-- The length of the array of `t`s that `decl` declares and the bytes of the string initializing
it, if one does: the core's `c_str%`, of which the array keeps the first elements, zero after. -/
meta partial def stringInit? (decl : Syntax) (t : Ty) : FnM (Option (Nat × List UInt8)) := do
  let some i := (if decl[3].getNumArgs == 2 then some decl[3][1][0] else none) | return none
  unless i.isOfKind ``eStr do return none
  -- C initializes only an array of a character type from a string.
  unless t == .i8 || t == .u8 do
    refuse decl "a string initializes only an array of `int8_t` or `uint8_t`"
  let bs ← match strLitBytes i[0] with
    | .ok bs => pure bs
    -- Unreachable: `c_str%` has already rejected the source.
    | .error msg => refuse i msg
  let n ← arrayLen decl (bs.length + 1)
  -- The core keeps the first `n` bytes, where C refuses the initializer.
  if bs.length > n then refuse decl "the string is longer than the array"
  return some (n, bs)

/-- The length and the elements given of the array that `decl` declares, of `t`s. Elements that are
or hold a union are given braces only if `unions`, for a static array, whose bytes outside the
members given are zero once `coverUnions` gives each union's all (see `transInit`). -/
meta partial def arrayDecl (decl : Syntax) (t : Ty) (unions := false) : FnM (Nat × List E) := do
  let (n, items) ← arrayInit decl
  let (pre, es) ← hoisting <| items.mapM fun a =>
    if unions && isBrace (unparen a) then transInit a (unparen a)[1].getSepArgs t (unions := true)
    else transValue a t
  unless pre.isEmpty do refuse decl "a call that writes something in an initializer"
  return (n, es.toList)

/-- The statement `s`, and whether what follows it is never reached. -/
meta partial def transStmtM (s : Syntax) : FnM (Array S) := do
  if s.isOfKind choiceKind then
    if let some d := s.getArgs.find? (·.isOfKind ``sDecl) then return ← transStmtM d
    refuse s "ambiguous"
  match s.getKind with
  | ``sBlock =>
    -- A bare block's statements join those around it, its variables renamed where they must be.
    let vars := (← get).vars
    let mut out := #[]
    for t in s[0][1].getArgs do
      out := out ++ (← transStmtM t)
    modify fun st => { st with vars }
    return out
  | ``sDecl => transDecls s[0]
  | ``sSimple => transAssignS s[0]
  | ``sExpr =>
    let e := unparen s[0]
    if e.isOfKind ``eCall then
      let (pre, r) ← hoisting (transCall e (some fun _ => none))
      -- A result nobody uses is not stored.
      match pre.back?, r with
      | some (.call (some (.decl ..)) f args), some _ => return pre.pop.push (.call none f args)
      | _, some x => if let .call _ f args := x.e then
          return pre.push (.call none f (args.map .val))
      | _, _ => pure ()
      return pre
    let (pre, _) ← hoisting (transE e)
    return pre
  | ``sBreak =>
    modify fun st => { st with breaks := st.breaks.push st.facts }
    return #[.brk]
  | ``sContinue =>
    backEdge
    return (← stepsHere).push .cont
  | ``sReturn =>
    match optional? s[1], (← get).ret with
    | none, _ => return #[.ret none]
    | some e, some (t, _) =>
      let (pre, e?) ← storing e t .ret
      return match e? with
        | some e => pre.push (.ret (some e))
        | none => pre
    -- The elaborator lets a `void` function return a call of one.
    | some e, none => refuse e "a `void` function returns no value"
  | ``sIf =>
    let (pre, c) ← hoisting (transCondE s[2])
    checkOrder s[2] pre [c]
    let facts := (← get).facts
    modify fun st => { st with facts := assume facts c true }
    let a ← transBlock s[4]
    let fa := (← get).facts
    modify fun st => { st with facts := assume facts c false }
    let b ← match optional? s[5] with
      | some _ => transBlock s[5][1]
      | none => pure .skip
    let fb := (← get).facts
    modify fun st => { st with
      facts := if a.exits then fb else if b.exits then fa else joinFacts fa fb }
    return pre.push (.ite c a b)
  | ``sWhile => loopWith #[s[2], s[4]] fun kept => do
    enterLoop #[s[2], s[4]] kept
    let (pre, c) ← hoisting (transCondE s[2])
    checkOrder s[2] pre [c]
    -- The loop ends after the condition's calls, where it fails.
    let tested := (← get).facts
    modify fun st => { st with facts := assume tested c true }
    let body ← withSteps none (transBlock s[4])
    unless body.exits do backEdge
    let edges := (← get).edges
    modify fun st => { st with facts := assume tested c false }
    if pre.isEmpty then return (#[.while c body], edges)
    -- The calls in the condition are made at the top of each iteration.
    return (#[.while (.lit .bool 1) (seqOf (pre ++ #[.ite (.not c) .brk .skip, body]))], edges)
  | ``sDoWhile => loopWith #[s[1], s[4]] fun kept => do
    enterLoop #[s[1], s[4]] kept
    let top := (← get).facts
    let outer := (← get).vars
    let visible := (← get).visible
    let body ← withSteps none (seqOf <$> transStmtM s[1])
    unless body.exits do backEdge
    -- The condition is tested with what the end of the body and each `continue` know, and the loop
    -- goes back to its top from after it, where it holds, with what its calls wrote forgotten.
    let ends := (← get).edges
    let atCheck := match ends.toList with
      | f :: fs => fs.foldl joinFacts f
      | [] => top
    modify fun st => { st with facts := atCheck, vars := outer }
    -- The calls in the condition are made each time it is checked: after the body, where they
    -- may not reuse a name of the body's, or, as `continue` jumps to the check, at the top of each
    -- iteration after the first, in a block of their own.
    let (pre, c) ← hoisting (transCondE s[4])
    checkOrder s[4] pre [c]
    let check := seqOf (pre.push (.ite (.not c) .brk .skip))
    let after := (← get).facts
    let edges := if ends.isEmpty then #[] else #[assume after c true]
    modify fun st => { st with facts := assume after c false }
    let loop ← if pre.isEmpty then pure (.doWhile body c)
      else if containsKind ``sContinue loopKinds s[1] then do
        let first ← declareName s "first"
        pure (.for (.decl .bool "bool" first (.lit .bool 1)) (.lit .bool 1)
          [.assign first (.lit .bool 0)] (.seq (.ite (.not (.var .bool first)) check .skip) body))
      else pure (.while (.lit .bool 1) (.seq body check))
    modify fun st => { st with visible }
    return (#[loop], edges)
  | ``sFor => innerScope do
    let mut out := #[]
    let mut init := S.skip
    if let some i := optional? s[2] then
      let i := i[0]
      let ss ← if i.isOfKind ``cvardecl then transDecls i
        else i.getSepArgs.foldlM (fun acc a => (acc ++ ·) <$> transAssignS a) #[]
      -- C's `for` has one declaration; the others go before it.
      if ss.size == 1 && (ss[0]! matches .decl .. | .assign ..) then init := ss[0]!
      else out := ss
    let steps := s[6].getSepArgs
    let parts := #[s[4], s[8]] ++ steps
    let (decls, first) := (out, init)
    decls.append <$> loopWith parts fun kept => do
      enterLoop parts kept
      let top := (← get).facts
      -- Steps that are each one assignment C can make go in the `for`'s line. Others, a call that
      -- writes something or an element whose index may be out of bounds, go at the end of the body
      -- and before each of its `continue`s, as the core makes them (see `stepsHere`).
      let before ← get
      let guards := (← getThe PrintState).guards
      let stepS ← steps.mapM transAssignS
      let simple := stepS.all fun
        | #[.assign ..] | #[.store ..] | #[.set ..] => true
        | _ => false
      -- The guards of steps translated again where they are printed are recorded there.
      unless simple do
        set before
        modifyThe PrintState fun st => { st with guards }
      modify fun st => { st with facts := top }
      let (pre, c) ← match optional? s[4] with
        | some c => do
          let (pre, e) ← hoisting (transCondE c)
          checkOrder c pre [e]
          pure (pre, e)
        | none => pure (#[], .lit .bool 1)
      -- The loop ends after the condition's calls, where it fails.
      let tested := (← get).facts
      modify fun st => { st with facts := assume tested c true }
      -- The calls in the condition are made at the top of each iteration, after the steps.
      let (test, checked) : E × (S → S) := if pre.isEmpty then (c, id)
        else (.lit .bool 1, .seq (seqOf (pre.push (.ite (.not c) .brk .skip))))
      -- The steps are translated with what the top knows, and made where the loop goes back to it.
      -- So the facts before them are checked against the top too, though the top is reached only
      -- after them: their tests were left out by what the top knows.
      let after (edges : Array Facts) : Array Facts := edges ++ edges.map fun f =>
        (stepS.foldlM (fun f (ss : Array S) => ss.foldlM stepFacts f) f).getD {}
      if simple then
        let body ← withSteps none (transBlock s[8])
        unless body.exits do backEdge
        let edges := after (← get).edges
        modify fun st => { st with facts := assume tested c false }
        return (#[.for first test (stepS.toList.map (·[0]!)) (checked body)], edges)
      let lowered := some (steps, (← get).vars, top)
      let body ← innerScope <| withSteps lowered do
        let body := seqOf (← transStmtM s[8])
        if body.exits then return body
        backEdge
        return seqOf (#[body] ++ (← stepsHere))
      let edges := after (← get).edges
      modify fun st => { st with facts := assume tested c false }
      return (#[.for first test [] (checked body)], edges)
  | ``sSwitch => transSwitchS s
  | _ => refuse s "this statement is not supported"

meta partial def transSwitchS (s : Syntax) : FnM (Array S) := do
  let (pre, e) ← hoisting (return promote (← transE s[2]))
  -- The elaborator lets a `bool` through with `case true:`.
  if e.t == .bool || e.t.isPtr then refuse s[2] "a `switch` is on an integer"
  checkOrder s[2] pre [e.e]
  let facts := (← get).facts
  let mut labels : Array E := #[]
  let mut isDefault := false
  let mut cases := #[]
  let mut default? := none
  let mut after : Option Facts := none
  let mut seen : Array Int := #[]
  for c in s[5].getArgs do
    let label := if c[0].getNumArgs == 1 then c[0][0] else c[0]
    if label.getNumArgs == 2 then
      let l := conv (← transE label[1]) e.t
      let some v := l.const? | refuse label "not a constant"
      if seen.contains v then refuse label "this case is already taken"
      seen := seen.push v
      labels := labels.push l
    else isDefault := true
    let stmts := c[2].getArgs.map (·[0])
    if stmts.isEmpty then continue
    let stmts := if stmts.back!.isOfKind ``sBreak then stmts.pop else stmts
    modify fun st => { st with facts }
    let body ← innerScope do
      let mut out := #[]
      for t in stmts do out := out ++ (← transStmtM t)
      return seqOf out
    unless body.exits do
      let f := (← get).facts
      after := some (match after with
        | some g => joinFacts f g
        | none => f)
    if isDefault then default? := some body else cases := cases.push (labels.toList, body)
    labels := #[]
    isDefault := false
  let end_ := match after, default? with
    | some f, some _ => f
    | some f, none => joinFacts f facts
    | none, _ => facts
  modify fun st => { st with facts := end_ }
  return pre.push (.switch e.e cases.toList default?)

/-- What holds where any implementation of the module `m` begins: the conjuncts of an invariant
that read only `m`'s scalar static variables and constants. The invariant is one that `refines
initially` proves of the static variables' initial values and the refinement of each
implementation of `m` proves kept, here or in a module imported: then it holds before each call
C makes, for nothing but those implementations writes the static variables. None otherwise, and
none where the file exports a function of `m` that is not one of them, as `c_source% [f]` does:
C may call it, and it keeps nothing. -/
meta partial def invariantOf (m : Name) : PrintM (Array E) := do
  if let some es := (← get).invariants[m]? then return es
  let env ← getEnv
  let decls := sourcesOfModule env m
  let exports := decls.filter (·.kind == "implements")
  let proved := (refinementsProved env).filter (·.mod == m)
  let others := (← get).exported.any fun e => e.mod == m && !exports.any (·.name == e.name)
  let kept (inv : Name) := exports.all fun e =>
    proved.any fun r => !r.initially && r.fn == e.name && r.inv == some inv
  let inv? := proved.findSome? fun r =>
    if r.initially then r.inv.filter fun inv => !exports.isEmpty && !others && kept inv else none
  -- `bool inv(void) { return c; }`.
  let c? : Option (CSource × Syntax) := do
    let src ← decls.find? fun (e : CSource) => e.kind == "function" && some e.name == inv?
    let [ret] := src.stx[8][1].getArgs.toList | none
    if !ret.isOfKind ``sReturn then none
    return (src, ← optional? ret[1])
  let mut es := #[]
  if let some (src, c) := c? then
    let scalars := (← get).statics.fold (init := (#[] : Array String)) fun xs (mod, _) (v : Var) =>
      if mod == m && v.kind == .scalar then xs.push v.c else xs
    for c in conjuncts c do
      -- What the translation records is the invariant's, which is not printed.
      let saved ← get
      let r ← try some <$> (hoisting (transCondE c)).run' { src } catch _ => pure none
      set saved
      if let some (#[], e) := r then
        if readsOnly scalars e then es := es.push e
  modify fun st => { st with invariants := st.invariants.insert m es }
  return es

/-- What holds where the implementation `src` begins, when C calls it (`invariantOf`). Nothing for
one that a function of its module calls, which may call it where the invariant does not hold, nor
for a function that is not an implementation, which `c_source% [f]` prints as one. -/
meta partial def assumedAt (src : CSource) : PrintM (Array E) := do
  let decls := sourcesOfModule (← getEnv) src.mod
  unless decls.any fun e => e.kind == "implements" && e.name == src.name do return #[]
  let last : Name → String
    | .str _ x => x
    | _ => ""
  if decls.any fun e => (calleesIn e.stx).any (last ·.getId == last src.name) then return #[]
  invariantOf src.mod

/-- Translates the function `src`, adding it to those printed. -/
meta partial def transFn (src : CSource) : PrintM Callee := do
  let key := (src.mod, src.name)
  let d := src.stx
  let c := src.name.getString!
  modify fun st => { st with open_ := st.open_.push key }
  let go : FnM Callee := do
    if reservedWords.contains c then refuse d[4] s!"`{c}` is a word of C or its headers: rename it"
    let ps := d[6].getSepArgs
    -- C code calling an implementation would pass its own `char`, which is unsigned in the kernel
    -- and on ARM64 Linux, and signed in the core. Only the printed C calls a `static` function,
    -- which spells it `int8_t`, as it does a local's.
    if src.kind == "implements" then
      for t in #[d[2]] ++ ps.map (·[1]) do
        if isChar t then
          refuse t "`char` is unsigned on some targets and in the kernel: write `int8_t` or `uint8_t`"
    let (ret, params) ← signature d
    -- Only the printed C calls a `static` function, and it passes the array's own length; C code
    -- would have to be trusted to.
    if src.kind == "implements" then
      if let some v := params.find? (·.kind matches .array _) then
        refuse d[4] s!"`{v.c}`: a function C code calls cannot take an array: C does not pass its \
          length"
    let mut vars : Std.HashMap Name Var := {}
    for v in params do
      let _ ← declareName d[4] v.c
      if let .array (.var len) := v.kind then
        let _ ← declareName d[4] len
      vars := vars.insert (.mkSimple v.c) v
    modify fun st => { st with ret, vars }
    -- Its preconditions, the `assert`s it begins with, hold here: each call is checked to meet them.
    let stmts := d[8][1].getArgs
    let asserts := stmts.toList.takeWhile (assertCond? · |>.isSome)
    if let some a := asserts.head? then
      if src.kind == "implements" then
        refuse a "a function C code calls cannot assume a precondition: nothing checks its callers"
    let scalars := params.filterMap fun v => if v.kind == .scalar then some v.c else none
    let mut pre := #[]
    for a in asserts do
      let some cs := assertCond? a | continue
      -- The elaborator refuses a call in one.
      let e ← transCondE cs
      unless readsOnly scalars e do
        refuse cs "a precondition reads only constants and the function's parameters that are \
          numbers or `bool`"
      pre := pre.push e
      modify fun st => { st with facts := assume st.facts e true }
    -- When C calls it, the invariant its module's refinements prove holds.
    let holds ← if src.kind == "implements" then assumedAt src else pure #[]
    for e in holds do modify fun st => { st with facts := assume st.facts e true }
    -- A call of itself writes at least what its own pointers and static variables say; its
    -- callers learn more once it is translated.
    let callee : Callee := { c, ret, params, pure := false, pre }
    modifyThe PrintState fun st => { st with callees := st.callees.insert key callee }
    let mut out := #[]
    -- The guards recorded from here on are this function's, and those of the functions it calls
    -- that are translated on the way.
    let guardsBefore := (← getThe PrintState).guards.size
    for t in stmts.extract asserts.length do out := out ++ (← transStmtM t)
    let body := seqOf out
    -- Strict, the printed C is the source's, with no guards: the source shows what each needs.
    if src.strict then
      let guards := (← getThe PrintState).guards.extract guardsBefore
      if let some g := guards.find? (·.fn == toString src.name) then
        throwRefusal { fn := g.fn, construct := g.construct, reason := g.reason }
    let statics ← staticNames
    -- One taking an array is called as a statement, `Arg.arr` passing the array.
    let callee := { callee with pure := pureS statics body && params.all (·.kind == .scalar) }
    let texts := (ps.filter (!isVoidParam ·)).zip params |>.map fun (p, v) => match v.kind with
      | .array (.var len) => s!"{if v.isConst then "const " else ""}{tyText p[1]} *{v.c}, size_t {len}"
      | _ => cParamText (if isChar p[1] then p.setArg 1 (mkIdent `int8_t) else p)
    let sig := s!"{tyText d[2]} {"".pushn '*' d[3].getNumArgs}{c}{cParamList texts}"
    let outs := params.toList.filter (·.kind == .out) |>.map ("*" ++ ·.c)
    let params := params.toList.map fun v => (if v.kind == .out then "*" ++ v.c else v.c, v.t)
    let isStatic := src.kind != "implements"
    let fn : Fn :=
      { name := c, sig, params, outs, ret := ret.map (·.1), static := isStatic, body, pre := pre.toList
        holds := holds.toList }
    if (← getThe PrintState).fns.any (·.name == c) then
      refuse d[4] s!"two functions are named `{c}`"
    modifyThe PrintState fun st => { st with
      callees := st.callees.insert key callee, fns := st.fns.push fn }
    return callee
  let r ← go.run' { src }
  modify fun st => { st with open_ := st.open_.pop }
  return r

end

/-! ### Files -/

/-- `e` with each scalar in it its constant, if it is a constant. -/
meta partial def foldConst (e : E) : Option E :=
  match e with
  | .zero _ => some e
  | .init t ms => do return .init t (← ms.mapM fun (m, e) => return (m, ← foldConst e))
  | e => do return .lit e.ty (← e.const?)

/-- `bs` with the `w` low bits of `v` at bit `off`: bit `k % 8` of byte `k / 8`, as the core lays
out a value. -/
meta def putBits (bs : Array UInt8) (off w : Nat) (v : Int) : Array UInt8 :=
  let v := (v % 2 ^ w).toNat
  (List.range w).foldl (init := bs) fun bs i =>
    let k := off + i
    if v.testBit i then bs.modify (k / 8) (· ||| (1 <<< (k % 8).toUInt8)) else bs

/-- The `w` bits of `bs` from bit `off`, as `putBits` writes them. -/
meta def getBits (bs : Array UInt8) (off w : Nat) : Nat :=
  (List.range w).foldl (init := 0) fun v i =>
    let k := off + i
    if bs[k / 8]!.toNat.testBit (k % 8) then v + 2 ^ i else v

/-- `bs` with the constant struct or union `e` written at bit `off`. -/
meta partial def putValue (bs : Array UInt8) (off : Nat) (e : E) : FnM (Array UInt8) := do
  let .init t ms := e | return bs
  let l ← layoutOf t
  ms.foldlM (init := bs) fun bs (n, v) => do
    let some m := l.members.find? (·.name == n) | throwError "unreachable: no member `{n}`"
    if let some x := v.const? then return putBits bs (off + m.offset) m.bits x
    putValue bs (off + m.offset) v

/-- The struct or union `t` whose bytes from bit `off` of `bs` are given, as an initializer: a union
through a member that holds them all (`coversUnion`), and a struct through its members that are not
all zero, which C then zeroes. An array member is given by its elements, which an initializer here
cannot, so one that must be given is refused. -/
meta partial def valueOfBytes (s : Syntax) (bs : Array UInt8) (off : Nat) (t : Ty) : FnM E := do
  let env ← getEnv
  let l ← layoutOf t
  let ms ← if l.isUnion then
      let (scalars, arrays) := l.members.partition (·.count.isNone)
      -- The largest member holds every byte another holds: `aggTy` refuses the union otherwise.
      let some m := (scalars ++ arrays).find? (coversUnion env l) |
        throwError "unreachable: no member of `{l.cType}` holds all its bytes"
      pure #[m]
    else pure l.members
  let mut out := []
  for m in ms do
    let start := off + m.offset
    if !l.isUnion && getBits bs start (if m.isBitField then m.bits else m.extent * 8) == 0 then
      continue
    if m.count.isSome then
      refuse s s!"only the array `{m.name}` of `{l.cType}` holds all the bytes the core gives it, \
        and Clang leaves those outside the member a static initializer gives `undef`"
    let mt ← memberTy s m
    let v ← if mt.isAgg then valueOfBytes s bs start mt else
      let x := getBits bs start m.bits
      if mt == .bool && x > 1 then
        refuse s s!"the `bool` member `{m.name}` of `{l.cType}` is given a byte other than 0 or 1"
      pure (.lit mt (if mt.signed && x ≥ 2 ^ (m.bits - 1) then x - 2 ^ m.bits else x))
    out := out ++ [(m.name, v)]
  if out.isEmpty then return .zero t
  return .init t out

/-- The constant `e`, of a static variable, with every union in it given through a member that
holds all its bytes. Clang gives the bytes outside the member initialized `undef`, even for `{}`
(GCC zeroes them), where the core has zeros. -/
meta partial def coverUnions (s : Syntax) (e : E) : FnM E := do
  let env ← getEnv
  -- `t` given the bytes `bs` through covering members, checked to give the same bytes: a bit field
  -- holds only some of the bits of its bytes.
  let rebuilt (t : Ty) (bs : Array UInt8) : FnM E := do
    let e ← valueOfBytes s bs 0 t
    unless (← putValue (Array.replicate bs.size 0) 0 e) == bs do
      refuse s s!"the bytes of `{t.c}` given cannot all be given through one member of each union"
    return e
  match e with
  | .zero t@(.agg _ true) =>
    let l ← layoutOf t
    if !l.isUnion || l.members[0]?.all (coversUnion env l) then return e
    rebuilt t (Array.replicate l.size 0)
  | .init t ms =>
    let l ← layoutOf t
    if let [(n, _)] := ms then
      if l.isUnion && !(l.members.find? (·.name == n)).all (coversUnion env l) then
        return ← rebuilt t (← putValue (Array.replicate l.size 0) 0 e)
    return .init t (← ms.mapM fun (n, v) => return (n, ← coverUnions s v))
  | e => return e

/-- The static variables of the module printed: their declarations, and how its functions see
them. -/
meta def addStatics : PrintM Unit := do
  let (imported, new) := sourceExt.getState (← getEnv)
  let mods := (← get).mods
  for src in imported.push new |>.flatMap id do
    unless src.kind == "static" && mods.contains src.mod do continue
    let d := src.stx
    let decl := d[2].getSepArgs[0]!
    let x := decl[1].getId
    let go : FnM (Var × String × CAst.Globals) := do
      if reservedWords.contains x.toString then
        refuse decl s!"`{x}` is a word of C or its headers: rename it"
      let (t, c) ← valueTy d[1] decl[0].getNumArgs
      let head := "static " ++ CAst.declText c x.toString
      let value (e : E) : FnM Int := do
        let some v := e.const? | refuse decl "its initial value is not a constant"
        return v
      let folded (e : E) : FnM E := do
        let some e := foldConst e | refuse decl "its initial value is not a constant"
        return e
      if decl[2].getNumArgs > 0 && t.isAgg then
        let (n, es) ← arrayDecl decl t (unions := true)
        let es ← es.mapM fun e => do coverUnions decl (← folded e)
        let init := if es.isEmpty then "" else s!" = \{{", ".intercalate (es.map E.initText)}}"
        -- The semantics does not cover structs and unions: no value of theirs is recorded.
        let v : Var := { c := x.toString, t, kind := .array (.const n), static := true }
        return (v, s!"{head}[{n}]{init};",
          {})
      if t.isAgg then
        let init := if decl[3].getNumArgs == 2 then some decl[3][1][0] else none
        let e ← match init with
          | none => pure (.zero t)
          -- A static variable's bytes outside the members given are zero, and `coverUnions` gives
          -- a union's all.
          | some i =>
            if isBrace i then transInit i i[1].getSepArgs t (unions := true) else transValue i t
        let init ← match ← folded e with
          | .zero _ => pure ""
          | e => do pure (" = " ++ (← coverUnions decl e).initText)
        return ({ c := x.toString, t, kind := .scalar, static := true }, s!"{head}{init};", {})
      if decl[2].getNumArgs > 0 then
        let (n, vs, str?) ← match ← stringInit? decl t with
          | some (n, bs) =>
            -- As for a local, with no room for the zero the bytes are given as elements.
            pure (n, bs.map (t.wrap ·.toNat), if bs.length < n then some bs else none)
          | none =>
            let (n, es) ← arrayDecl decl t
            pure (n, ← es.mapM value, none)
        let init := if vs.all (· == 0) then "" else match str? with
          | some bs => " = " ++ CAst.strLitText bs
          | none => s!" = \{{", ".intercalate (vs.map fun v => E.stored (.lit t v))}}"
        let vs := vs ++ List.replicate (n - vs.length) 0
        let v : Var := { c := x.toString, t, kind := .array (.const n), static := true }
        return (v, s!"{head}[{n}]{init};",
          { arrs := [(x.toString, t, vs)] })
      let init := if decl[3].getNumArgs == 2 then some decl[3][1][0] else none
      let v ← match init with
        | none => pure 0
        | some i => do
          let e ← transE i
          value (if t.isPtr then asPtr e t else conv e t)
      let init := if v == 0 then "" else " = " ++ E.stored (.lit t v)
      return ({ c := x.toString, t, kind := .scalar, static := true }, s!"{head}{init};",
        { vars := [(x.toString, t, v)] })
    -- A static variable that cannot be printed matters only to the functions using it, which
    -- are refused with its reason.
    let saved ← get
    match ← (try Except.ok <$> go.run' { src } catch e => pure (Except.error e)) with
    | .ok (v, text, g) =>
      if (← get).statics.fold (fun b _ w => b || w.c == v.c) false then
        throwRefusal { reason := s!"two static variables of the modules printed are named `{v.c}`: \
          rename one" }
      modify fun st => { st with
        statics := st.statics.insert (src.mod, .mkSimple x.toString) v,
        staticDecls := st.staticDecls.push text,
        globals := { vars := st.globals.vars ++ g.vars, arrs := st.globals.arrs ++ g.arrs } }
    | .error e =>
      set saved
      if let some r := refusalOf? e then
        modify fun st => { st with
          staticRefusals := st.staticRefusals.insert (src.mod, .mkSimple x.toString) r.reason }

/-- Checks that no macro of the file's constants renames something else in it. -/
meta def checkNames : PrintM Unit := do
  let st ← get
  for (_, c, _) in st.consts do
    if st.locals.contains c || st.statics.fold (fun b _ v => b || v.c == c) false ||
        st.fns.any (·.name == c) then
      throwRefusal { reason := s!"the constant `{c}` is a macro in C, and a variable or function \
        has the same name: rename one" }
    if st.members.contains c then
      throwRefusal { reason := s!"the constant `{c}` is a macro in C, and a struct member has the \
        same name: rename one" }
  for (_, v) in st.statics.toList do
    if st.locals.contains v.c || st.fns.any (·.name == v.c) then
      throwRefusal { reason := s!"the static variable `{v.c}` shares its name with a variable or \
        function: rename one" }
  for t in st.strnlens do
    let c := CAst.strnlenName t
    if st.locals.contains c || st.statics.fold (fun b _ v => b || v.c == c) false ||
        st.fns.any (·.name == c) then
      throwRefusal { reason := s!"`{c}` is the name of a function the printed C defines: rename it" }

/-- The parts of a printed file: what precedes its static variables, and the rest. -/
meta def printedParts (header? : Option String) (exports : Array Name) :
    PrintM (Array String × Array String) := do
  let env ← getEnv
  let types := (← get).types
  let own := if header?.isSome then modulesOf env exports else #[]
  let (hconsts, hs) ← (do
    -- What the header declares, it alone does.
    for f in exports do
      for u in usesOf env (f ++ `cExportUses) do declareType f u
    let hconsts ← if header?.isSome then headerConsts exports else pure #[]
    if header?.isSome then modify fun s => { s with decls := #[] }
    for t in types do declareType (.mkSimple "c_source%") t
    return hconsts : StateT HeaderState TermElabM _).run
      -- With a header, the file is an API's, and other APIs' types are theirs.
      { own }
  -- The header's constants are macros in the file too, which its names must not collide with.
  for (n, c, v) in hconsts do
    match (← get).consts.find? (·.2.1 == c) with
    | some (m, _) => unless m == n do
        throwRefusal { reason := s!"two constants are named `{c}`, one in the header: rename one" }
    | none => modify fun s => { s with consts := s.consts.push (n, c, v) }
  checkNames
  let st ← get
  let mut head := #[cIncludes hs.sysTypes]
  if let some h := header? then head := head.push (s!"#include \"{h}\"\n" ++ apiIncludes hs.apis)
  let block (ls : Array String) := "\n".intercalate ls.toList ++ "\n"
  unless hs.decls.isEmpty do
    head := head.push ("\n\n".intercalate (hs.decls.toList.map (·.2)) ++ "\n")
  let mut body := #[]
  let consts := st.consts.filter fun (n, _) => !hconsts.any (·.1 == n)
  unless consts.isEmpty do
    body := body.push (block (consts.map fun (_, c, v) => s!"#define {c} {v}"))
  unless st.externs.isEmpty do body := body.push (block (st.externs.map (·.2.1)))
  let used := st.staticDecls
  unless used.isEmpty do body := body.push (block used)
  -- The header declares the exports; a static function needs a prototype if one calling it is
  -- printed first.
  let forward := st.forward.filterMap fun k => st.callees[k]?.map (·.c)
  let protos := st.fns.filter fun f => if f.static then forward.contains f.name else header?.isNone
  unless protos.isEmpty do
    body := body.push (block (protos.map fun f => (if f.static then "static " else "") ++ f.sig ++ ";"))
  return (head, body ++ st.strnlens.map (CAst.strnlenFn · |>.print) ++ st.fns.map (·.print))

/-- The implementations of the module `m`, in the order it declares them. -/
meta def implementationsOf (ref : Syntax) (m : Name) : TermElabM (Array CSource) := do
  let env ← getEnv
  unless m == env.mainModule || (env.getModuleIdx? m).isSome do
    throwErrorAt ref "`{m}` is not an imported module"
  return (sourcesOfModule env m).filter (·.kind == "implements")

/-- The implementations of the modules `ms`. Of an API's modules, most have none, and before the
API has an implementation none has. -/
meta def implementationsIn (ms : Array Syntax) : TermElabM (Array CSource) :=
  ms.flatMapM fun m => implementationsOf m m.getId

/-- Translates `srcs`, and what they call, as functions of the modules `mods`: what they read of
the modules' static variables. -/
meta def printFns (mods : Array Name) (srcs : Array CSource) : PrintM Unit := do
  modify ({ · with mods, exported := srcs })
  addStatics
  for src in srcs do
    unless (← get).callees.contains (src.mod, src.name) do discard <| transFn src

end Print

namespace ApiRule
/-- `c_source% M`: a C file of the implementations in the module `M` and the functions they call,
which needs nothing of Lean. `c_source% M₁, M₂` prints those of several modules, such as all of an
API's, some of which have none. Modules without any, one or several, as an API's spec alone
before its implementation, print a file without functions. `c_source% M "api.h"`
includes the header `api.h`, which declares the exports and their types, instead of declaring
them. `c_source% [f, g]`: the functions `f` and `g`.

Compile it with `-fwrapv`, as the kernel does: signed overflow wraps in the core. -/
scoped syntax (name := cSourceTerm) (priority := high)
  "c_source%" (("[" ident,* "]") <|> (ident,+ (str)?)) : term
/-- `c_source_info% M`, for each argument of `c_source%`: what `c_source%` prints, as JSON, for
the checks of the printed file: `{"printed": true, "functions": [{"name", "static", "holds"}],
"externs": [...], "guards": [{"function", "construct", "kind", "needs"}]}`, the C functions the
file defines, with what each assumes of the invariant where it begins if anything (`invariantOf`),
the platform functions it calls and the tests and values it adds where the core defines what C
does not (`Print.Guard`), or
`{"printed": false, "refusal": {"function", "construct", "reason"}}`, the first construct the printer
refuses; and in both, `"entries"`, the same outcome for each function printed alone, with the
functions it calls. Errors other than refusals are errors here too. -/
scoped syntax (name := cSourceInfoTerm) (priority := high)
  "c_source_info%" (("[" ident,* "]") <|> (ident,+ (str)?)) : term
/-- `c_difftest% M₁, M₂`: a C program text that compares the functions of `c_source% M₁, M₂` with
those of `c_glue% M₁, M₂`, which run the code Lean compiles (see `CStyle.Difftest`). -/
scoped syntax (name := cDifftestTerm) (priority := high) "c_difftest%" ident,+ : term
/-- `c_ast% M₁, M₂` or `c_ast% [f, g]`: the program `c_source%` prints, as a `CStyle.CAst.Prog`,
which `CStyle.CSem` gives a meaning. -/
scoped syntax (name := cAstTerm) (priority := high) "c_ast%" (("[" ident,* "]") <|> ident,+) : term
/-- `c_fn% f`: the function `f` as `c_source%` prints it, a `CStyle.CAst.Fn`. -/
scoped syntax (name := cFnTerm) (priority := high) "c_fn%" ident : term
end ApiRule
namespace Ext.Api
attribute [scoped term_parser high] ApiRule.cSourceTerm
attribute [scoped term_parser high] ApiRule.cSourceInfoTerm
attribute [scoped term_parser high] ApiRule.cDifftestTerm
attribute [scoped term_parser high] ApiRule.cAstTerm
attribute [scoped term_parser high] ApiRule.cFnTerm
end Ext.Api

/-- `c_source%` where `CStyle.Ext.Api` is not open. -/
syntax (name := cSourceClosed) "c_source%" (("[" ident,* "]") <|> (ident,+ (str)?)) : term

@[term_elab cSourceClosed] meta def elabCSourceClosed : TermElab := fun stx _ =>
  throwErrorAt stx[0] "`c_source%` is the API pattern's, which needs `open CStyle.Ext.Api`"

open Print

meta def printedHeading : String := "// Generated by CStyle. Do not edit.
// Compile with -fwrapv, which the kernel's -fno-strict-overflow implies: signed overflow wraps.
"

/-- The function written in C that `f` names, printed as `c_source% [f]` prints it. -/
meta def sourceOf (f : Syntax) : TermElabM CSource := do
  let (imported, new) := sourceExt.getState (← getEnv)
  let ns ← getCurrNamespace
  let p (e : CSource) := (e.name == f.getId || e.name == ns ++ f.getId) && e.kind != "static"
  let some e := (new.find? p) <|> imported.findSome? (·.find? p) |
    throwErrorAt f "`{f.getId}` is not a function written in C"
  return { e with kind := "implements" }

/-- What `c_source%`'s argument `arg` prints: the modules of its functions, the functions, the
header the file includes, and the exports it declares. -/
meta def sourcesOf (arg : Syntax) :
    TermElabM (Array Name × Array CSource × Option String × Array Name) :=
  withRef arg do
    if arg[0].isToken "[" then
      let srcs ← arg[1].getSepArgs.mapM sourceOf
      return (srcs.foldl (fun ms e => if ms.contains e.mod then ms else ms.push e.mod) #[], srcs,
        none, #[])
    else
      let srcs ← implementationsIn arg[0].getSepArgs
      return (arg[0].getSepArgs.map (·.getId), srcs, arg[1][0]?.bind (·.isStrLit?),
        srcs.map (·.name))

/-- The file printing `srcs`, functions of the modules `mods`, prints, and the state that printed
it. -/
meta def printFile (mods : Array Name) (srcs : Array CSource) (header? : Option String)
    (exports : Array Name) : TermElabM (String × PrintState) :=
  StateRefT'.run (s := ({} : PrintState)) do
    printFns mods srcs
    let (head, body) ← printedParts header? exports
    return printedHeading ++ "\n" ++ "\n".intercalate (head ++ body).toList

@[term_elab CStyle.ApiRule.cSourceTerm] meta def elabCSource : TermElab := fun stx _ => do
  let (mods, srcs, header?, exports) ← sourcesOf stx[1]
  let (text, _) ← withRef stx[1] <| printFile mods srcs header? exports
  return mkStrLit text

/-- `x`'s result, or the refusal it throws. Any other error is thrown. -/
meta def refusalOr (x : TermElabM α) : TermElabM (Except Refusal α) :=
  try .ok <$> x catch e =>
    match refusalOf? e with
    | some r => return .error r
    | none => throw e

meta def Print.Refusal.toJson (r : Refusal) : Json :=
  Json.mkObj [("function", Lean.toJson r.fn), ("construct", Lean.toJson r.construct),
    ("reason", Json.str r.reason)]

@[term_elab CStyle.ApiRule.cSourceInfoTerm] meta def elabCSourceInfo : TermElab := fun stx _ => do
  let (mods, srcs, header?, exports) ← sourcesOf stx[1]
  withRef stx[1] do
  -- Each function alone, with the functions it calls: a refusal stops the whole file at the first.
  let entries ← srcs.mapM fun src => do
    let r ← refusalOr <| (printFns mods #[src] *> checkNames).run' {}
    return Json.mkObj <| ("name", Json.str (toString src.name)) :: match r with
      | .ok _ => [("printed", Json.bool true)]
      | .error r => [("printed", Json.bool false), ("refusal", r.toJson)]
  let fields ← match ← refusalOr (printFile mods srcs header? exports) with
    | .ok (_, st) => pure [
        ("printed", Json.bool true),
        ("functions", Json.arr <| st.fns.map fun f =>
          Json.mkObj <| [("name", Json.str f.name), ("static", Json.bool f.static)] ++
        if f.holds.isEmpty then [] else [("holds", Json.arr (f.holds.toArray.map (Json.str ·.text.1)))]),
        ("externs", Json.arr <| st.externs.map fun (c, _) => Json.str c),
        ("guards", Json.arr <| st.guards.map fun g =>
          Json.mkObj [("function", Json.str g.fn), ("construct", Json.str g.construct),
            ("kind", Json.str g.kind), ("needs", Lean.toJson g.needs)])]
    | .error r => pure [("printed", Json.bool false), ("refusal", r.toJson)]
  return mkStrLit ((Json.mkObj (fields ++ [("entries", Json.arr entries)])).compress ++ "\n")


meta section

deriving instance ToExpr for CAst.Ty
deriving instance ToExpr for CAst.Op
deriving instance ToExpr for CAst.Cmp
deriving instance ToExpr for CAst.Len
deriving instance ToExpr for CAst.Place, CAst.E
deriving instance ToExpr for CAst.Arg
deriving instance ToExpr for CAst.Dest
deriving instance ToExpr for CAst.S
deriving instance ToExpr for CAst.Fn
deriving instance ToExpr for CAst.Globals

end

/-- The function `f` as `c_source% [f]` prints it, and the static variables of its module. -/
meta def printedFn (f : Syntax) : TermElabM (Fn × CAst.Globals) := do
  StateRefT'.run' (s := ({} : PrintState)) do
    let src ← sourceOf f
    printFns #[src.mod] #[src]
    checkNames
    let st ← get
    let some fn := st.fns.find? (·.name == src.name.getString!) | throwErrorAt f "unreachable"
    return (fn, st.globals)

@[term_elab CStyle.ApiRule.cFnTerm] meta def elabCFn : TermElab := fun stx _ => do
  return toExpr (← printedFn stx[1]).1

@[term_elab CStyle.ApiRule.cAstTerm] meta def elabCAst : TermElab := fun stx _ => do
  -- `sourcesOf` takes `c_source%`'s modules and header, `M₁, M₂ "h.h"`, where this has no header.
  let arg := if stx[1][0].isToken "[" then stx[1] else mkNullNode #[stx[1], mkNullNode]
  let (mods, srcs, _, _) ← sourcesOf arg
  let (fns, globals) ← withRef stx[1] <| StateRefT'.run' (s := ({} : PrintState)) do
    printFns mods srcs
    checkNames
    let st ← get
    return (st.fns, st.globals)
  return mkApp2 (mkConst ``CAst.Prog.mk) (toExpr fns.toList) (toExpr globals)

/-! ### Differential tests -/

namespace Print

/-- The part of a differential test that does not depend on the functions. -/
meta def difftestPrelude : String := "#include <stdio.h>
#include <string.h>

// Platform calls answer from `rng` and are noted in `log`, the same for both sides of a call.
struct side { uint64_t rng, log; };
static struct side sides[2], *side = &sides[0];
static uint64_t master = 0x9e3779b97f4a7c15ull;
static uint64_t seen[16];

static uint64_t next_random(uint64_t *s) {
  uint64_t x = *s += 0x9e3779b97f4a7c15ull;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ull;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebull;
  return x ^ (x >> 31);
}

// Mostly small numbers, values seen before and the edges of types.
__attribute__((unused)) static uint64_t pick(uint64_t *s) {
  uint64_t r = next_random(s);
  uint64_t v = r >> 8;
  switch (r & 15) {
  case 0: case 1: case 2: return 0;
  case 3: case 4: case 5: case 6: return v % 5;
  case 7: case 8: return v % 70;
  case 9: case 10: return s == &master ? seen[v % 16] : v % 3;
  case 11: return -(uint64_t)(v % 4) - 1;
  case 12: return ((uint64_t)1 << (v % 64)) - (v >> 6) % 3;
  case 13: return v & 0xffffffff;
  default: return next_random(s);
  }
}

__attribute__((unused)) static void note(uint64_t v) {
  side->log = (side->log ^ v) * 0x100000001b3ull + 1;
}
"

/-- The bits of the C expression `e` of type `t`, as a `uint64_t`. -/
meta def toBits (t : Ty) (e : String) : String :=
  if t.isPtr then s!"(uint64_t)(uintptr_t){e}" else s!"(uint64_t){e}"

/-- A value of type `t`, spelled `c`, from the bits `e`. -/
meta def ofBits (t : Ty) (e : String) : String :=
  match t with
  | .ptr _ => s!"({t.c})(uintptr_t){e}"
  | .bool => s!"(({e}) & 1) != 0"
  | _ => s!"({t.c}){e}"

/-- The platform call `c`, whose answers are random and whose arguments are noted. -/
meta def externStub (c proto : String) (ret : Option (Ty × String)) (params : Array Var) : String :=
  let notes := params.map fun p =>
    s!"  note({toBits p.t (if p.kind == .out then "*" ++ p.c else p.c)});\n"
  let outs := params.filter (fun p => p.kind == .out && !p.isConst) |>.map fun p =>
    s!"  *{p.c} = {ofBits p.t "pick(&side->rng)"};\n"
  let result := match ret with
    | some (t, _) => s!"  return {ofBits t "pick(&side->rng)"};\n"
    | none => ""
  let name := "\"".intercalate ["", c, ""]
  s!"{(proto.dropEnd 1).toString} \{\n  for (const char *s = {name}; *s; s++) note((uint64_t)*s);\n\
    {String.join notes.toList}{String.join outs.toList}{result}}\n"

/-- The test of the `k`th function: one call of it on each side. -/
meta def callTest (k : Nat) (f : Callee) : String := Id.run do
  let mut src := s!"  case {k}: \{\n"
  let mut args : Array String := #[]
  for (p, i) in f.params.zipIdx do
    let t := p.t
    src := src ++ s!"    {CAst.declText t.c s!"a{i}"} = {ofBits t "pick(&master)"};\n"
    if p.kind == .out then
      src := src ++ s!"    {CAst.declText t.c s!"b{i}"}[2] = \{a{i}, a{i}};\n"
      args := args.push s!"&b{i}[#]"
    else args := args.push s!"a{i}"
  let call (side : Nat) (name : String) : String :=
    let args := ", ".intercalate (args.toList.map (·.replace "#" (toString side)))
    let call := s!"{name}({args})"
    s!"    side = &sides[{side}];\n    " ++
      (if f.ret.isSome then s!"r[{side}] = {call};\n" else s!"{call};\n")
  if let some (t, _) := f.ret then src := src ++ s!"    {CAst.declText t.c "r"}[2];\n"
  src := src ++ call 0 f.c ++ call 1 s!"cstyle_printed_{f.c}"
  let mut same := #["sides[0].log == sides[1].log"]
  if f.ret.isSome then same := same.push "r[0] == r[1]"
  for (p, i) in f.params.zipIdx do
    if p.kind == .out then same := same.push s!"b{i}[0] == b{i}[1]"
  src := src ++ s!"    if ({" && ".intercalate same.toList}) \{\n"
  let remember (t : Ty) (e : String) := s!"      seen[next_random(&master) % 16] = {toBits t e};\n"
  if let some (t, _) := f.ret then src := src ++ remember t "r[0]"
  for (p, i) in f.params.zipIdx do
    if p.kind == .out then src := src ++ remember p.t s!"b{i}[0]"
  src := src ++ "      break;\n    }\n"
  src := src ++ s!"    fprintf(stderr, \"call %u: {f.c} differs\\n\", call);\n"
  let show_ (label : String) (t : Ty) (e : String) :=
    s!"    fprintf(stderr, \"  {label}: %lld\\n\", (long long){toBits t e});\n"
  for (p, i) in f.params.zipIdx do
    src := src ++ show_ s!"argument {i + 1}" p.t s!"a{i}"
  for (who, j) in [("compiled by Lean", 0), ("printed as C", 1)] do
    if let some (t, _) := f.ret then src := src ++ show_ s!"{who}, result" t s!"r[{j}]"
    for (p, i) in f.params.zipIdx do
      if p.kind == .out then src := src ++ show_ s!"{who}, *argument {i + 1}" p.t s!"b{i}[{j}]"
  return src ++ "    if (sides[0].log != sides[1].log)\n      \
    fprintf(stderr, \"  the platform calls differ\\n\");\n    return 1;\n  }\n"

end Print

@[term_elab CStyle.ApiRule.cDifftestTerm] meta def elabCDifftest : TermElab := fun stx _ => do
  let ms := stx[1].getSepArgs
  let src ← StateRefT'.run' (s := ({} : PrintState)) <| withRef stx[1] do
    let srcs ← implementationsIn ms
    printFns (ms.map (·.getId)) srcs
    let (head, body) ← printedParts none #[]
    let st ← get
    let fs := srcs.filterMap fun e => st.callees[(e.mod, e.name)]?
    let renames := fs.map fun f => s!"#define {f.c} cstyle_printed_{f.c}\n"
    let undefs := fs.map fun f => s!"#undef {f.c}\n"
    let protos := st.fns.filter (!·.static) |>.map (·.sig ++ ";\n")
    let stubs := st.externs.map fun (c, proto, ret, params) => externStub c proto ret params
    let cases := fs.zipIdx.map fun (f, k) => callTest k f
    let join (xs : Array String) := String.join xs.toList
    return printedHeading ++ s!"// The implementations in {", ".intercalate (ms.toList.map (toString ·.getId))}, compiled by Lean and printed as C, make the \
      same random calls.\n\n" ++ "\n".intercalate head.toList ++ "\n" ++ join renames ++ "\n" ++
      "\n".intercalate body.toList ++ "\n" ++ join undefs ++ "\n" ++ join protos ++ "\n" ++
      difftestPrelude ++ "\n" ++ "\n".intercalate stubs.toList ++ s!"
// Makes `calls` random calls of both. Returns 1 at the first that differs.
uint32_t cstyle_difftest(uint32_t calls, uint32_t seed);
uint32_t cstyle_difftest(uint32_t calls, uint32_t seed) \{
  master += seed;
  for (unsigned call = 0; call < calls; call++) \{
  sides[0].rng = sides[1].rng = next_random(&master);
  sides[0].log = sides[1].log = 0;
  switch (next_random(&master) % {max fs.size 1}) \{
{join cases}  }
  }
  return 0;
}
"
  return mkStrLit src

end CStyle

end
