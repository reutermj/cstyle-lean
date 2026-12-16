module

public meta import Lean.Elab.Command
public import CStyle.Syntax

/-!
The move check (docs/pointers.md, "Moves").

A pointer, a heap array and a struct holding either own heap memory. Assigning one, passing it to
a parameter that keeps it, or returning it moves it: the variable or member it came from cannot be
used again until it is assigned. Lean would instead copy the value the first time either one is
written, and the program would see different values than C's.

The check runs after each function, over its C statements: a dataflow of which paths (`x`,
`x->next`, `s.items`) may have been moved, joined at branches and iterated over loops. A
`const T *` view copies nothing and moves nothing, and nothing can be written through it.

A view is a copy in Lean, though: a write to the object after the view was taken is not seen
through it, where C's view would see it. So the check follows where each view points, and reading
a part of a view that a write, or a call that may write, has changed since is an error.

Each function records the parameters it moves, `f.cConsumes`, so a call moves only the arguments
the callee keeps. A pointer passed to a function that only reads it stays usable.
-/

public section

namespace CStyle

open Lean Elab Command Term Meta

-- `s[i]` on `Syntax` leaves the goal `True`; close it before `get_elem_tactic`'s slower rules
-- (see `CStyle/Syntax.lean`).
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| exact True.intro)

/-- The Lean type of the C type `t`, or `Unit` if it has none: the function's own elaboration
reports that. -/
meta def quietType (t : Syntax) : TermElabM Expr := do
  let saved ← saveState
  try
    withoutErrToSorry do
      let e ← elabType (← liftMacroM <| transType ⟨t⟩)
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
  catch _ =>
    saved.restore
    return mkConst ``Unit

/-- A path through members: a variable and member names, `x->a.b` as `x.a.b`. -/
abbrev MPath := List Name

meta def MPath.show (p : MPath) : String := ".".intercalate (p.map toString)

/-- What the check knows about a variable. -/
structure MVar where
  /-- Its Lean type. -/
  type : Expr
  /-- A `const T *` view. -/
  isView : Bool := false
  /-- A parameter, by position. -/
  param? : Option Nat := none

/-- The paths that may have been moved, and where. A path rooted at a `const` view is instead a
part of the view that may be outdated, and the write that outdated it. -/
abbrev Moved := List (MPath × Syntax)

meta def Moved.union (a b : Moved) : Moved :=
  b.foldl (fun acc (p, s) => if acc.any (·.1 == p) then acc else acc ++ [(p, s)]) a

/-- Where a `const` view, or a pointer in it, may point. -/
structure ViewOf where
  /-- The view, `v`, or a pointer in it, `v.next`. -/
  view : MPath
  /-- The path of the object it points to, through variables other than views. -/
  source : MPath
  /-- It may point to an object below `source` too: a cursor, `v = v->next`. -/
  below : Bool := false

meta instance : BEq ViewOf where
  beq a b := a.view == b.view && a.source == b.source && a.below == b.below

/-- What the check knows at a point of the function. -/
structure Flow where
  moved : Moved := []
  views : List ViewOf := []

meta def Flow.union (a b : Flow) : Flow :=
  { moved := a.moved.union b.moved
    views := b.views.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) a.views }

meta def Flow.size (fl : Flow) : Nat := fl.moved.length + fl.views.length

structure MState where
  vars : Std.HashMap Name MVar := {}
  /-- Parameters moved somewhere, as a whole or in part. -/
  consumed : Array Nat := #[]
  /-- At each enclosing loop or `switch`: the states at its `break`s and `continue`s. -/
  breaks : List Flow := []
  continues : List Flow := []
  /-- Memo of `owns`. -/
  owning : Std.HashMap Name Bool := {}
  /-- The function checked, and the parameters it keeps as far as known, for its recursive
  calls. -/
  self : Name := .anonymous
  selfConsumes : Array Nat := #[]
  /-- Out-parameters, `T **p`: the caller's pointers, handed back when the function returns. -/
  handedBack : Array Name := #[]

abbrev MoveM := StateT MState TermElabM

/-- Whether a value of type `ty` owns heap memory: a pointer, an array, or a structure with a
member that does. -/
meta partial def owns (ty : Expr) : MoveM Bool := do
  if (← (ptrTarget? ty : TermElabM _)).isSome then return true
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isAppOfArity ``Array 1 || (← (heapArrElem? ty : TermElabM _)).isSome then return true
  let .const n _ := ty.getAppFn | return false
  if let some b := (← get).owning[n]? then return b
  let env ← getEnv
  unless isStructure env n do return false
  -- Assumed not while its own members are looked at: a structure containing itself does so
  -- through a pointer, which owns.
  modify fun s => { s with owning := s.owning.insert n false }
  let mut result := false
  for f in getStructureFields env n do
    let some proj := env.find? (n ++ f) | continue
    let .forallE _ _ fty _ := proj.type | continue
    if !fty.hasLooseBVars && (← owns fty) then
      result := true
      break
  modify fun s => { s with owning := s.owning.insert n result }
  return result

/-- The type of a member `f` of a value of type `ty`, through a pointer if `ty` is one. -/
meta def memberType? (ty : Expr) (f : Name) : MoveM (Option Expr) := do
  let mut ty ← whnfR (← instantiateMVars ty)
  if let some t ← (ptrTarget? ty : TermElabM _) then ty ← whnfR t
  let .const n _ := ty.getAppFn | return none
  let some proj := (← getEnv).find? (n ++ f) | return none
  let .forallE _ _ fty _ := proj.type | return none
  return if fty.hasLooseBVars then none else some fty

/-- The path an expression names, if it is a variable followed by members. -/
meta partial def pathOf? (e : Syntax) : Option MPath :=
  match e.getKind with
  | ``eVar =>
    let n := e[0].getId
    if n == `NULL then none else some n.components
  | ``eParen => pathOf? e[1]
  | ``eArrow | ``eMember => (pathOf? e[0]).map (· ++ [e[2].getId])
  | ``eDeref => pathOf? e[1]
  | _ => none

/-- The type of the value at path `p`, if known. -/
meta def pathType? (p : MPath) : MoveM (Option Expr) := do
  let x :: fields := p | return none
  let some v := (← get).vars[x]? | return none
  let mut ty := v.type
  for f in fields do
    let some t ← memberType? ty f | return none
    ty := t
  return some ty

meta def ownsPath (p : MPath) : MoveM Bool := do
  match ← pathType? p with
  | some ty => owns ty
  | none => return false

/-- Whether the root of `p` is a `const` view. -/
meta def isViewPath (p : MPath) : MoveM Bool := do
  let x :: _ := p | return false
  return (← get).vars[x]?.any (·.isView)

/-- Checks a use of the value at `p`. A use of the whole value fails if part of it was moved; a
read of a member or a test against `NULL` (`whole := false`) only if the value itself was. -/
meta def usePath (moved : Moved) (p : MPath) (ref : Syntax) (whole := true) : MoveM Unit := do
  let fileMap ← getFileMap
  for (q, at_) in moved do
    let prefixMoved := q.length ≤ p.length && p.take q.length == q
    let partMoved := whole && p.length < q.length && q.take p.length == p
    if prefixMoved || partMoved then
      let src (stx : Syntax) (p : MPath) := ((stx.reprint.map (·.trimAscii.toString)).filter (!·.isEmpty)).getD p.show
      let what := if prefixMoved then s!"`{src at_ q}` was moved" else s!"`{src at_ q}`, part of it, was moved"
      let pos := match at_.getPos? with
        | some pos =>
          let p := fileMap.toPosition pos
          s!" at line {p.line}"
        | none => ""
      if ← isViewPath q then
        let v := q.head!
        let write :=
          if at_.isOfKind ``eCall then s!"the call of `{at_[0].getId}`" else s!"`{src at_ q}`"
        throwErrorAt ref "`{src ref p}` cannot be read here: {write}{pos} changes what `{v}` \
          points to, and `{v}`, taken before it, would still show the old value. Take the view \
          again after it"
      throwErrorAt ref "`{src ref p}` cannot be used here: {what}{pos}. Assign it a new value \
        first, or copy from it into a `const` view instead of moving it"

/-- Outdates the parts of views that see the object at `o` change at `rel` in it (`[]`: anywhere),
or, if `deep` (a call that may write through `o`), anywhere in it or in objects it reaches. -/
meta def outdate (fl : Flow) (o rel : MPath) (ref : Syntax) (deep := false) : Flow :=
  fl.views.foldl (init := fl) fun fl e =>
    let part? :=
      if e.source.isPrefixOf o then
        some (if e.below then e.view else e.view ++ o.drop e.source.length ++ rel)
      else if deep && o.isPrefixOf e.source then some e.view
      else none
    match part? with
    | some q => { fl with moved := fl.moved.union [(q, ref)] }
    | none => fl

/-- The object an assignment to `lhs` writes, and where in it: `p->x` writes `x` of `p`; `*p` and
`p[i]` write `p`. -/
meta def written? (lhs : Syntax) : Option (MPath × MPath) :=
  let lhs := unparen lhs
  match lhs.getKind with
  | ``eArrow | ``eMember => (pathOf? lhs[0]).map (·, [lhs[2].getId])
  | ``eDeref => (pathOf? lhs[1]).map (·, [])
  | ``eIndex => (pathOf? lhs[0]).map (·, [])
  | _ => none

/-- Where views point once the object at `m` moves to `d`: those of it, or of objects it reaches,
follow it; those of what `d` held before see what nothing else reaches. -/
meta def moveViews (views : List ViewOf) (m d : MPath) : List ViewOf :=
  views.flatMap fun e =>
    let s := e.source
    let kept := if m.isPrefixOf s || d.isPrefixOf s then [] else [e]
    let moved :=
      if m.isPrefixOf s then [{ e with source := d ++ s.drop m.length }]
      else if s.isPrefixOf m then
        if e.below then [{ e with source := d }]
        else [{ e with view := e.view ++ m.drop s.length, source := d }]
      else []
    kept ++ moved

/-- Moves the value at `p`, if it owns heap memory, to `dest` if known. Moved anywhere else, it may
be written there: views of it are outdated. -/
meta def movePath (fl : Flow) (p : MPath) (ref : Syntax) (dest : Option MPath := none) :
    MoveM Flow := do
  usePath fl.moved p ref
  unless ← ownsPath p do return fl
  if ← isViewPath p then
    throwErrorAt ref "`{p.show}` is a `const` view: it can be read or copied into another view, \
      but not kept"
  if let some x := p.head? then
    if let some k := (← get).vars[x]?.bind (·.param?) then
      modify fun s => { s with consumed := if s.consumed.contains k then s.consumed else s.consumed.push k }
  let fl := match dest with
    | some d => { fl with views := moveViews fl.views p d }
    | none => outdate fl p [] ref (deep := true)
  return { fl with moved := fl.moved ++ [(p, ref)] }

/-- Assigns the path `p`: it and its members hold new values. Assigning into a value that was
moved fails. -/
meta def assignPath (fl : Flow) (p : MPath) (ref : Syntax) : MoveM Flow := do
  if p.length > 1 then
    usePath fl.moved p.dropLast ref (whole := false)
    if ← isViewPath p then
      throwErrorAt ref "`{p.head!}` points to `const` data: it cannot be written through"
  return { fl with
    moved := fl.moved.filter fun (q, _) => !(p.length ≤ q.length && q.take p.length == p) }

/-- Where the view `v` points when taken from `e`. -/
meta partial def viewsFrom (fl : Flow) (v : Name) (e : Syntax) : MoveM (List ViewOf) := do
  let e := unparen e
  if e.isOfKind ``eCond then return (← viewsFrom fl v e[2]) ++ (← viewsFrom fl v e[4])
  if e.isOfKind ``ePtrCast then return ← viewsFrom fl v e[5]
  let some r := pathOf? e | return []
  unless ← isViewPath r do return [{ view := [v], source := r }]
  -- Taken from another view: where that points. A view stepping through itself, `v = v->next`,
  -- may point anywhere below where it started.
  let step := r.head? == some v && r.length > 1
  return fl.views.filterMap fun w =>
    if w.view.isPrefixOf r then
      let below := w.below || step
      let source := if below then w.source else w.source ++ r.drop w.view.length
      some { view := [v], source, below }
    else if r.isPrefixOf w.view then some { w with view := v :: w.view.drop r.length }
    else none

/-- The parameters `f` keeps, as it recorded them. -/
meta def consumesOf (f : Syntax) : MoveM (Array Nat) := do
  if f.getId == (← get).self then return (← get).selfConsumes
  let some n ← (try some <$> realizeGlobalConstNoOverloadWithInfo f catch _ => pure none)
    | return #[]
  let some (.defnInfo d) := (← getEnv).find? (n ++ `cConsumes) | return #[]
  let .lit (.strVal s) := d.value.consumeMData | return #[]
  return ((s.splitOn ",").filterMap String.toNat?).toArray

mutual

/-- The value of `e` moved into something that keeps it, `dest` if known, if it is a path;
otherwise used. -/
meta partial def moveExpr (fl : Flow) (e : Syntax) (dest : Option MPath := none) : MoveM Flow := do
  if let some p := pathOf? e then movePath fl p e dest else useExpr fl e

/-- Checks the uses in an expression, which moves nothing but what calls keep. -/
meta partial def useExpr (fl : Flow) (e : Syntax) : MoveM Flow := do
  if e.isOfKind choiceKind then
    return ← e.getArgs.foldlM (init := fl) fun acc a => do
      try useExpr acc a catch _ => pure acc
  match e.getKind with
  | ``eVar =>
    if let some p := pathOf? e then usePath fl.moved p e
    return fl
  | ``eArrow | ``eMember | ``eDeref =>
    match pathOf? e with
    | some p =>
      usePath fl.moved p e (whole := false)
      return fl
    | none => e.getArgs.foldlM (fun acc a => if a.isAtom || a.isIdent then pure acc else useExpr acc a) fl
  | ``eIndex =>
    let fl ← match pathOf? e[0] with
      | some p => do usePath fl.moved p e[0] (whole := false); pure fl
      | none => useExpr fl e[0]
    useExpr fl e[2]
  | ``eCall =>
    let keeps ← consumesOf e[0]
    let refs ← (refsOf e[0] : TermElabM _)
    let args := e[2].getSepArgs
    -- What the callee may write is outdated first: a view passed beside it is read during the call.
    let mut fl := fl
    for (a, k) in args.zipIdx do
      if refs.contains k || keeps.contains k then
        if let some t := pathOf? (if a.isOfKind ``eAddr then a[1] else a) then
          fl := outdate fl t [] e (deep := true)
    for (a, k) in args.zipIdx do
      if a.isOfKind ``eAddr then
        -- A reference: the callee may write it, but keeps nothing.
        fl ← match pathOf? a[1] with
          | some p => do usePath fl.moved p a (whole := false); pure fl
          | none => useExpr fl a[1]
      else if keeps.contains k then fl ← moveExpr fl a
      else fl ← useExpr fl a
    return fl
  | ``eBraceInit => e[1].getSepArgs.foldlM (fun acc i => moveExpr acc i[3]) fl
  | ``eCompound => e[4].getSepArgs.foldlM (fun acc i => moveExpr acc i[3]) fl
  | _ =>
    -- `p == NULL` reads only the pointer.
    if let some op := binaryOp? ⟨e⟩ then
      if (op == "==" || op == "!=") && (isNull e[0] || isNull e[2]) then
        let other := if isNull e[0] then e[2] else e[0]
        if let some p := pathOf? other then
          usePath fl.moved p other (whole := false)
          return fl
    e.getArgs.foldlM (fun acc a => if a.isAtom || a.isIdent then pure acc else useExpr acc a) fl

end

/-- Takes the view `v` from `e`: it points where `e` does, and nothing of it is outdated. -/
meta def takeView (fl : Flow) (v : Name) (e : Syntax) : MoveM Flow := do
  let new ← viewsFrom fl v e
  return { fl with views := fl.views.filter (·.view.head? != some v) ++ new }

/-- An assignment `lhs = rhs`: the right side moves into the left unless that is a view. -/
meta def assignTo (fl : Flow) (lhs rhs ref : Syntax) : MoveM Flow := do
  match pathOf? lhs with
  | none => do
    let fl ← useExpr fl rhs
    useExpr fl lhs
  | some p => do
    let fl ← if ← isViewPath p then
        if p.length == 1 then takeView (← useExpr fl rhs) p.head! rhs else useExpr fl rhs
      -- `*p = s` writes the object `p` points to, which views of `p` still point to.
      else if (unparen lhs).isOfKind ``eDeref then moveExpr fl rhs
      else if (pathOf? rhs).isSome then moveExpr fl rhs p
      else
        -- A new value: views of the old one see what nothing else reaches.
        let fl ← useExpr fl rhs
        pure { fl with views := fl.views.filter fun e => !p.isPrefixOf e.source }
    let fl ← assignPath fl p lhs
    return match written? lhs with
      | some (o, rel) => outdate fl o rel ref
      | none => fl

/-- Declares the variables of a `cvardecl`. -/
meta def declare (fl : Flow) (d : Syntax) : MoveM Flow := do
  let isConst := (optional? d[0]).isSome
  let elemTy ← (quietType d[1] : TermElabM Expr)
  let mut fl := fl
  for decl in d[2].getSepArgs do
    let x := decl[1].getId
    let isPtr := (optional? decl[0]).isSome
    let init := (if decl[3].getNumArgs == 2 then some decl[3][1] else none).map (·[0])
    let isArray := decl[2].getNumArgs > 0
    let ptrTy ← if isPtr then (ptrTypeOf elemTy : TermElabM Expr) else pure elemTy
    let varTy := if isArray then mkApp (mkConst ``Array [0]) ptrTy else ptrTy
    let view := isPtr && isConst
    let mut new := []
    if let some i := init then
      let brace := i.getNumArgs == 3 && i[0].isToken "{"
      fl ← if brace then i[1].getSepArgs.foldlM (fun acc a =>
          if a.isOfKind ``cfieldInit then moveExpr acc a[3] [x, a[1].getId] else moveExpr acc a) fl
        else if view then useExpr fl i
        else moveExpr fl i [x]
      if view then new ← viewsFrom fl x i
    modify fun s => { s with vars := s.vars.insert x { type := varTy, isView := view } }
    -- A new variable: nothing of it is moved or outdated, whatever was of one it shadows.
    fl := { moved := fl.moved.filter fun (q, _) => q.head? != some x
            views := fl.views.filter (·.view.head? != some x) ++ new }
  return fl

meta def checkSimple (fl : Flow) (s : Syntax) : MoveM Flow := do
  match s.getKind with
  | ``assign => assignTo fl s[0] s[2] s
  | ``compoundAssign =>
    let fl ← s.getArgs.foldlM (fun acc a => if a.isAtom then pure acc else useExpr acc a) fl
    if let some p := pathOf? s[0] then
      if p.length > 1 && (← isViewPath p) then
        throwErrorAt s[0] "`{p.head!}` points to `const` data: it cannot be written through"
    return match written? s[0] with
      | some (o, rel) => outdate fl o rel s
      | none => fl
  | _ => return fl

/-- Checks that the function can hand back its out-parameters where it returns: none was moved. -/
meta def handBack (moved : Moved) : MoveM Unit := do
  for x in (← get).handedBack do
    if let some (q, at_) := moved.find? (·.1.head? == some x) then
      let what := if q.length == 1 then s!"`*{x}`" else s!"Part of `*{x}`"
      throwErrorAt at_ "{what} is moved here, but `*{x}` is the caller's pointer, handed \
        back when the function returns. Assign it a new value first, or copy from it into a \
        `const` view instead of moving it"

mutual

/-- What the check knows after the statements, `none` if control does not reach their end. -/
meta partial def checkStmts (fl : Flow) (ss : Array Syntax) : MoveM (Option Flow) :=
  ss.foldlM (init := some fl) fun acc s => do
    match acc with
    | some m => checkStmt m s
    | none => pure none

meta partial def checkBody (fl : Flow) (s : Syntax) : MoveM (Option Flow) :=
  if s.isOfKind ``sBlock then checkStmts fl s[0][1].getArgs else checkStmt fl s

/-- A loop's body, iterated until what the check knows at its head settles: the state after the
loop (`exit` adds the head state when the condition can end it). -/
meta partial def checkLoop (fl : Flow) (cond : Option Syntax) (body : Syntax)
    (steps : Array Syntax) (exitAtHead : Bool) : MoveM (Option Flow) := do
  let mut head := fl
  let mut exits : Flow := {}
  let mut reachesExit := false
  for _ in [0:8] do
    let atHead ← match cond with
      | some c => useExpr head c
      | none => pure head
    let saved := ((← get).breaks, (← get).continues)
    modify fun s => { s with breaks := [], continues := [] }
    let after ← checkBody atHead body
    let (brks, conts) := ((← get).breaks, (← get).continues)
    modify fun s => { s with breaks := saved.1, continues := saved.2 }
    let mut back := conts.foldl Flow.union (after.getD {})
    if after.isNone && conts.isEmpty then back := head
    else
      for st in steps do back ← checkSimple back st
    exits := brks.foldl Flow.union (if exitAtHead then atHead else {})
    reachesExit := exitAtHead || !brks.isEmpty
    let next := head.union back
    if next.size == head.size then break
    head := next
  return if reachesExit then some (exits.union (if exitAtHead then head else {})) else none

meta partial def checkStmt (fl : Flow) (s : Syntax) : MoveM (Option Flow) := do
  let s := if s.isOfKind choiceKind then (s.getArgs.find? (·.isOfKind ``sDecl)).getD s[0] else s
  match s.getKind with
  | ``sBlock =>
    -- Variables a block declares are its own.
    let vars := (← get).vars
    let r ← checkStmts fl s[0][1].getArgs
    modify fun st => { st with vars }
    return r
  | ``sDecl => some <$> declare fl s[0]
  | ``sSimple => some <$> checkSimple fl s[0]
  | ``sExpr => some <$> useExpr fl s[0]
  | ``sReturn =>
    let fl ← match optional? s[1] with
      | some e => moveExpr fl e
      | none => pure fl
    handBack fl.moved
    return none
  | ``sBreak =>
    modify fun st => { st with breaks := fl :: st.breaks }
    return none
  | ``sContinue =>
    modify fun st => { st with continues := fl :: st.continues }
    return none
  | ``sIf =>
    let fl ← useExpr fl s[2]
    let t ← checkBody fl s[4]
    let e ← match optional? s[5] with
      | some _ => checkBody fl s[5][1]
      | none => pure (some fl)
    return match t, e with
      | some a, some b => some (a.union b)
      | some a, none | none, some a => some a
      | none, none => none
  | ``sWhile => checkLoop fl (some s[2]) s[4] #[] true
  | ``sDoWhile =>
    -- Checked as `while`: the condition reads in the states the body leaves, as it does here.
    checkLoop fl (some s[4]) s[1] #[] true
  | ``sFor =>
    let vars := (← get).vars
    let mut m := fl
    if let some i := optional? s[2] then
      let i := i[0]
      m ← if i.isOfKind ``cvardecl then declare m i
        else i.getSepArgs.foldlM checkSimple m
    let r ← checkLoop m (optional? s[4]) s[8] s[6].getSepArgs (optional? s[4]).isSome
    modify fun st => { st with vars }
    return r
  | ``sSwitch =>
    let fl ← useExpr fl s[2]
    let saved := (← get).breaks
    modify fun st => { st with breaks := [] }
    let mut out : Option Flow := none
    let mut hasDefault := false
    for c in s[5].getArgs do
      let label := if c[0].getNumArgs == 1 then c[0][0] else c[0]
      if label.getNumArgs != 2 then hasDefault := true
      let r ← checkStmts fl (c[2].getArgs.map (·[0]))
      out := match out, r with
        | some a, some b => some (a.union b)
        | some a, none | none, some a => some a
        | none, none => none
    let brks := (← get).breaks
    modify fun st => { st with breaks := saved }
    let all := brks.foldl (fun acc b => some (Flow.union (acc.getD {}) b)) out
    return if hasDefault then all else some (Flow.union (all.getD {}) fl)
  | _ => return some fl

end

/-- Checks the function `d` and records the parameters it keeps (`f.cConsumes`). -/
meta def checkMoves (d : Syntax) : CommandElabM Unit := do
  let name : Ident := ⟨d[4]⟩
  let isStatic := (optional? d[0]).isSome
  let outs := outParams d[6].getSepArgs
  let consumed ← liftTermElabM do
    let mut vars : Std.HashMap Name MVar := {}
    let mut handles : Array Nat := #[]
    for (p, k) in d[6].getSepArgs.zipIdx do
      let some _ := optional? p[3] | continue
      let x := p[3][0].getId
      let isPtr := (optional? p[2]).isSome
      let isArray := !outs.contains x && (p[3][1].getNumArgs > 0 || (isPtr && subscripts x d[8]))
      let elemTy ← quietType p[1]
      if isPtr && !outs.contains x && (← isHandle (← ptrTypeOf elemTy)) then handles := handles.push k
      -- A parameter used only through `->` takes the value, which owns what it holds.
      let ty := if isArray then mkApp (mkConst ``Array [0]) elemTy
        else elemTy
      let ty ← if !isArray && isPtr && usesPointerValue x d[8] then ptrTypeOf elemTy else pure ty
      -- An out-parameter is the caller's pointer (`outParamBody`).
      let ty ← if outs.contains x then ptrTypeOf elemTy else pure ty
      vars := vars.insert x { type := ty, isView := isPtr && (optional? p[0]).isSome, param? := some k }
    -- A pointer parameter written through but not handed back (`cRefs`, as `transFun` decided)
    -- is the function's own; a handle, which nothing is written through, is only passed on.
    let refs ← refsOf name
    let through := writtenThrough d[8]
    let owned := (d[6].getSepArgs.zipIdx.filterMap fun (p, k) =>
      if (optional? p[2]).isSome && (optional? p[3]).any (through.contains ·.getId) &&
          !refs.contains k && !handles.contains k then some k else none)
    -- Recursive calls keep what the function keeps: iterated until that settles.
    let mut consumed := owned
    for _ in [0:4] do
      let check := do
        if let some fl ← checkStmts {} d[8][1].getArgs then handBack fl.moved
      let (_, st) ← check.run
        { vars, self := name.getId, selfConsumes := consumed, handedBack := outs }
      let next := owned ++ st.consumed.filter (!owned.contains ·)
      if next.size == consumed.size then break
      consumed := next
    return consumed
  if consumed.isEmpty then return
  let n := mkIdentFrom name (name.getId ++ `cConsumes)
  let lit := Syntax.mkStrLit (",".intercalate (consumed.toList.map toString))
  elabCommand <| ← if isStatic then `(private def $n : String := $lit)
    else `(@[expose] public def $n : String := $lit)

@[command_elab cMoves] meta def elabCMoves : CommandElab := fun stx => checkMoves stx[1]

end CStyle

end
