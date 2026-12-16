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

/-- The paths that may have been moved, and where. -/
abbrev Moved := List (MPath × Syntax)

meta def Moved.union (a b : Moved) : Moved :=
  b.foldl (fun acc (p, s) => if acc.any (·.1 == p) then acc else acc ++ [(p, s)]) a

structure MState where
  vars : Std.HashMap Name MVar := {}
  /-- Parameters moved somewhere, as a whole or in part. -/
  consumed : Array Nat := #[]
  /-- At each enclosing loop or `switch`: the states at its `break`s and `continue`s. -/
  breaks : List Moved := []
  continues : List Moved := []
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
      throwErrorAt ref "`{src ref p}` cannot be used here: {what}{pos}. Assign it a new value \
        first, or copy from it into a `const` view instead of moving it"

/-- Moves the value at `p`, if it owns heap memory. -/
meta def movePath (moved : Moved) (p : MPath) (ref : Syntax) : MoveM Moved := do
  usePath moved p ref
  unless ← ownsPath p do return moved
  if ← isViewPath p then
    throwErrorAt ref "`{p.show}` is a `const` view: it can be read or copied into another view, \
      but not kept"
  if let some x := p.head? then
    if let some k := (← get).vars[x]?.bind (·.param?) then
      modify fun s => { s with consumed := if s.consumed.contains k then s.consumed else s.consumed.push k }
  return moved ++ [(p, ref)]

/-- Assigns the path `p`: it and its members hold new values. Assigning into a value that was
moved fails. -/
meta def assignPath (moved : Moved) (p : MPath) (ref : Syntax) : MoveM Moved := do
  if p.length > 1 then
    usePath moved p.dropLast ref (whole := false)
    if ← isViewPath p then
      throwErrorAt ref "`{p.head!}` points to `const` data: it cannot be written through"
  return moved.filter fun (q, _) => !(p.length ≤ q.length && q.take p.length == p)

/-- The parameters `f` keeps, as it recorded them. -/
meta def consumesOf (f : Syntax) : MoveM (Array Nat) := do
  if f.getId == (← get).self then return (← get).selfConsumes
  let some n ← (try some <$> realizeGlobalConstNoOverloadWithInfo f catch _ => pure none)
    | return #[]
  let some (.defnInfo d) := (← getEnv).find? (n ++ `cConsumes) | return #[]
  let .lit (.strVal s) := d.value.consumeMData | return #[]
  return ((s.splitOn ",").filterMap String.toNat?).toArray

mutual

/-- The value of `e` moved into something that keeps it, if it is a path; otherwise used. -/
meta partial def moveExpr (moved : Moved) (e : Syntax) : MoveM Moved := do
  if let some p := pathOf? e then movePath moved p e else useExpr moved e

/-- Checks the uses in an expression, which moves nothing but what calls keep. -/
meta partial def useExpr (moved : Moved) (e : Syntax) : MoveM Moved := do
  if e.isOfKind choiceKind then
    return ← e.getArgs.foldlM (init := moved) fun acc a => do
      try useExpr acc a catch _ => pure acc
  match e.getKind with
  | ``eVar =>
    if let some p := pathOf? e then usePath moved p e
    return moved
  | ``eArrow | ``eMember | ``eDeref =>
    match pathOf? e with
    | some p =>
      usePath moved p e (whole := false)
      return moved
    | none => e.getArgs.foldlM (fun acc a => if a.isAtom || a.isIdent then pure acc else useExpr acc a) moved
  | ``eIndex =>
    let moved ← match pathOf? e[0] with
      | some p => do usePath moved p e[0] (whole := false); pure moved
      | none => useExpr moved e[0]
    useExpr moved e[2]
  | ``eCall =>
    let keeps ← consumesOf e[0]
    let mut moved := moved
    for (a, k) in e[2].getSepArgs.zipIdx do
      if a.isOfKind ``eAddr then
        -- A reference: the callee may write it, but keeps nothing.
        moved ← match pathOf? a[1] with
          | some p => do usePath moved p a (whole := false); pure moved
          | none => useExpr moved a[1]
      else if keeps.contains k then moved ← moveExpr moved a
      else moved ← useExpr moved a
    return moved
  | ``eBraceInit => e[1].getSepArgs.foldlM (fun acc i => moveExpr acc i[3]) moved
  | ``eCompound => e[4].getSepArgs.foldlM (fun acc i => moveExpr acc i[3]) moved
  | _ =>
    -- `p == NULL` reads only the pointer.
    if let some op := binaryOp? ⟨e⟩ then
      if (op == "==" || op == "!=") && (isNull e[0] || isNull e[2]) then
        let other := if isNull e[0] then e[2] else e[0]
        if let some p := pathOf? other then
          usePath moved p other (whole := false)
          return moved
    e.getArgs.foldlM (fun acc a => if a.isAtom || a.isIdent then pure acc else useExpr acc a) moved

end

/-- An assignment `lhs = rhs`: the right side moves into the left unless that is a view. -/
meta def assignTo (moved : Moved) (lhs rhs : Syntax) : MoveM Moved := do
  match pathOf? lhs with
  | none => do
    let moved ← useExpr moved rhs
    useExpr moved lhs
  | some p => do
    let moved ← if ← isViewPath p then useExpr moved rhs else moveExpr moved rhs
    assignPath moved p lhs

/-- Declares the variables of a `cvardecl`. -/
meta def declare (moved : Moved) (d : Syntax) : MoveM Moved := do
  let isConst := (optional? d[0]).isSome
  let elemTy ← (quietType d[1] : TermElabM Expr)
  let mut moved := moved
  for decl in d[2].getSepArgs do
    let x := decl[1].getId
    let isPtr := (optional? decl[0]).isSome
    let init := (if decl[3].getNumArgs == 2 then some decl[3][1] else none).map (·[0])
    let isArray := decl[2].getNumArgs > 0
    let ptrTy ← if isPtr then (ptrTypeOf elemTy : TermElabM Expr) else pure elemTy
    let varTy := if isArray then mkApp (mkConst ``Array [0]) ptrTy else ptrTy
    let view := isPtr && isConst
    if let some i := init then
      let brace := i.getNumArgs == 3 && i[0].isToken "{"
      moved ← if brace then i[1].getSepArgs.foldlM (fun acc a =>
          if a.isOfKind ``cfieldInit then moveExpr acc a[3] else moveExpr acc a) moved
        else if view then useExpr moved i
        else moveExpr moved i
    modify fun s => { s with vars := s.vars.insert x { type := varTy, isView := view } }
    -- A new variable: nothing of it is moved, whatever was moved of one it shadows.
    moved := moved.filter fun (q, _) => q.head? != some x
  return moved

meta def checkSimple (moved : Moved) (s : Syntax) : MoveM Moved := do
  match s.getKind with
  | ``assign => assignTo moved s[0] s[2]
  | ``compoundAssign | ``postIncr =>
    let moved ← s.getArgs.foldlM (fun acc a => if a.isAtom then pure acc else useExpr acc a) moved
    if let some p := pathOf? s[0] then
      if p.length > 1 && (← isViewPath p) then
        throwErrorAt s[0] "`{p.head!}` points to `const` data: it cannot be written through"
    return moved
  | ``preIncr => useExpr moved s[1]
  | _ => return moved

/-- Checks that the function can hand back its out-parameters where it returns: none was moved. -/
meta def handBack (moved : Moved) : MoveM Unit := do
  for x in (← get).handedBack do
    if let some (q, at_) := moved.find? (·.1.head? == some x) then
      let what := if q.length == 1 then s!"`*{x}`" else s!"Part of `*{x}`"
      throwErrorAt at_ "{what} is moved here, but `*{x}` is the caller's pointer, handed \
        back when the function returns. Assign it a new value first, or copy from it into a \
        `const` view instead of moving it"

mutual

/-- The paths moved after the statements, `none` if control does not reach their end. -/
meta partial def checkStmts (moved : Moved) (ss : Array Syntax) : MoveM (Option Moved) :=
  ss.foldlM (init := some moved) fun acc s => do
    match acc with
    | some m => checkStmt m s
    | none => pure none

meta partial def checkBody (moved : Moved) (s : Syntax) : MoveM (Option Moved) :=
  if s.isOfKind ``sBlock then checkStmts moved s[0][1].getArgs else checkStmt moved s

/-- A loop's body, iterated until the moved paths at its head settle: the state after the loop
(`exit` adds the head state when the condition can end it). -/
meta partial def checkLoop (moved : Moved) (cond : Option Syntax) (body : Syntax)
    (steps : Array Syntax) (exitAtHead : Bool) : MoveM (Option Moved) := do
  let mut head := moved
  let mut exits : Moved := []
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
    let mut back := conts.foldl Moved.union (after.getD [])
    if after.isNone && conts.isEmpty then back := head
    else
      for st in steps do back ← checkSimple back st
    exits := brks.foldl Moved.union (if exitAtHead then atHead else [])
    reachesExit := exitAtHead || !brks.isEmpty
    let next := head.union back
    if next.length == head.length then break
    head := next
  return if reachesExit then some (exits.union (if exitAtHead then head else [])) else none

meta partial def checkStmt (moved : Moved) (s : Syntax) : MoveM (Option Moved) := do
  let s := if s.isOfKind choiceKind then (s.getArgs.find? (·.isOfKind ``sDecl)).getD s[0] else s
  match s.getKind with
  | ``sBlock =>
    -- Variables a block declares are its own.
    let vars := (← get).vars
    let r ← checkStmts moved s[0][1].getArgs
    modify fun st => { st with vars }
    return r
  | ``sDecl => some <$> declare moved s[0]
  | ``sSimple => some <$> checkSimple moved s[0]
  | ``sExpr => some <$> useExpr moved s[0]
  | ``sReturn =>
    let moved ← match optional? s[1] with
      | some e => moveExpr moved e
      | none => pure moved
    handBack moved
    return none
  | ``sBreak =>
    modify fun st => { st with breaks := moved :: st.breaks }
    return none
  | ``sContinue =>
    modify fun st => { st with continues := moved :: st.continues }
    return none
  | ``sIf =>
    let moved ← useExpr moved s[2]
    let t ← checkBody moved s[4]
    let e ← match optional? s[5] with
      | some _ => checkBody moved s[5][1]
      | none => pure (some moved)
    return match t, e with
      | some a, some b => some (a.union b)
      | some a, none | none, some a => some a
      | none, none => none
  | ``sWhile => checkLoop moved (some s[2]) s[4] #[] true
  | ``sDoWhile =>
    -- Checked as `while`: the condition reads in the states the body leaves, as it does here.
    checkLoop moved (some s[4]) s[1] #[] true
  | ``sFor =>
    let vars := (← get).vars
    let mut m := moved
    if let some i := optional? s[2] then
      let i := i[0]
      m ← if i.isOfKind ``cvardecl then declare m i
        else i.getSepArgs.foldlM checkSimple m
    let r ← checkLoop m (optional? s[4]) s[8] s[6].getSepArgs (optional? s[4]).isSome
    modify fun st => { st with vars }
    return r
  | ``sSwitch =>
    let moved ← useExpr moved s[2]
    let saved := (← get).breaks
    modify fun st => { st with breaks := [] }
    let mut out : Option Moved := none
    let mut hasDefault := false
    for c in s[5].getArgs do
      let label := if c[0].getNumArgs == 1 then c[0][0] else c[0]
      if label.getNumArgs != 2 then hasDefault := true
      let r ← checkStmts moved (c[2].getArgs.map (·[0]))
      out := match out, r with
        | some a, some b => some (a.union b)
        | some a, none | none, some a => some a
        | none, none => none
    let brks := (← get).breaks
    modify fun st => { st with breaks := saved }
    let all := brks.foldl (fun acc b => some (Moved.union (acc.getD []) b)) out
    return if hasDefault then all else some (Moved.union (all.getD []) moved)
  | _ => return some moved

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
        if let some moved ← checkStmts [] d[8][1].getArgs then handBack moved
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
