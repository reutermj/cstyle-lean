module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public import CStyle.Property
public meta import CStyle.Property
public meta import CStyle.Check

/-!
Whether properties say enough. `#property` proves that a function does what its properties say;
nothing there says that the properties rule out a wrong function, and a property that says too
little is proved as easily as a good one.

`#pins f from p, q by tac` states that they do: that every function `g` satisfying `p` and `q` in
`f`'s place is `f`,

  `f.pinned : ∀ g, (∀ x, p[g] x = true) → (∀ x, q[g] x = true) → ∀ x, g x = f x`

and proves it with `tac`. `p[g]` is `p` with every call of `f` a call of `g`, those that `p` makes
through other functions included: they are unfolded as far as it takes. Each of `p` and `q` has to
be proved of `f` by `#property` or `#witness`, as assumptions `f` does not meet would prove
anything.

`#pins f when c` states it only for the arguments the C function `c` accepts, and `#pins f upto s`
that `g`'s and `f`'s results are the same by the C function `s`, where a spec leaves a choice. Both
are part of the statement: a reviewer reads them.

An array parameter `T x[]` takes any storage; the statement is about the one `malloc` gives, an
`Array` or, for bytes, a `ByteArray`.

A pin takes the other functions its properties call as they are. `#check_pins M₁, M₂ except f, g`
fails unless every function and constant a property of the modules calls is pinned too, or is one of
the exceptions, which a reviewer reads, and unless no pins rely on each other in a circle.
-/

public section

namespace CStyle

open Lean Elab Command Meta

-- `s[i]` on `Syntax` leaves the goal `True`; close it before `get_elem_tactic`'s slower rules
-- (see `CStyle/Syntax.lean`).
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| exact True.intro)

namespace ApiRule
/-- `#pins f from p, q by tac`: the theorem `f.pinned`, that every function satisfying the
properties `p` and `q` in `f`'s place is `f`, proved by `tac`. With `when c`, for the arguments the
C function `c` accepts; with `upto s`, that the results are the same by the C function `s`, which
takes `g`'s result and what it writes through its pointers, then `f`'s. -/
scoped syntax (name := pins) (priority := high)
  "#pins " ident (&" when " ident)? (&" upto " ident)? " from " ident,+ " by " tacticSeq : command

/-- `#check_pins M₁, M₂ except f, g`: fails unless every function and constant that a `prop_…`
function of the modules calls is pinned by `#pins`, but for `f` and `g`. -/
scoped syntax (name := checkPins) (priority := high)
  "#check_pins " ident,+ (&" except " ident,+)? : command
end ApiRule
namespace Ext.Api
attribute [scoped command_parser high] ApiRule.pins
attribute [scoped command_parser high] ApiRule.checkPins
end Ext.Api

/-- `#pins` where `CStyle.Ext.Api` is not open. -/
syntax (name := pinsClosed)
  "#pins " ident (&" when " ident)? (&" upto " ident)? " from " ident,+ " by " tacticSeq : command
/-- `#check_pins` where `CStyle.Ext.Api` is not open. -/
syntax (name := checkPinsClosed) "#check_pins " ident,+ (&" except " ident,+)? : command

@[command_elab pinsClosed, command_elab checkPinsClosed]
meta def elabPinsClosed : CommandElab := fun stx =>
  throwErrorAt stx[0] s!"`{stx[0].getAtomVal.trimAsciiEnd}` is the API pattern's, which needs \
    `open CStyle.Ext.Api`"

/-- Whether `n` is a declaration of Lean's library or of CStyle. -/
meta def isLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => [`Init, `Std, `Lean, `CStyle].contains env.header.moduleNames[i.toNat]!.getRoot
  | none => false

/-- Whether `n` was made along with the type `p` that it is named after: a member of a struct, or what
Lean and CStyle generate for it. A function that user code puts into a namespace with the name of a
type is not: it is written somewhere else than the type. What has no place in the source was not
written by anybody. -/
meta def isMadeWithType (p n : Name) : MetaM Bool := do
  let env ← getEnv
  let some (.inductInfo _) := env.find? p | return false
  let some r ← findDeclarationRanges? n | return true
  let some t ← findDeclarationRanges? p | return false
  return env.getModuleIdxFor? n == env.getModuleIdxFor? p &&
    !r.range.pos.lt t.range.pos && !t.range.endPos.lt r.range.endPos

/-- Whether `n` is a function or a constant that user code defines: something a property can be wrong
with. Types, instances, a struct's members and what Lean generates are not. -/
meta def isPinnable (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? n | return false
  let u := privateToUserName n
  -- A header's call has no definition that could be wrong: each provider has its own.
  if isLibrary env n || u.isInternalDetail || isHeaderCall env n then return false
  if (← isInstance n) || isMatcherCore env n then return false
  if let .str p _ := n then if ← isMadeWithType p n then return false
  forallTelescope d.type fun _ t => return !t.isSort

/-- The functions pinned by `#pins`, each with those that its pin takes as they are, for `#check_pins`. -/
meta initialize pinsExt :
    SimplePersistentEnvExtension (Name × List Name) (NameMap (List Name)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun es => es.foldl (fun m e => e.foldl (fun m (n, us) => m.insert n us) m) {}
    addEntryFn := fun m (n, us) => m.insert n us }

/-- The functions and constants of user code that `e` names. A function about any provider of a header
cannot be pinned, as it is a different one for each: those it names are in its place. -/
meta partial def pinnablesOf (e : Expr) : MetaM (Array Name) := do
  let (_, _, out) ← (go e).run ({}, #[])
  return out
where
  go (e : Expr) : StateT (NameSet × Array Name) MetaM Unit := do
    for n in e.getUsedConstants do
      if (← get).1.contains n then continue
      modify fun (seen, out) => (seen.insert n, out)
      unless ← isPinnable n do continue
      if (← headersOfName n).isEmpty then modify fun (seen, out) => (seen, out.push n)
      else if let some (.defnInfo d) := (← getEnv).find? n then go d.value

/-- What `substCalls` knows: the functions that reach `f` with it replaced, and `none` for the
others. -/
abbrev Substituted := NameMap (Option Expr)

/-- `e` with every call of `f` one of `g`, those through functions `e` calls included, which are
unfolded for it. -/
meta partial def substCalls (f : Name) (g : Expr) (e : Expr) (inside : List Name := []) :
    StateT Substituted MetaM Expr := do
  let env ← getEnv
  for c in e.getUsedConstants do
    if c == f || isLibrary env c || (← get).contains c then continue
    let some (.defnInfo d) := env.find? c | continue
    if inside.contains c then
      throwError "`{privateToUserName c}` is recursive: `#pins` cannot replace the calls of \
        `{privateToUserName f}` in it"
    let v ← substCalls f g d.value (c :: inside)
    modify (·.insert c (if v == d.value then none else some v))
  let done ← get
  let e' := e.replace fun
    | .const c us =>
      if c == f then some g else
        match done.find? c, env.find? c with
        | some (some v), some i => some (v.instantiateLevelParams i.levelParams us)
        | _, _ => none
    | _ => none
  if e' == e then return e else Core.betaReduce e'

/-- The parts of a call's result: what the function returns, unless it is `void`, and what it wrote
through its `refs` pointers. -/
meta def resultParts (e : Expr) (refs : Nat) : MetaM (Array Expr) := do
  let mut (parts, rest) := (#[], e)
  for _ in [0:refs] do
    parts := parts.push (← mkAppM ``Prod.fst #[rest])
    rest ← mkAppM ``Prod.snd #[rest]
  parts := parts.push rest
  parts.filterM fun p => return !(← whnfR (← inferType p)).isAppOf ``PUnit &&
    !(← whnfR (← inferType p)).isConstOf ``Unit

/-- `c args = true`, for the C function `c` that `ref` names, which returns `bool`. -/
meta def acceptsProp (ref : Syntax) (c : Name) (args : Array Expr) (takes : String) :
    MetaM Expr := do
  let fail {α} : MetaM α :=
    throwErrorAt ref "`{privateToUserName c}` has to take {takes}, and return `bool`"
  let e ← try mkAppM c args catch _ => fail
  unless ← isDefEq (← inferType e) (mkConst ``Bool) do fail
  mkEq e (mkConst ``Bool.true)

/-- The storage `malloc` gives an array of `t`: see `CHeapArray`. -/
meta def heapStorage (t : Expr) : MetaM Expr := do
  return match (← whnfR t).constName? with
  | some ``UInt8 => mkConst ``ByteArray
  | some ``Int8 => mkConst ``Int8Array
  | some ``Float => mkConst ``FloatArray
  | _ => mkApp (mkConst ``Array [.zero]) t

/-- The storage of `T`'s arrays, `{S : Type} [CArray S T]`, as the one `malloc` gives, in `g` and
`f`, whose type is `t`. -/
meta def atArrays (g f t : Expr) : MetaM (Expr × Expr × Expr) := do
  let .forallE _ s b .implicit := t | return (g, f, t)
  let .forallE _ c _ .instImplicit := b | return (g, f, t)
  unless s.isSort && c.isAppOfArity ``CArray 2 do return (g, f, t)
  let a ← heapStorage c.appArg!
  let inst ← synthInstance (mkApp2 (mkConst ``CArray) a c.appArg!)
  return (mkApp2 g a inst, mkApp2 f a inst, ← instantiateForall t #[a, inst])

/-- `atArrays` for each array parameter, wherever it stands: `k` gets the parameters, and `g` and
`f` called with them. -/
meta partial def withArrayParams (g f t : Expr) (xs : Array Expr)
    (k : Array Expr → Expr → Expr → MetaM α) : MetaM α := do
  let (g, f, t) ← atArrays g f t
  if let .forallE n d b bi := t then
    if b.isForall || !d.isSort then
      return ← withLocalDecl n bi d fun x =>
        withArrayParams (mkApp g x) (mkApp f x) (b.instantiate1 x) (xs.push x) k
  k xs g f

/-- The value of the C function `n`. -/
meta def valueOf (ref : Syntax) (n : Name) : MetaM Expr := do
  let some (.defnInfo d) := (← getEnv).find? n
    | throwErrorAt ref "the definition of `{privateToUserName n}` is not visible here: import its \
        module with `import all`"
  return d.value

@[command_elab CStyle.ApiRule.pins] meta def elabPins : CommandElab := fun stx => do
  let fStx : Ident := ⟨stx[1]⟩
  let opt (s : Syntax) : TermElabM (Option (Syntax × Name)) := do
    if s.isNone then return none
    return some (s[1], ← realizeGlobalConstNoOverloadWithInfo s[1])
  let (n, uses) ← liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo fStx
    let f ← mkConstWithLevelParams n
    let fType ← inferType f
    discard <| valueOf fStx n
    if let some h := (← headersOfName n)[0]? then
      throwErrorAt fStx "`{privateToUserName n}` is about any `{h.name}`: `#pins` is for a function with \
        one definition"
    let cond ← opt stx[2]
    let same ← opt stx[3]
    let refs := (← refsOf fStx).size
    let (type, uses) ← withLocalDeclD `g fType fun g => do
      let mut hyps := #[]
      let mut uses : Array Name := #[]
      let mut done : Substituted := {}
      for p in stx[5].getSepArgs do
        let pn ← realizeGlobalConstNoOverloadWithInfo p
        let v ← valueOf p pn
        unless (← provedPlain? pn) == some true do
          throwErrorAt p "`{privateToUserName pn}` is not proved: `#pins` assumes it, so it has to \
            hold, by `#property` or `#witness`"
        let (v', d) ← (withRef p <| substCalls n g v).run done
        done := d
        if v' == v then throwErrorAt p "`{privateToUserName pn}` does not call `{privateToUserName n}`"
        uses := uses ++ (← pinnablesOf v)
        hyps := hyps.push (← lambdaTelescope v' fun xs b => do
          mkForallFVars xs (← mkEq b (mkConst ``Bool.true)))
      -- What it unfolded, its properties rely on.
      for (c, v) in done do if v.isSome && (← isPinnable c) then uses := uses.push c
      let concl ← withArrayParams g f fType #[] fun xs gx fx => do
        let mut e ← match same with
          | none => mkEq gx fx
          | some (r, s) =>
          acceptsProp r s ((← resultParts gx refs) ++ (← resultParts fx refs))
            s!"what `{privateToUserName n}` returns and writes, twice"
        if let some (r, c) := cond then
          let args ← xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
          e ← mkArrow (← acceptsProp r c args s!"the parameters of `{privateToUserName n}`") e
        mkForallFVars xs e
      for x in [cond, same] do
        if let some (r, c) := x then uses := uses ++ (← pinnablesOf (← valueOf r c))
      return (← mkForallFVars #[g] (← hyps.foldrM (fun h t => mkArrow h t) concl), uses)
    check type
    let proof ← Term.withoutErrToSorry do
      let p ← Term.elabTermEnsuringType (← `(by $(⟨stx[7]⟩):tacticSeq)) type
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars p
    if proof.hasSorry || proof.hasSyntheticSorry || proof.hasMVar then
      throwErrorAt fStx "the proof that `{privateToUserName n}` is pinned did not finish"
    let name := n ++ `pinned
    addDecl (.thmDecl { name, levelParams := [], type, value := proof })
    addConstInfo (mkIdentFrom fStx name) name
    let uses := uses.foldl (fun (s : NameSet) u => s.insert (privateToUserName u)) {}
    return (privateToUserName n, uses.erase (privateToUserName n))
  modifyEnv (pinsExt.addEntry · (n, uses.toList))

/-- The functions that the pin of `f` takes as they are, if `f` is pinned. -/
meta def pinUses? (env : Environment) (f : Name) : Option (List Name) := (pinsExt.getState env).find? f

/-- A circle of pins from `f` on, if there is one, among functions not in `skip`: `path` leads to
`f`. The state holds the functions known to lead to none. -/
meta partial def pinCircle? (env : Environment) (skip : NameSet) (f : Name) (path : List Name) :
    StateM NameSet (Option (List Name)) := do
  if path.contains f then return some (f :: (path.takeWhile (· != f)) ++ [f]).reverse
  if skip.contains f || (← get).contains f then return none
  for u in (pinUses? env f).getD [] do
    if let some c ← pinCircle? env skip u (f :: path) then return some c
  modify (·.insert f)
  return none

@[command_elab CStyle.ApiRule.checkPins] meta def elabCheckPins : CommandElab := fun stx => do
  let env ← getEnv
  let mut consts : Array Name := #[]
  for m in stx[1].getSepArgs do consts := consts ++ (← checkedConsts m m.getId)
  -- Each function to pin, with the property or the pin that relies on it.
  let mut todo : Array (Name × Name) := #[]
  for n in consts.qsort Name.lt do
    if isCFunction env n "prop_" then
      let some (.defnInfo d) := env.find? n | continue
      for u in ← liftTermElabM (pinnablesOf d.value) do
        todo := todo.push (privateToUserName u, privateToUserName n)
  let mut except : NameSet := {}
  if !stx[2].isNone then
    for e in stx[2][1].getSepArgs do
      let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo e)
      except := except.insert (privateToUserName n)
  let mut problems : Array MessageData := #[]
  let mut seen : NameSet := {}
  let mut pinned : Array Name := #[]
  let mut i := 0
  while h : i < todo.size do
    let (f, by_) := todo[i]
    i := i + 1
    if seen.contains f then continue
    seen := seen.insert f
    if except.contains f then continue
    match pinUses? env f with
    | none => problems := problems.push m!"`{f}`, which `{by_}` relies on, has no `#pins {f}`"
    | some us =>
      pinned := pinned.push f
      todo := todo ++ us.toArray.map (·, f)
  let mut clear : NameSet := {}
  for f in pinned do
    let (c, clear') := (pinCircle? env except f []).run clear
    clear := clear'
    if let some c := c then
      problems := problems.push
        m!"the pins rely on each other: {" → ".intercalate (c.map (s!"`{·}`"))}"
      for x in c do clear := clear.insert x
  for e in except.toArray.qsort Name.lt do
    if !seen.contains e then problems := problems.push m!"the exception `{e}` is not relied on"
    -- Trusting a pinned function is of use only where it breaks a circle.
    else if (pinUses? env e).isSome && ((pinCircle? env (except.erase e) e []).run' {}).isNone then
      problems := problems.push m!"the exception `{e}` is pinned"
  unless problems.isEmpty do
    throwError m!"the properties may say too little:{indentD (MessageData.joinSep problems.toList "\n")}"

end CStyle

end
