module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Simp.Main
public import CStyle.Syntax
public import CStyle.Provide
public meta import CStyle.Provide

/-!
Properties of C functions, stated by the functions themselves.

A property is a C function returning `bool`, true when the property holds. `#property f by tac`
states that it holds for every value of its parameters, `theorem f.holds : ∀ x y, f x y = true`,
and proves it with `tac`. A witness is a property with no parameters, a concrete case:
`#witness f` states `theorem f.holds : f = true` and proves it by running `f`, with `c_eval`.

A property that names a header's struct (`CStyle.Provide`) is about any provider, and true of some:
`#property f of T by tac` states `f.holds.T`, that it holds for the provider `T`, with each struct it
takes a possible one if `T` was provided with a condition. `#witness f of T` runs `f` for `T`.

`c_eval` proves `e = true` for `e` without free variables by evaluation. Lean's kernel runs
everything but loops: a C loop is a `while` loop, Lean's `Loop.forIn`, which is defined by its
fixed point, not by recursion the kernel could unfold. So `c_eval` simplifies the goal, running each
loop one iteration at a time (`Loop.forIn_eq_of_monadTail`) and choosing each `if` whose condition
the kernel decides, then has the kernel decide what is left (`decide +kernel`).
-/

public section

namespace CStyle

open Lean Elab Command Tactic Meta

/-- Whether `e` has no free variables, metavariables or loose bound variables: whether the kernel
can evaluate it. -/
meta def isClosed (e : Expr) : Bool :=
  !e.hasFVar && !e.hasMVar && !e.hasLooseBVars

/-- Whether the definition `n`, or one it uses, runs a loop: a C function from user code, which
`c_eval` unfolds to run its loops. Library definitions are left alone. -/
meta partial def runsLoop (n : Name) : StateT (NameMap Bool) MetaM Bool := do
  if let some b := (← get).find? n then return b
  let env ← getEnv
  -- A header's call is its provider's function, which may run one: `evalLoops` puts it there.
  if isHeaderCall env n then return true
  let isLib := match env.getModuleIdxFor? n with
    | some i => [`Init, `Std, `Lean].contains env.header.moduleNames[i.toNat]!.getRoot
    | none => false
  let some (.defnInfo d) := env.find? n | return false
  if isLib then return false
  modify (·.insert n false)
  let uses := d.value.getUsedConstants
  let mut b := uses.contains ``Lean.Loop
  for c in uses do
    if b then break
    b ← runsLoop c
  modify (·.insert n b)
  return b

/-- `ite c t e` or `dite c t e`, with `c` decided by the kernel: the branch taken, and its proof. -/
meta def decideIte? (e : Expr) : MetaM (Option Simp.Result) := do
  let isDite := e.isAppOfArity ``dite 5
  unless e.isAppOfArity ``ite 5 || isDite do return none
  let #[α, c, inst, t, f] := e.getAppArgs | return none
  unless isClosed c do return none
  let d := mkApp2 (mkConst ``Decidable.decide) c inst
  let .ok v := Kernel.whnf (← getEnv) (← getLCtx) d | return none
  let (val, ofDecide, pos) ← if v.isConstOf ``Bool.true then
      pure (mkConst ``Bool.true, ``of_decide_eq_true, true)
    else if v.isConstOf ``Bool.false then
      pure (mkConst ``Bool.false, ``of_decide_eq_false, false)
    else return none
  let h := mkApp3 (mkConst ofDecide) c inst
    (← mkExpectedTypeHint (← mkEqRefl val) (← mkEq d val))
  let lemma := if isDite then (if pos then ``dif_pos else ``dif_neg)
    else (if pos then ``if_pos else ``if_neg)
  let proof ← mkAppOptM lemma #[c, inst, h, α, t, f]
  let branch := if isDite then (if pos then t else f).beta #[h] else if pos then t else f
  return some { expr := branch, proof? := proof }

/-- `forIn l b f` for a `Loop`, with a known state `b`: its first iteration, then the rest. -/
meta def loopStep? (e : Expr) : MetaM (Option Simp.Result) := do
  let isLoop := (e.isAppOfArity ``ForIn.forIn 8 && (e.getArg! 1).isConstOf ``Lean.Loop) ||
    e.isAppOfArity ``Lean.Loop.forIn 6
  unless isLoop do return none
  unless isClosed e do return none
  -- `forIn` is `Loop.forIn` through its instance, which simp's reducible transparency hides.
  withDefault do
  let c ← mkConstWithFreshMVarLevels ``Lean.Loop.forIn_eq_of_monadTail
  let (args, binfos, ty) ← forallMetaTelescopeReducing (← inferType c)
  let some (_, lhs, rhs) := ty.eq? | return none
  unless ← isDefEq lhs e do return none
  for a in args, bi in binfos do
    if bi.isInstImplicit && !(← a.mvarId!.isAssigned) then
      let some inst ← synthInstance? (← inferType a) | return none
      unless ← isDefEq a inst do return none
  let proof ← instantiateMVars (mkAppN c args)
  if proof.hasMVar then return none
  let proof ← mkExpectedTypeHint proof (← mkEq e (← instantiateMVars rhs))
  return some { expr := ← instantiateMVars rhs, proof? := proof }

/-- `f x`, for a C function `f` that runs a loop, unfolded once. -/
meta def unfoldLoop? (e : Expr) : StateT (NameMap Bool) MetaM (Option Simp.Result) := do
  let .const n _ := e.getAppFn | return none
  unless isClosed e do return none
  if isHeaderCall (← getEnv) n then return none
  unless ← runsLoop n do return none
  let some eqn ← getUnfoldEqnFor? n (nonRec := true) | return none
  let proof ← mkConstWithFreshMVarLevels eqn
  let (xs, _, ty) ← forallMetaTelescopeReducing (← inferType proof)
  let some (_, lhs, rhs) := ty.eq? | return none
  unless ← isDefEq lhs e do return none
  let rhs ← instantiateMVars rhs
  return some { expr := rhs.headBeta, proof? := ← instantiateMVars (mkAppN proof xs) }

/-- Simplifies `g`'s target, running its loops and choosing its `if`s; see the module docs. -/
meta def evalLoops (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let loops ← IO.mkRef ({} : NameMap Bool)
  let pre : Simp.Simproc := fun e => do
    if let some r ← decideIte? e then return .visit r
    if let some r ← loopStep? e then return .visit r
    let (r, m) ← (unfoldLoop? e).run (← loops.get)
    loops.set m
    if let some r := r then return .visit r
    return .continue
  let provided := (providerExt.getState (← getEnv)).flatMap (·.lemmas) |>.toList
  let thms ← ([``pure_bind, ``Id.run_pure, ``Id.run_bind] ++ provided).foldlM (·.addConst ·) ({} : SimpTheorems)
  let ctx ← Simp.mkContext { maxSteps := 1000000 } #[thms] (← getSimpCongrTheorems)
  let methods : Simp.Methods := {
    pre := pre >> Simp.preDefault #[]
    post := Simp.postDefault #[]
    dpre := Simp.dpreDefault #[]
    dpost := Simp.dpostDefault #[]
    discharge? := Simp.dischargeDefault? }
  let target ← instantiateMVars (← g.getType)
  let (r, _) ← Simp.main target ctx (methods := methods)
  if r.expr.isTrue then
    g.assign (← mkOfEqTrue (← r.getProof))
    return none
  applySimpResultToTarget g target r

/-- Proves `g`, without free variables, by evaluation (see the module docs), or returns `false`
when it is false. -/
meta def evalProve (g : MVarId) : MetaM Bool := g.withContext do
  let some g ← evalLoops g | return true
  let t ← instantiateMVars (← g.getType)
  let inst ← synthInstance (mkApp (mkConst ``Decidable) t)
  let d := mkApp2 (mkConst ``Decidable.decide) t inst
  let v ← match Kernel.whnf (← getEnv) (← getLCtx) d with
    | .ok v => pure v
    | .error e => throwError "c_eval: {e.toMessageData {}}"
  if v.isConstOf ``Bool.false then return false
  unless v.isConstOf ``Bool.true do
    throwError "c_eval: could not evaluate{indentExpr t}\nstuck at{indentExpr v}"
  let tt := mkConst ``Bool.true
  g.assign (mkApp3 (mkConst ``of_decide_eq_true) t inst
    (← mkExpectedTypeHint (← mkEqRefl tt) (← mkEq d tt)))
  return true

/-- Proves a goal without free variables, such as `f = true` for a C function `f` with no
parameters, by evaluation: as `decide +kernel` does, with the loops run first (see the module
docs). -/
syntax (name := cEval) "c_eval" : tactic

@[tactic cEval] meta def evalCEval : Tactic := fun _ => do
  let g ← getMainGoal
  unless ← evalProve g do
    throwError "c_eval: the goal is false{indentExpr (← g.getType)}"
  replaceMainGoal []

namespace ApiRule
/-- `#property f by tac`: the theorem `f.holds : ∀ x y, f x y = true`, over every parameter of
the C function `f`, which returns `bool`, proved by `tac`. `#property f of T by tac`, for an `f`
about any provider of a header: the theorem `f.holds.T`, that it holds for the provider `T`. -/
scoped syntax (name := property) (priority := high)
  "#property " ident (&" of " ident)? " by " tacticSeq : command

/-- `#witness f`: the theorem `f.holds : f = true`, for the C function `f`, which takes no
parameters and returns `bool`, proved by running it (`c_eval`). `#witness f of T`: for the provider
`T` of the header `f` is about. -/
scoped syntax (name := witness) (priority := high) "#witness " ident (&" of " ident)? : command
end ApiRule
namespace Ext.Api
attribute [scoped command_parser high] ApiRule.property
attribute [scoped command_parser high] ApiRule.witness
end Ext.Api

/-- `#property` where `CStyle.Ext.Api` is not open. -/
syntax (name := propertyClosed) "#property " ident (&" of " ident)? " by " tacticSeq : command
/-- `#witness` where `CStyle.Ext.Api` is not open. -/
syntax (name := witnessClosed) "#witness " ident (&" of " ident)? : command

@[command_elab propertyClosed, command_elab witnessClosed]
meta def elabPropertyClosed : CommandElab := fun stx =>
  throwErrorAt stx[0] s!"`{stx[0].getAtomVal.trimAsciiEnd}` is the API pattern's, which needs \
    `open CStyle.Ext.Api`"

/-- The headers the function `n` is about any provider of. -/
meta def headersOfName {m : Type → Type} [Monad m] [MonadEnv m] (n : Name) : m (Array CHeader) := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? (n ++ `cHeaders) | return #[]
  let .lit (.strVal s) := d.value.consumeMData | return #[]
  return ((s.splitOn ",").filterMap fun h => header? env h.toName).toArray

/-- What `#property f` and `#witness f` (`cmd`) prove. -/
structure Holds where
  /-- The theorem's name. -/
  name : Name
  /-- Its statement. -/
  statement : Expr
  /-- The condition that the statement assumes of a struct, if it assumes one. -/
  assumed : Option Name := none

/-- The statement `∀ x y, f x y = true` for the C function `n`, which `f` names, checked to return a
plain `bool`: for the provider `of?`, the type that the identifier names, where `n` is about any. Each
struct that `n` takes is then a possible one. -/
meta def holdsStatementOf (n : Name) (f : Ident) (cmd : String) (of? : Option (Ident × Name)) :
    TermElabM Holds := do
  let hs ← headersOfName n
  let shown := privateToUserName n
  if let some h := hs.find? (·.root != hs[0]!.root) then
    throwErrorAt f "`{shown}` is about two structs, `{hs[0]!.root}` and `{h.root}`: it could be proved \
      of no type"
  let (insts, type, possible) ← match of?, hs[0]? with
    | none, none => pure (#[], none, none)
    | some (t, _), none => throwErrorAt t "`{shown}` names no header's struct, so it is not about \
        `{t.getId}`: leave out `of {t.getId}`"
    | none, some h => throwErrorAt f "`{shown}` is about any `{h.name}`, and may be true of one and \
        false of another: say of which type, `{cmd} {shown} of T`"
    | some (t, type), some h => do
      let env ← getEnv
      let insts ← hs.mapM fun h => do
        let some p := provider? env h.name type |
          throwErrorAt t "`{shown}` is about any `{h.name}`, and `{t.getId}` does not provide \
            that: it needs `#provide {h.name} with {t.getId}`"
        return mkConst p.inst
      pure (insts, some type, (provider? env h.root type).bind (·.possible))
  let c ← match type with
    | some type => atType n (mkConst type) insts
    | none => mkConstWithLevelParams n
  let plain ← forallTelescope (← inferType c) fun xs ret => do
    if cmd == "#witness" && !xs.isEmpty then
      throwErrorAt f "`{shown}` takes parameters, but a witness takes none: \
        `#property {shown}` states that it holds for every value of them"
    unless ← isDefEq ret (mkConst ``Bool) do
      let refs ← refsOf f
      if refs.isEmpty then
        throwErrorAt f "`{shown}` returns `{ret}`, but a property returns `bool`"
      let names ← refs.filterMapM fun i => do
        let some x := xs[i]? | return none
        return some s!"`{(← x.fvarId!.getUserName).eraseMacroScopes}`"
      let one := names.size == 1
      throwErrorAt f "`{shown}` returns {", ".intercalate names.toList} as well as its `bool`, \
        as it writes through {if one then "it" else "them"} or passes {if one then "it" else "them"} \
        on, but a property returns a plain `bool`: take a model by value, `T x` rather than \
        `<T *x>`, and pass its address to calls, `&x`"
    mkForallFVars xs (← mkEq (mkAppN c xs) (mkConst ``Bool.true))
  let some type := type | return { name := n ++ `holds, statement := plain }
  let name := n ++ `holds ++ type
  -- What is assumed is found with the statement, so that no check can think otherwise.
  let some c := possible | return { name, statement := plain }
  let assumed ← IO.mkRef false
  let some statement ← atProviderOf n (mkConst type) insts c fun α ok xs e => do
      let structs ← structsOf α xs
      assumed.set !structs.isEmpty
      some <$> assuming ok structs (← mkEq e (mkConst ``Bool.true))
    | throwErrorAt f "unreachable: no statement"
  return { name, statement, assumed := if ← assumed.get then some c else none }

/-- Whether `n.holds` states what `#property n` or `#witness n` does, for the C function `n`, about no
header: a theorem of that name could say anything. `none` if there is no such theorem. -/
meta def provedPlain? (n : Name) : TermElabM (Option Bool) := do
  let some info := (← getEnv).find? (n ++ `holds) | return none
  unless (← headersOfName n).isEmpty do return false
  return info.type == (← holdsStatementOf n (mkIdent (`_root_ ++ n)) "#property" none).statement

/-- `holdsStatementOf` for the function that `f` names, and the type that `of?` names. -/
meta def holdsStatement (f : Ident) (cmd : String) (of? : Option Ident := none) : TermElabM Holds := do
  let n ← realizeGlobalConstNoOverloadWithInfo f
  -- Of a function about no header, `of T` is an error, whatever `T` is.
  let plain := (← headersOfName n).isEmpty
  let typed ← of?.mapM fun (t : Ident) => do
    if plain then return (t, Name.anonymous)
    return (t, (← providerType t).2)
  holdsStatementOf n f cmd typed

/-- Declares `name : type`, that `f` holds, proved by `proof`. -/
meta def addHolds (f : Ident) (name : Name) (type proof : Expr) : TermElabM Unit := do
  let proof ← instantiateMVars proof
  if proof.hasSorry || proof.hasSyntheticSorry || proof.hasMVar then
    throwErrorAt f "the proof of `{f.getId}` did not finish"
  if (← getEnv).contains name then
    let holds := (privateToUserName name).replacePrefix (← realizeGlobalConstNoOverload f) .anonymous
    throwErrorAt f (if holds == `holds then m!"`{f.getId}` is proved already"
      else m!"`{f.getId}` is proved of `{holds.replacePrefix `holds .anonymous}` already")
  addDecl (.thmDecl { name, levelParams := [], type, value := proof })
  addConstInfo (mkIdentFrom f name) name

@[command_elab CStyle.ApiRule.property] meta def elabProperty : CommandElab := fun stx => do
  let f : Ident := ⟨stx[1]⟩
  liftTermElabM do
    let { name := n, statement := type, .. } ← holdsStatement f "#property" ((optional? stx[2]).map fun _ => ⟨stx[2][1]⟩)
    let proof ← Term.withoutErrToSorry do
      let p ← Term.elabTermEnsuringType (← `(by $(⟨stx[4]⟩):tacticSeq)) type
      Term.synthesizeSyntheticMVarsNoPostponing
      pure p
    addHolds f n type proof

@[command_elab CStyle.ApiRule.witness] meta def elabWitness : CommandElab := fun stx => do
  let f : Ident := ⟨stx[1]⟩
  liftTermElabM do
    let { name := n, statement := type, .. } ← holdsStatement f "#witness" ((optional? stx[2]).map fun _ => ⟨stx[2][1]⟩)
    let proof ← mkFreshExprMVar type
    unless ← evalProve proof.mvarId! do
      throwErrorAt f "`{f.getId}` returns `false`, so it is no witness"
    addHolds f n type proof

end CStyle

end
