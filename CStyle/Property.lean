module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Simp.Main
public import CStyle.Syntax

/-!
Properties of C functions, stated by the functions themselves.

A property is a C function returning `bool`, true when the property holds. `#property f by tac`
states that it holds for every value of its parameters, `theorem f.holds : ∀ x y, f x y = true`,
and proves it with `tac`. A witness is a property with no parameters, a concrete case:
`#witness f` states `theorem f.holds : f = true` and proves it by running `f`, with `c_eval`.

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
  let thms ← [``pure_bind, ``Id.run_pure, ``Id.run_bind].foldlM (·.addConst ·) ({} : SimpTheorems)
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
the C function `f`, which returns `bool`, proved by `tac`. -/
scoped syntax (name := property) (priority := high) "#property " ident " by " tacticSeq : command

/-- `#witness f`: the theorem `f.holds : f = true`, for the C function `f`, which takes no
parameters and returns `bool`, proved by running it (`c_eval`). -/
scoped syntax (name := witness) (priority := high) "#witness " ident : command
end ApiRule
namespace Ext.Api
attribute [scoped command_parser high] ApiRule.property
attribute [scoped command_parser high] ApiRule.witness
end Ext.Api

/-- `#property` where `CStyle.Ext.Api` is not open. -/
syntax (name := propertyClosed) "#property " ident " by " tacticSeq : command
/-- `#witness` where `CStyle.Ext.Api` is not open. -/
syntax (name := witnessClosed) "#witness " ident : command

@[command_elab propertyClosed, command_elab witnessClosed]
meta def elabPropertyClosed : CommandElab := fun stx =>
  throwErrorAt stx[0] s!"`{stx[0].getAtomVal.trimAsciiEnd}` is the API pattern's, which needs \
    `open CStyle.Ext.Api`"

/-- The statement `∀ x y, f x y = true` for the C function `f`, checked to return a plain `bool`. -/
meta def holdsStatement (f : Ident) (cmd : String) : TermElabM (Name × Expr) := do
  let n ← realizeGlobalConstNoOverloadWithInfo f
  let c ← mkConstWithLevelParams n
  forallTelescope (← inferType c) fun xs ret => do
    if cmd == "#witness" && !xs.isEmpty then
      throwErrorAt f "`{f.getId}` takes parameters, but a witness takes none: \
        `#property {f.getId}` states that it holds for every value of them"
    unless ← isDefEq ret (mkConst ``Bool) do
      let refs ← refsOf f
      if refs.isEmpty then
        throwErrorAt f "`{f.getId}` returns `{ret}`, but a property returns `bool`"
      let names ← refs.filterMapM fun i => do
        let some x := xs[i]? | return none
        return some s!"`{(← x.fvarId!.getUserName).eraseMacroScopes}`"
      let one := names.size == 1
      throwErrorAt f "`{f.getId}` returns {", ".intercalate names.toList} as well as its `bool`, \
        as it writes through {if one then "it" else "them"} or passes {if one then "it" else "them"} \
        on, but a property returns a plain `bool`: take a model by value, `T x` rather than \
        `<T *x>`, and pass its address to calls, `&x`"
    return (n, ← mkForallFVars xs (← mkEq (mkAppN c xs) (mkConst ``Bool.true)))

/-- Declares `f.holds : type`, proved by `proof`. -/
meta def addHolds (f : Ident) (n : Name) (type proof : Expr) : TermElabM Unit := do
  let proof ← instantiateMVars proof
  if proof.hasSorry || proof.hasSyntheticSorry || proof.hasMVar then
    throwErrorAt f "the proof of `{f.getId}` did not finish"
  let name := n ++ `holds
  addDecl (.thmDecl { name, levelParams := [], type, value := proof })
  addConstInfo (mkIdentFrom f name) name

@[command_elab CStyle.ApiRule.property] meta def elabProperty : CommandElab := fun stx => do
  let f : Ident := ⟨stx[1]⟩
  liftTermElabM do
    let (n, type) ← holdsStatement f "#property"
    let proof ← Term.withoutErrToSorry do
      let p ← Term.elabTermEnsuringType (← `(by $(⟨stx[3]⟩):tacticSeq)) type
      Term.synthesizeSyntheticMVarsNoPostponing
      pure p
    addHolds f n type proof

@[command_elab CStyle.ApiRule.witness] meta def elabWitness : CommandElab := fun stx => do
  let f : Ident := ⟨stx[1]⟩
  liftTermElabM do
    let (n, type) ← holdsStatement f "#witness"
    let proof ← mkFreshExprMVar type
    unless ← evalProve proof.mvarId! do
      throwErrorAt f "`{f.getId}` returns `false`, so it is no witness"
    addHolds f n type proof

end CStyle

end
