module

public meta import Lean.Elab.Command
public import CStyle.Implements
public meta import CStyle.Implements

/-!
Refinement: `refines f with abs, inv by tac` proves that the implementation of the export `f`,
`f.impl` (see `CStyle.Implements`), is equivalent to its spec, `f`, and `refines initially init
with abs, inv by tac` that the implementation starts where the spec does. Each generates the
theorem's statement, so nobody writes or reviews it: `tac` proves it.

The implementation's state is its static variables, and the models of the platform it calls,
which it takes as hidden parameters. The abstraction function `abs` is a C function with no
parameters of its own, `nh_host abs(void)`, that reads that state (the platform's models as model
parameters, `nh_host abs<nh_host *host>(void)`) and gives what it means in the spec's model. The
invariant `inv`, optional, is a C function of the same state returning `bool`.

`refines f with abs, inv` is `f.refines`: for every state where `inv` holds and every argument, the
implementation returns what the spec run on `abs` of the state returns, and writes the same through
each pointer; `abs` of its new state is the spec's new model; and `inv` holds of the new state.
`refines initially init with abs, inv` is `init.refines`: `abs` of the initial state, the static
variables' initial values with the platform's models as they are, is `init`'s model, and `inv`
holds of it.

The state is matched by name: each function takes the parts it uses, a static variable `x` as the
parameter `x`, and a platform's model as the model parameter of its name. A static array has its
declared size, which the statement assumes and, for one the implementation writes, concludes.

`runCalls_refines` puts them together: from a state where `inv` holds, any sequence of calls on
the implementation returns what the same calls on the spec do, so whatever is proved of the spec
holds of the implementation.
-/

public section

namespace CStyle

/-- The results of the calls `cs`, one after another from the state `s`, where `step s c` is what
the call `c` returns and the state after it, and the state after the last. -/
def runCalls (step : σ → α → β × σ) : σ → List α → List β × σ
  | s, [] => ([], s)
  | s, c :: cs =>
    let r := step s c
    let rs := runCalls step r.2 cs
    (r.1 :: rs.1, rs.2)

/-- An implementation `impl` that returns what `spec` does, in the state `abs` gives, and moves to
a state `abs` gives `spec`'s next, keeping `inv`, returns what `spec` does over any sequence of
calls. -/
theorem runCalls_refines {impl : σ → α → β × σ} {spec : μ → α → β × μ} (abs : σ → μ)
    (inv : σ → Prop)
    (h : ∀ s c, inv s → (impl s c).1 = (spec (abs s) c).1 ∧
      abs (impl s c).2 = (spec (abs s) c).2 ∧ inv (impl s c).2) :
    ∀ cs s, inv s → (runCalls impl s cs).1 = (runCalls spec (abs s) cs).1 ∧
      abs (runCalls impl s cs).2 = (runCalls spec (abs s) cs).2 ∧ inv (runCalls impl s cs).2
  | [], _, hs => ⟨rfl, rfl, hs⟩
  | c :: cs, s, hs => by
    obtain ⟨h1, h2, h3⟩ := h s c hs
    obtain ⟨ih1, ih2, ih3⟩ := runCalls_refines abs inv h cs _ h3
    simp only [runCalls]
    rw [h2] at ih1 ih2
    exact ⟨by rw [h1, ih1], ih2, ih3⟩

open Lean Elab Command

-- `s[i]` on `Syntax` leaves the goal `True`; close it before `get_elem_tactic`'s slower rules
-- (see `CStyle/Syntax.lean`).
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| exact True.intro)

/-- `c_param_type% f k`: the type of `f`'s explicit parameter `k`. -/
syntax (name := cParamType) "c_param_type%" ident num : term

@[term_elab cParamType] meta def elabCParamType : Term.TermElab := fun stx _ => do
  let some t ← paramType? stx[1] (stx[2].isNatLit?.getD 0) |
    throwErrorAt stx[1] "cannot read the type of parameter {stx[2].isNatLit?.getD 0} of `{stx[1]}`"
  return t

/-- The module that declares `n`: this one, or one imported. -/
meta def moduleOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)).getD env.mainModule

/-- The declaration of the static variable `x` that the function `g` takes, in `g`'s module: this
one, or one a refinement in a module of its own imports with `import all`. Only there, so that a
declaration of this module named like it cannot stand in for it. -/
meta def staticDecl? (g x : Name) : CoreM (Option ConstantInfo) := do
  let env ← getEnv
  return env.find? (mkPrivateNameCore (moduleOf env g) x)

/-- `c_static_type% g x`: the type of the static variable `x` that `g` takes, that of its initial
value. A function taking a static array takes any storage for it. -/
syntax (name := cStaticType) "c_static_type%" ident ident : term

@[term_elab cStaticType] meta def elabCStaticType : Term.TermElab := fun stx _ => do
  let g ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let some c ← staticDecl? g stx[2].getId |
    throwErrorAt stx[2] "`{stx[2].getId}` is not a static variable of `{stx[1].getId}`'s module"
  return c.type

namespace ApiRule
/-- `refines f with abs, inv by tac`: the theorem `f.refines`, that `f`'s implementation is
equivalent to its spec, with `abs` the abstraction function and `inv` the invariant. -/
scoped syntax (name := cRefines) (priority := high) "refines " ident " with " ident
  (", " ident)? " by " Parser.Tactic.tacticSeq : command

/-- `refines initially init with abs, inv by tac`: the theorem `init.refines`, that `abs` of the
implementation's initial state is `init`'s model, the spec's, and `inv` holds of it. -/
scoped syntax (name := cRefinesInitially) (priority := high) "refines "
  &"initially " ident " with " ident (", " ident)? " by " Parser.Tactic.tacticSeq : command
end ApiRule
namespace Ext.Api
attribute [scoped command_parser high] ApiRule.cRefines
attribute [scoped command_parser high] ApiRule.cRefinesInitially
end Ext.Api

/-- A C function, as the refinement theorems call it. -/
structure CFun where
  id : Ident
  name : Name
  /-- Its explicit parameters: its model parameters, its static variables, and its C ones. -/
  params : Array Name
  models : Nat
  statics : Nat
  refs : Array Nat

meta def cFunOf (id : Ident) : CommandElabM CFun := do
  let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  let params ← liftTermElabM do
    Meta.forallTelescope (← getConstInfo name).type fun xs _ => xs.filterMapM fun x => do
      let d ← x.fvarId!.getDecl
      return if d.binderInfo.isExplicit then some d.userName else none
  let models ← liftTermElabM (modelParamsOf id)
  let statics := match ← liftTermElabM (recordOf? id `cStatics) with
    | some s => (s.splitOn ",").filter (!·.isEmpty) |>.length
    | none => 0
  return ⟨id, name, params, models, statics, ← refsOfName id⟩

/-- The state parameters of `g`: its model parameters and static variables, each with whether it
is a static variable. -/
meta def CFun.state (g : CFun) : Array (Name × Bool) :=
  (g.params.extract 0 (g.models + g.statics)).zipIdx.map fun (x, i) => (x, i ≥ g.models)

/-- A part of the implementation's state: its name, whether it is a static variable, a function
taking it with its index there, and, for a static array, its size. -/
structure StatePart where
  name : Name
  isStatic : Bool
  src : Ident
  idx : Nat
  size : Option Nat

/-- The state the functions `gs` take, each part once, in the order they first take it. `gs` must
take nothing else. -/
meta def stateOf (gs : Array CFun) : CommandElabM (Array StatePart) := do
  let mut parts : Array StatePart := #[]
  for g in gs do
    for ((x, isStatic), i) in g.state.zipIdx do
      match parts.find? (·.name == x) with
      | some p =>
        unless p.isStatic == isStatic do
          throwErrorAt g.id "`{x}` is a static variable for `{p.src.getId}` and a model \
            parameter for `{g.id.getId}`"
        -- A static variable is the same variable, of its type, whichever function takes it.
        let same ← if isStatic then pure true else liftTermElabM do
          let (some a, some b) := (← paramType? p.src p.idx, ← paramType? g.id i) | pure false
          Meta.isDefEq a b
        unless same do
          throwErrorAt g.id "`{g.id.getId}` takes `{x}` of a different type than `{p.src.getId}`"
      | none =>
        let size ← if isStatic then staticSize g x else pure none
        parts := parts.push ⟨x, isStatic, g.id, i, size⟩
  return parts
where
  /-- The size of the static variable `x` if it is an array: that of its initial value. -/
  staticSize (g : CFun) (x : Name) : CommandElabM (Option Nat) := do
    let ref := g.id
    let some d ← liftCoreM (staticDecl? g.name x) |
      throwErrorAt ref "cannot read the static variable `{x}` of `{ref.getId}`: a refinement goes \
        in the module of its implementation, or in one importing it with `import all`"
    liftTermElabM do
      let t ← Meta.whnfR d.type
      unless t.isAppOfArity ``Array 1 do return none
      let n ← Meta.whnf (mkApp2 (mkConst ``Array.size [0]) t.appArg! (mkConst d.name))
      let some n ← Meta.evalNat n |>.run | throwErrorAt ref "cannot work out the size of `{x}`"
      return some n

/-- `g`, which takes no C parameters, called on the state, where the term of each part is
`term`. -/
meta def stateCall (g : CFun) (term : Name → TermElabM Term) : TermElabM Term := do
  unless g.params.size == g.models + g.statics do
    throwErrorAt g.id "`{g.id.getId}` takes parameters: it reads the implementation's state \
      alone, as `T {g.id.getId}(void)` reading static variables, with the platform's models as \
      its model parameters"
  let args ← g.params.mapM term
  `(c_res% $g.id ($g.id $args*))

/-- `ts` joined by `∧`, `True` for none. -/
meta def conj (ts : Array Term) : MacroM Term := do
  let some last := ts.back? | `(True)
  ts.pop.foldrM (fun t acc => `($t ∧ $acc)) last

/-- Declares the theorem `name`, documented by `doc`, and records it as `r` if Lean's standard
axioms alone prove it: not where the proof failed, which leaves `sorryAx`. -/
meta def declareTheorem (name : Ident) (doc : String)
    (binders : Array (TSyntax ``Parser.Term.bracketedBinder)) (stmt : Term)
    (tac : TSyntax ``Parser.Tactic.tacticSeq) (r : RefinementProved) : CommandElabM Unit := do
  elabCommand (← `(command| theorem $name $binders* : $stmt := by $tac))
  let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo name)
  addDocStringCore n doc
  let axioms ← liftCoreM (collectAxioms n)
  if axioms.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) then
    modifyEnv (refinementExt.addEntry · r)

/-- The invariant `inv?` as a refinement about the static variables of the module `m` records it:
by the name `c_source%` knows its C function by, which is `m`'s. One of another module, which
reads none of them, may share that name with one of `m`. -/
meta def recordedInv (env : Environment) (m : Name) (inv? : Option CFun) : Option Name := do
  let inv ← inv?
  if moduleOf env inv.name != m then none
  return (privateToUserName? inv.name).getD inv.name

/-- The binders of the state parts `parts`: each with its type, and a static array's size. -/
meta def stateBinders (parts : Array StatePart) :
    CommandElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  let mut bs := #[]
  for p in parts do
    let x := mkIdentFrom p.src p.name
    let ty ← if p.isStatic then `(c_static_type% $p.src $x)
      else `(c_param_type% $p.src $(Syntax.mkNumLit (toString p.idx)))
    bs := bs.push (← `(Parser.Term.bracketedBinderF| ($x : $ty)))
  for p in parts do
    if let some n := p.size then
      let h := mkIdentFrom p.src (p.name.appendAfter "_size")
      let x := mkIdentFrom p.src p.name
      bs := bs.push (← `(Parser.Term.bracketedBinderF|
        ($h : Array.size $x = $(Syntax.mkNumLit (toString n)))))
  return bs

/-- Checks that none of `parts` is one of `names`, which the statement binds. -/
meta def checkNames (ref : Syntax) (parts : Array Name) (names : List Name) :
    CommandElabM Unit := do
  for x in names do
    if parts.contains x then
      throwErrorAt ref "`{x}` names a parameter or part of the state, but the refinement \
        theorem binds it"

-- Its quotation is the extension's `refines`.
open Ext.Api in
@[command_elab CStyle.ApiRule.cRefines] meta def elabCRefines : CommandElab := fun stx => do
  let `(command| refines $f:ident with $absId:ident $[, $invId?:ident]? by $tac:tacticSeq) := stx |
    throwUnsupportedSyntax
  let fName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
  unless (← getEnv).contains (fName ++ `impl) do
    throwErrorAt f "`{f.getId}` has no implementation: `refines` proves one equivalent to its spec"
  let spec ← cFunOf f
  let impl ← cFunOf (mkIdentFrom f (f.getId ++ `impl))
  let abs ← cFunOf absId
  let inv? ← invId?.mapM cFunOf
  if spec.models > 1 then
    throwErrorAt f "`{f.getId}` has {spec.models} model parameters: a refinement relates the \
      implementation's state to one model, which `{absId.getId}` gives"
  let parts ← stateOf (#[impl, abs] ++ inv?.toArray)
  let first := impl.models + impl.statics
  let cParams := impl.params.extract first
  unless cParams.size + spec.models == spec.params.size do
    throwErrorAt f "`{f.getId}` and its implementation take different parameters"
  for x in cParams do
    if parts.any (·.name == x) then
      throwErrorAt f "`{x}` is a parameter of `{f.getId}` and part of the implementation's state"
  let implT := mkIdent `got
  let specT := mkIdent `want
  let hinv := mkIdent `hinv
  checkNames f (parts.map (·.name) ++ cParams) [`got, `want, `hinv]
  let xs := cParams.map (mkIdentFrom f ·)
  let num (k : Nat) := Syntax.mkNumLit (toString k)
  let stmt ← liftTermElabM do
    let var (x : Name) : TermElabM Term := pure (mkIdentFrom f x)
    -- A part's value after the call: what the implementation wrote, or what it was.
    let after (x : Name) : TermElabM Term := do
      match impl.params.idxOf? x with
      | some i => if i < first && impl.refs.contains i then
          `(c_ref% $impl.id $(num i) $implT $(mkIdentFrom f x)) else var x
      | none => var x
    let absNow ← stateCall abs var
    let implCall ← `($impl.id $(impl.params.map (mkIdentFrom f ·))*)
    let specCall ← if spec.models == 1 then `($f ($absNow) $xs*) else `($f $xs*)
    let mut goals : Array Term := #[← `(c_res% $impl.id $implT = c_res% $f $specT)]
    for (x, j) in xs.zipIdx do
      if impl.refs.contains (first + j) || spec.refs.contains (spec.models + j) then
        goals := goals.push (← `(c_ref% $impl.id $(num (first + j)) $implT $x =
          c_ref% $f $(num (spec.models + j)) $specT $x))
    let writes := (Array.range first).any impl.refs.contains
    let specWrites := spec.models == 1 && spec.refs.contains 0
    if writes || specWrites then
      let model ← if specWrites then `(c_ref% $f 0 $specT ($absNow)) else pure absNow
      goals := goals.push (← `($(← stateCall abs after) = $model))
    if writes then
      for p in parts do
        if let some n := p.size then
          if (impl.params.idxOf? p.name).any fun i => i < first && impl.refs.contains i then
            goals := goals.push (← `(Array.size $(← after p.name) = $(num n)))
      if let some inv := inv? then
        goals := goals.push (← `($(← stateCall inv after) = true))
    let body ← liftMacroM (conj goals)
    `(let $implT := $implCall; let $specT := $specCall; $body)
  let mut binders ← stateBinders parts
  for (x, j) in xs.zipIdx do
    binders := binders.push (← `(Parser.Term.bracketedBinderF| ($x : c_param_type% $impl.id
      $(num (first + j)))))
  if let some inv := inv? then
    let invNow ← liftTermElabM (stateCall inv fun x => pure (mkIdentFrom f x))
    binders := binders.push (← `(Parser.Term.bracketedBinderF| ($hinv : $invNow = true)))
  let name := mkIdentFrom f (f.getId ++ `refines)
  let env ← getEnv
  let mod := moduleOf env impl.name
  declareTheorem name s!"The implementation of `{f.getId}` refines its spec: generated by \
    `refines`." binders stmt tac
    { fn := fName, initially := false, mod, inv := recordedInv env mod inv? }

open Ext.Api in
@[command_elab CStyle.ApiRule.cRefinesInitially] meta def elabCRefinesInitially : CommandElab := fun stx => do
  let `(command| refines initially $init:ident with $absId:ident $[, $invId?:ident]?
      by $tac:tacticSeq) := stx | throwUnsupportedSyntax
  let initF ← cFunOf init
  let abs ← cFunOf absId
  let inv? ← invId?.mapM cFunOf
  let parts ← stateOf (#[abs, initF] ++ inv?.toArray)
  -- The platform's models are as they are; the static variables, their initial values.
  let models := parts.filter (!·.isStatic)
  let (initT, absT, invT) ← liftTermElabM do
    let var (x : Name) : TermElabM Term := pure (mkIdentFrom init x)
    return (← stateCall initF var, ← stateCall abs var, ← inv?.mapM (stateCall · var))
  let mut goals : Array Term := #[← `($absT = $initT)]
  if let some invT := invT then goals := goals.push (← `($invT = true))
  let stmt ← liftMacroM (conj goals)
  let binders ← stateBinders models
  let name := mkIdentFrom init (init.getId ++ `refines)
  let env ← getEnv
  let mod := moduleOf env abs.name
  declareTheorem name s!"The implementation starts where the spec does, in `{init.getId}`'s \
    model: generated by `refines initially`." binders stmt tac
    { fn := initF.name, initially := true, mod, inv := recordedInv env mod inv? }

end CStyle
