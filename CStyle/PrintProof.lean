module

public meta import Lean.Elab.Command
public import CStyle.Print
public meta import CStyle.Print
public import CStyle.Refines
public meta import CStyle.Refines
public import CStyle.CSemLaws

/-!
# Proving what a printed function does

`prove_printed f` states and proves `f.printed`: for every value of `f`'s parameters and of the
static variables, every fuel, and whatever its callees do, the program `c_source%` prints for `f`
(`c_fn% f`), compiled with `-fwrapv`, never reaches undefined behaviour in C, and if it ends it
returns what `f`'s Lean definition returns, leaves in each `*p` what it writes there, and leaves the
static variables as it does. For an implementation, `f`'s Lean definition is `f.impl`.

It first proves the same under ISO C, where a signed overflow is undefined, as `f.printed_iso`, and
`f.printed` from that (`Fn.run_iso_le`). A function whose proof under ISO C does not go through,
as for one that overflows on some arguments, is proved with `-fwrapv` only, and reported so.
`set_option printed.iso false` proves with `-fwrapv` only, without the attempt or the report: for
a function that relies on `-fwrapv`, whose attempt would cost as much as its proof or more.

The semantics is `CStyle.CSem`, and the proof `csem_prove` (see `CStyle.CSemLaws`), which the
kernel checks with Lean's standard axioms only. It covers functions without loops, calls, arrays
and platform calls, on integers and `bool`. A function it cannot prove is reported, `f printed as
C is not proved, tested only`, with the reason, and gets no theorem: never an error, so that a
build does not depend on how far the proofs reach. The difference tests cover every function.
-/

public section

namespace CStyle

open Lean Elab Command Term
open CStyle.CAst (Fn S E)

namespace PrintProof

/-- Whether `s` has a loop. -/
meta partial def S.loops : S → Bool
  | .while .. | .doWhile .. | .for .. => true
  | .seq a b | .ite _ a b => S.loops a || S.loops b
  | .switch _ cs d => cs.any (S.loops ·.2) || d.any S.loops
  | _ => false

/-- Whether `e` reads a struct, a union, a bit field or an array parameter, which the semantics
does not cover. -/
meta partial def E.outside : E → Bool
  | .load .. | .field .. | .zero _ | .init .. | .strnlen .. | .index _ _ (.var _) _ => true
  | .var t _ => t.isAgg
  | .index t _ _ i => t.isAgg || E.outside i
  | .neg _ i | .compl _ i | .not i | .cast _ _ i => E.outside i
  | .bin _ _ a b | .cmp _ _ a b | .land a b | .lor a b => E.outside a || E.outside b
  | .cond t c a b => t.isAgg || E.outside c || E.outside a || E.outside b
  | .call t _ args => t.isAgg || args.any E.outside
  | _ => false

/-- Whether `s` uses anything the semantics does not cover: `E.outside`, a string, a member or
element written, a pointer to one or an array passed. -/
meta partial def S.outside : S → Bool
  | .set .. | .declStr .. | .store _ _ (.var _) _ _ => true
  | .call d _ args =>
    (d matches some (.place _)) || (d matches some (.decl (.agg ..) ..)) || args.any fun
      | .addr _ | .arr .. => true
      | .val e => E.outside e
      | .ref _ => false
  | .decl t _ _ e => t.isAgg || E.outside e
  | .assign _ e | .ret (some e) => E.outside e
  | .declArr t _ _ _ es => t.isAgg || es.any E.outside
  | .store t _ _ i e => t.isAgg || E.outside i || E.outside e
  | .seq a b => S.outside a || S.outside b
  | .ite c a b => E.outside c || S.outside a || S.outside b
  | .while c b | .doWhile b c => E.outside c || S.outside b
  | .for i c st b => S.outside i || E.outside c || st.any S.outside || S.outside b
  | .switch e cs d => E.outside e || cs.any (S.outside ·.2) || d.any S.outside
  | _ => false

/-- Whether `e` calls a function. -/
meta partial def E.calls : E → Bool
  | .call .. => true
  | .index _ _ _ i => E.calls i
  | .neg _ a | .compl _ a | .not a | .cast _ _ a => E.calls a
  | .bin _ _ a b | .cmp _ _ a b | .land a b | .lor a b => E.calls a || E.calls b
  | .cond _ c a b => E.calls c || E.calls a || E.calls b
  | _ => false

/-- Whether `s` calls a function or uses an array. -/
meta partial def S.callsOrArrays : S → Bool
  | .call .. | .declArr .. | .store .. => true
  | .decl _ _ _ e | .assign _ e | .ret (some e) => E.calls e || E.arrays e
  | .seq a b => S.callsOrArrays a || S.callsOrArrays b
  | .ite c a b => E.calls c || E.arrays c || S.callsOrArrays a || S.callsOrArrays b
  | .switch e cs d =>
    E.calls e || E.arrays e || cs.any (S.callsOrArrays ·.2) || d.any S.callsOrArrays
  | .while c b | .doWhile b c => E.calls c || S.callsOrArrays b
  | .for i c st b => S.callsOrArrays i || E.calls c || st.any S.callsOrArrays || S.callsOrArrays b
  | _ => false
where
  /-- Whether `e` reads an array. -/
  E.arrays : E → Bool
    | .index .. => true
    | .neg _ a | .compl _ a | .not a | .cast _ _ a => E.arrays a
    | .bin _ _ a b | .cmp _ _ a b | .land a b | .lor a b => E.arrays a || E.arrays b
    | .cond _ c a b => E.arrays c || E.arrays a || E.arrays b
    | .call _ _ args => args.any E.arrays
    | _ => false

/-- `x`'s component `k` of a tuple of `n`, nested to the right. -/
meta def component (x : Term) (k n : Nat) : MacroM Term := do
  let mut t := x
  for _ in [0:k] do t ← `($t.2)
  if k + 1 < n then `($t.1) else return t

/-- The constants of a scalar type that `c`'s definition uses: C's `const`s and enumerators,
which the proof unfolds. -/
meta def constantsOf (c : Name) : CoreM (Array Name) := do
  let some (.defnInfo d) := (← getEnv).find? c | return #[]
  let scalar := [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``Int8, ``Int16, ``Int32, ``Int64, ``Bool]
  d.value.getUsedConstants.filterM fun n => do
    let some (.defnInfo i) := (← getEnv).find? n | return false
    let ty ← Meta.MetaM.run' (Meta.whnfR i.type)
    return ty.constName?.any scalar.contains

/-- The C type `t`, as a term. -/
meta def tyTerm : CAst.Ty → Term
  | .ptr c => Unhygienic.run `(CStyle.CAst.Ty.ptr $(Syntax.mkStrLit c))
  | t => mkIdent <| `CStyle.CAst.Ty ++ match t with
    | .bool => `bool | .u8 => `u8 | .u16 => `u16 | .u32 => `u32 | .u64 => `u64 | .i8 => `i8
    | .i16 => `i16 | .i32 => `i32 | .i64 => `i64 | .size => `size | _ => `ssize

end PrintProof

/-- Reports that `f`'s printed C is not proved, and why: the tests are what cover it. -/
meta def unproved (f : Ident) (why : String) : CommandElabM Unit :=
  logInfoAt f m!"`{f.getId}` printed as C is not proved, tested only: {why}"

meta section
register_option printed.trace : Bool := {
  defValue := false
  descr := "`prove_printed` shows the goal its last step, `grind`, would get under ISO C (with \
    `-fwrapv` where `printed.iso` is false), instead of proving it"
}
register_option printed.iso : Bool := {
  defValue := true
  descr := "`prove_printed` tries the proof under ISO C first, where a signed overflow is undefined; \
    false proves with `-fwrapv` only, for a function that relies on it, saving the attempt"
}
end

/-- Fails with the goals as text, for `printed.trace`: the failure's message is what outlives the
attempt that `prove_printed` rolls back. -/
syntax (name := showGoals) "csem_show_goals" : tactic

/-- The start of `csem_show_goals`'s message. -/
meta def traceHead : String := "the goal for grind:\n"

@[tactic showGoals] meta def evalShowGoals : Tactic.Tactic := fun _ => do
  let gs ← (← Tactic.getGoals).mapM fun g => return toString (← Meta.ppGoal g)
  let text := if gs.isEmpty then "none: the rewriting proves it" else "\n".intercalate gs
  throwError (traceHead ++ text)

namespace ApiRule
/-- `prove_printed f`: the theorem `f.printed`, that the C `c_source%` prints for `f` does what `f`
does, and where it can `f.printed_iso`, the same under ISO C (see `CStyle.PrintProof`). -/
scoped syntax (name := provePrinted) (priority := high) "prove_printed " ident : command
end ApiRule
namespace Ext.Api
attribute [scoped command_parser high] ApiRule.provePrinted
end Ext.Api

open PrintProof Ext.Api in
@[command_elab ApiRule.provePrinted] meta def elabProvePrinted : CommandElab := fun stx => do
  let f : Ident := ⟨stx[1]⟩
  -- One the printer refuses is reported too; `c_source%` says why it cannot print it.
  let (fn, globals) ← try liftTermElabM (printedFn f) catch ex => do
    unproved f s!"it cannot be printed: {← ex.toMessageData.toString}"
    throwAbortCommand
  let refuse (why : String) : CommandElabM Unit := do
    unproved f why
    throwAbortCommand
  if S.outside fn.body || fn.params.any (·.2.isAgg) || fn.ret.any (·.isAgg) then
    refuse "it uses a struct, a union, a bit field, a string or an array parameter"
  -- The theorem quantifies over every value of the static variables, where the invariant may fail.
  unless fn.holds.isEmpty do
    refuse "it assumes the invariant its module's refinements prove, which the proof does not take"
  if S.loops fn.body then refuse "it has a loop"
  if S.callsOrArrays fn.body then refuse "it calls a function or uses an array"
  -- The Lean function: an implementation's, or the function itself.
  let fName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
  let implName := fName ++ `impl
  let leanId := if (← getEnv).contains implName then mkIdentFrom f implName else f
  let g ← cFunOf leanId
  unless g.models == 0 do refuse "it makes platform calls"
  let types ← liftTermElabM do
    Meta.forallTelescope (← getConstInfo g.name).type fun xs body => do
      let mut ts := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isExplicit then ts := ts.push (← PrettyPrinter.delab d.type)
        else throwErrorAt f "cannot prove `{f.getId}` printed yet: it uses an array"
      let body ← Meta.whnfR body
      let r ← if g.refs.isEmpty then pure body else Meta.whnfR ((body.prod?.map (·.1)).getD body)
      return (ts, r.isConstOf ``Unit || r.isConstOf ``PUnit)
  let (types, void) := types
  let statics := g.params.extract 0 g.statics
  for x in statics do
    unless globals.vars.any (·.1 == x.toString) do refuse s!"it uses the static array `{x}`"
  -- Named as in C, where the names are free.
  let taken := g.params.map (·.toString)
  let fresh (x : String) (also : List String := ["calls", "fuel"]) : String := Id.run do
    let mut y := x
    while taken.contains y || also.contains y do y := y ++ "'"
    return y
  let xs := g.params.mapIdx fun i p =>
    mkIdentFrom f (if p.isAnonymous || p.hasMacroScopes then .mkSimple s!"x{i}" else p)
  let binders ← (xs.zip types).mapM fun (x, t) => `(bracketedBinder| ($x:ident : $t))
  let val (x : Term) : CommandElabM Term := `(CStyle.CAst.CVal.val $x)
  -- The static variables it does not use, any value.
  let others := globals.vars.filter fun (x, _) => !statics.contains (.mkSimple x)
  let otherId (x : String) := mkIdentFrom f (.mkSimple (fresh x))
  let mut otherBinders := #[]
  for (x, _) in others do
    otherBinders := otherBinders.push (← `(bracketedBinder| ($(otherId x):ident : Int)))
  for (x, _) in globals.arrs do
    otherBinders := otherBinders.push (← `(bracketedBinder| ($(otherId x):ident : List Int)))
  -- The result: the Lean function's value, or its first component and then what it writes.
  let call ← `($leanId $(xs.map (⟨·.raw⟩))*)
  let n := g.refs.size + 1
  let written (i : Nat) : CommandElabM (Option Term) := do
    match g.refs.idxOf? i with
    | some k => some <$> liftMacroM (component call (k + 1) n)
    | none => pure none
  let result ← if g.refs.isEmpty then pure call else liftMacroM (component call 0 n)
  let globalsTerm (after : Bool) : CommandElabM Term := do
    let vars ← globals.vars.mapM fun (x, t, _) => do
      let lit := Syntax.mkStrLit x
      match statics.idxOf? (.mkSimple x) with
      | some i =>
        let v ← if after then (← written i).getDM (pure xs[i]!) else pure xs[i]!
        `(($lit, $(tyTerm t), $(← val v)))
      | none => `(($lit, $(tyTerm t), $(otherId x)))
    let arrs ← globals.arrs.mapM fun (x, t, _) =>
      `(($(Syntax.mkStrLit x), $(tyTerm t), $(otherId x)))
    `({ vars := [$vars.toArray,*], arrs := [$arrs.toArray,*] : CStyle.CAst.Globals })
  let first := g.statics
  let cParams := xs.extract first
  let args ← cParams.mapM val
  let outs ← (fn.params.zipIdx.filter (·.1.1.startsWith "*")).toArray.mapM fun (_, j) => do
    val ((← written (first + j)).getD cParams[j]!)
  let res ← if void then `(none) else `(some $(← val result))
  let name := mkIdentFrom f (fName ++ `printed)
  let consts ← liftCoreM (constantsOf g.name)
  let unfold ← (#[g.name] ++ consts).mapM fun c =>
    `(Parser.Tactic.simpLemma| $(mkIdentFrom f c):ident)
  let statesNames := globals.vars.map (·.1) ++ globals.arrs.map (·.1) |>.map (fresh ·)
  let calls := mkIdentFrom f (.mkSimple (fresh "calls" statesNames))
  let fuel := mkIdentFrom f (.mkSimple (fresh "fuel" statesNames))
  let trace := printed.trace.get (← getOptions)
  let tryIso := printed.iso.get (← getOptions)
  let tac ← if trace then
      `(tactic| (simp only [$unfold,*]; csem_run; csem_norm; csem_show_goals))
    else `(tactic| (simp only [$unfold,*]; csem_prove))
  let isoName := mkIdentFrom f (fName ++ `printed_iso)
  let statement (d : Ident) : CommandElabM Term := do
    `((CStyle.CAst.Fn.run $d $calls $fuel (c_fn% $f) [$args,*] $(← globalsTerm false)).agrees
      ($res, [$outs,*], $(← globalsTerm true)))
  -- The theorem under ISO C, `f.printed_iso`, or with `-fwrapv`, `f.printed`.
  let mkTheorem (iso : Bool) (proof : Term) : CommandElabM Syntax := do
    if iso then
      `(command|
        set_option maxRecDepth 100000 in
        set_option Elab.async false in
        /-- The C that `c_source%` prints for this function is never undefined under ISO C, and if
        it ends it does what the Lean function does. -/
        public theorem $isoName ($calls : CStyle.CAst.Calls) ($fuel : Nat) $binders*
            $otherBinders* :
            $(← statement (mkIdent ``CStyle.CAst.Dialect.iso)) := $proof)
    else
      `(command|
        set_option maxRecDepth 100000 in
        set_option Elab.async false in
        /-- The C that `c_source%` prints for this function, compiled with `-fwrapv`, is never
        undefined, and if it ends it does what the Lean function does. -/
        public theorem $name ($calls : CStyle.CAst.Calls) ($fuel : Nat) $binders*
            $otherBinders* :
            $(← statement (mkIdent ``CStyle.CAst.Dialect.wrapv)) := $proof)
  let byTac ← `(by $tac:tactic)
  -- Proved under ISO C, it follows for `-fwrapv`: the same run, where ISO C defines it.
  let argIds := xs ++ (others.map (otherId ·.1)).toArray ++
    (globals.arrs.map (otherId ·.1)).toArray
  let fromIso ← `(CStyle.CAst.Res.agrees_of_le (CStyle.CAst.Fn.run_iso_le _ _ _ _ _)
    ($isoName $calls $fuel $(argIds.map (⟨·.raw⟩))*))
  -- A proof that fails leaves no theorem and no error: the function is reported, as tested only,
  -- or as proved with `-fwrapv` only.
  let attempt (cmd : Syntax) : CommandElabM Bool := do
    let saved ← get
    -- Without the goals of every step, which would stay in memory with the file.
    withEnableInfoTree false (elabCommand cmd)
    let new := (← get).messages.toList.drop saved.messages.toList.length
    if new.any (·.severity == .error) then
      set saved
      -- What `printed.trace` showed, the goal the last step gets, is kept.
      for m in new do
        let text ← m.data.toString
        if text.startsWith traceHead then logInfoAt f text
      return false
    return true
  if tryIso then
    if ← attempt (← mkTheorem true byTac) then
      withEnableInfoTree false (elabCommand (← mkTheorem false fromIso))
      return
    if trace then
      unproved f "printed.trace is set"
      return
  if ← attempt (← mkTheorem false byTac) then
    if tryIso then
      logInfoAt f m!"`{f.getId}` printed as C is proved with -fwrapv only: the proof under ISO C, \
        where a signed overflow is undefined, did not go through"
  else
    unproved f (if trace then "printed.trace is set" else "the proof did not go through")

end CStyle

end
