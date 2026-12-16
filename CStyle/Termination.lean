module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Cases
public import CStyle.Syntax

/-!
Recursive C functions as total definitions.

A C function calling itself is declared as a `def` whose recursion `c_decreasing` proves ends, and
only if that fails as a `partial def`, which proofs cannot unfold. `c_decreasing` proves what Lean's
`decreasing_tactic` does, the usual C recursion over a pointer: a call on `p->next`, after `p` was
found not `NULL`, is on a smaller value, since `p`'s object holds it; and what `grind` proves of
integers, such as `f(n - 1)` after `n` was found not zero.
-/

public section

namespace CStyle

open Lean Elab Command Tactic Meta

/-- Splits the goal on each pointer to a struct in context, `NULL` or an object. -/
syntax (name := cPtrCases) "c_ptr_cases" : tactic

@[tactic cPtrCases] meta def evalCPtrCases : Tactic := fun _ => do
  let g ← getMainGoal
  g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars d.type)
      let .const n _ := ty.getAppFn | continue
      unless n matches .str _ "*" do continue
      let subgoals ← g.cases d.fvarId
      replaceMainGoal (subgoals.map (·.mvarId)).toList
      return
    throwError "no pointer to case on"

macro_rules
  | `(tactic| c_decreasing) => `(tactic| first
      | decreasing_tactic
      | (simp_wf; c_ptr_cases <;> simp_all [CPtr.get, CPtr.isSome] <;> omega)
      | (simp_wf; grind))

/-- The number of errors logged so far. -/
meta def errorCount : CommandElabM Nat :=
  return (← get).messages.toList.countP (·.severity == .error)

@[command_elab cTotal] meta def elabCTotal : CommandElab := fun stx => do
  let saved ← get
  let before ← errorCount
  elabCommand stx[1]
  if (← errorCount) > before then
    -- Lean could not prove the recursion ends: the function is `partial` instead.
    set saved
    elabCommand stx[2]

end CStyle

end
