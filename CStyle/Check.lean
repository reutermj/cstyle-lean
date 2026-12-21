module

public meta import Lean.Elab.Command

/-!
Checks of an API (docs/writing-an-api.md): what a reviewer skips, because the build checks it.

`#check_api M₁, M₂`, given all the modules of an API, fails unless, in them:

- every declaration depends on Lean's standard axioms alone (`propext`, `Classical.choice`,
  `Quot.sound`): no `sorry`, no `native_decide`, no axiom of its own;
- every C function named `prop_…` has its theorem from `#property`, and every one named
  `witness_…` its theorem from `#witness`;
- if a module has an implementation (`implements`), each `export` of the modules has one proved
  equivalent to its spec, by `refines`. An API with no implementation yet needs no refinement.

What each module is comes from what it declares, not from its name.

The theorems a module generates are often private, so the command reads each module's private
declarations: a `module` running it imports each with `import all`.
-/

public section

namespace CStyle

open Lean Elab Command

-- `s[i]` on `Syntax` leaves the goal `True`; close it before `get_elem_tactic`'s slower rules
-- (see `CStyle/Syntax.lean`).
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| exact True.intro)

namespace ApiRule
/-- `#check_api M₁, M₂`, the modules of an API: fails unless they depend on the standard axioms
alone, every `prop_…` and `witness_…` function is proved by `#property` or `#witness`, and, if a
module has an implementation, every `export` is proved refined by `refines`. -/
scoped syntax (name := checkApi) (priority := high) "#check_api " ident,+ : command
end ApiRule
namespace Ext.Api
attribute [scoped command_parser high] ApiRule.checkApi
end Ext.Api

/-- `#check_api` where `CStyle.Ext.Api` is not open. -/
syntax (name := checkApiClosed) "#check_api " ident,+ : command

@[command_elab checkApiClosed] meta def elabCheckApiClosed : CommandElab := fun stx =>
  throwErrorAt stx[0] "`#check_api` is the API pattern's, which needs `open CStyle.Ext.Api`"

/-- The axioms Lean's own library and tactics rely on. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The declarations of the imported module `m`, its private ones included. -/
meta def checkedConsts (ref : Syntax) (m : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? m | throwErrorAt ref "`{m}` is not imported"
  let imp := env.header.modules[idx.toNat]!
  let data := env.header.moduleData[idx.toNat]!
  if data.isModule && !imp.importAll then
    throwErrorAt ref "`{m}` is imported without its private declarations, which the checks \
      read: import it with `import all {m}`"
  return data.constNames

/-- Whether `n` names a C function, `f` rather than one of the declarations made for it. -/
meta def isCFunction (env : Environment) (n : Name) (pre : String) : Bool :=
  match privateToUserName n with
  | f@(.str _ s) => s.startsWith pre && !f.isInternalDetail && (env.find? n matches some (.defnInfo _))
  | _ => false

@[command_elab CStyle.ApiRule.checkApi] meta def elabCheckApi : CommandElab := fun stx => do
  let env ← getEnv
  let mut consts : Array Name := #[]
  let mut seen : NameSet := {}
  for m in stx[1].getSepArgs do
    if seen.contains m.getId then continue
    seen := seen.insert m.getId
    consts := consts ++ (← checkedConsts m m.getId)
  let names : NameSet := consts.foldl (fun s n => s.insert (privateToUserName n)) {}
  let mut problems : Array MessageData := #[]
  -- The axioms of a declaration of an imported module are recorded with it: only private ones
  -- are traversed.
  let axioms ← consts.filterMapM fun n => do
    if (privateToUserName n).isInternalDetail then return none
    let bad := (← collectAxioms n).filter (!standardAxioms.contains ·)
    return if bad.isEmpty then none else some (n, bad)
  for (n, bad) in axioms.qsort (·.1.lt ·.1) do
    let f := privateToUserName n
    problems := problems.push <| if bad == #[n] then m!"`{f}` is an axiom" else
      let axs := bad.toList.map fun a =>
        if a == ``sorryAx then "`sorry`" else s!"`{privateToUserName a}`"
      m!"`{f}` depends on {", ".intercalate axs}"
  for n in consts.qsort Name.lt do
    let f := privateToUserName n
    if isCFunction env n "prop_" && !names.contains (f ++ `holds) then
      problems := problems.push m!"`{f}` is a property without `#property {f}`"
    if isCFunction env n "witness_" && !names.contains (f ++ `holds) then
      problems := problems.push m!"`{f}` is a witness without `#witness {f}`"
  -- `implements f` declares `f.impl.cGlue`, C's `f` calling the implementation.
  if consts.any (· matches .str (.str _ "impl") "cGlue") then
    let exports := consts.filterMap fun
      | .str f "cExport" => some (privateToUserName f)
      | _ => none
    for f in exports.qsort Name.lt do
      unless names.contains (f ++ `refines) do
        problems := problems.push m!"`{f}` is an export without `refines {f}`"
  unless problems.isEmpty do
    throwError m!"the API's checks fail:{indentD (MessageData.joinSep problems.toList "\n")}"

end CStyle

end
