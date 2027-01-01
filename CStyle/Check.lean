module

public meta import Lean.Elab.Command
public import CStyle.Property
public meta import CStyle.Property

/-!
Checks of an API (docs/writing-an-api.md): what a reviewer skips, because the build checks it.

`#check_api M₁, M₂`, given all the modules of an API, fails unless, in them:

- every declaration depends on Lean's standard axioms alone (`propext`, `Classical.choice`,
  `Quot.sound`): no `sorry`, no `native_decide`, no axiom of its own;
- every C function named `prop_…` has its theorem from `#property`, and every one named
  `witness_…` its theorem from `#witness`;
- if a module has an implementation (`implements`), each `export` of the modules has one proved
  equivalent to its spec, by `refines`. An API with no implementation yet needs no refinement.

A property about any provider of a header (`CStyle.Provide`) has to be proved of some type, by
`#property p of T`. `#check_api M₁, M₂ of T, U` is for a list of types: every such property of the
modules has to be proved of each. Where a type is provided with a condition, the check says it too,
`of T where c`, so that who reads the check sees what the rules are true of.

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
module has an implementation, every `export` is proved refined by `refines`. `of T where c`: every
property about any provider of a header is proved of `T`, whose servers are those where `c` holds. -/
scoped syntax (name := checkApi) (priority := high)
  "#check_api " ident,+ (&" of " sepBy1(ident (" where " ident)?, ",", ", "))? : command
end ApiRule
namespace Ext.Api
attribute [scoped command_parser high] ApiRule.checkApi
end Ext.Api

/-- `#check_api` where `CStyle.Ext.Api` is not open. -/
syntax (name := checkApiClosed)
  "#check_api " ident,+ (&" of " sepBy1(ident (" where " ident)?, ",", ", "))? : command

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

/-- The providers a `#check_api` names after `of`: each with its type, where its condition is the one
it was provided with. -/
meta def checkedProviders (stx : Syntax) : TermElabM (Array (Ident × Name)) := do
  let env ← getEnv
  stx[1].getSepArgs.mapM fun s => do
    let t : Ident := ⟨s[0]⟩
    let (_, type) ← providerType t
    let ps := (providerExt.getState env).filter (·.type == type)
    if ps.isEmpty then throwErrorAt t "`{t.getId}` provides no header"
    let declared := ps.findSome? (·.possible)
    let said ← (optional? s[1]).mapM fun _ => realizeGlobalConstNoOverloadWithInfo s[1][1]
    match declared, said with
    | some c, none => throwErrorAt t "the rules of `{t.getId}` are proved only of values where `{c}` is \
        true: say so, `{t.getId} where {c}`"
    | none, some _ => throwErrorAt s[1][1] "`{t.getId}` was provided without a condition: its rules are \
        about every value of it. Leave out `where {s[1][1].getId}`"
    | some c, some d => unless c == d do
        throwErrorAt s[1][1] "`{t.getId}` was provided with another condition, `{c}`"
    | none, none => pure ()
    return (t, type)

/-- What is wrong with how the modules declaring `names` prove `f`, a property or a witness (`kind`)
about any provider of `hs`: it has to be proved of each of `types`, or, if there are none, of some
provider without a condition, as the check would not show one. A theorem counts if it states what `#property f of T` would. -/
meta def unprovedOf (names : NameSet) (f : Name) (hs : Array CHeader) (cmd : String)
    (types : Array (Ident × Name)) : TermElabM (Array MessageData) := do
  let env ← getEnv
  let provedOf (ref : Syntax) (type : Name) : TermElabM Bool := do
    let name := f ++ `holds ++ type
    unless names.contains name do return false
    let some info := env.find? name | return false
    let (_, want) ← holdsStatement (mkIdentFrom ref (`_root_ ++ f)) cmd (mkIdentFrom ref (`_root_ ++ type))
    return info.type == want
  let u := privateToUserName f
  if types.isEmpty then
    let of := (providerExt.getState env).filter (·.header == hs[0]!.name)
    let proved ← of.filterM fun p => provedOf .missing p.type
    -- A witness is a concrete case, which needs no condition.
    if cmd == "#witness" && !proved.isEmpty || proved.any (·.possible.isNone) then return #[]
    if let some (t, c) := proved.findSome? fun p => p.possible.map (p.type, ·) then
      return #[m!"`{u}` is proved of `{t}` only where `{c}` is true: say so, \
        `#check_api … of {t} where {c}`"]
    return #[m!"`{u}` is about any `{hs[0]!.name}`, and proved of none: it needs `{cmd} {u} of T`"]
  types.filterMapM fun (t, type) => do
    if let some h := hs.find? fun h => (provider? env h.name type).isNone then
      return some m!"`{u}` is about `{h.name}`, which `{t.getId}` does not provide"
    return if ← provedOf t type then none else
      some m!"`{u}` is not proved of `{t.getId}`: it needs `{cmd} {u} of {t.getId}`"

/-- The axioms `bad`, for an error. -/
meta def shownAxioms (bad : Array Name) : String :=
  ", ".intercalate <| bad.toList.map fun a =>
    if a == ``sorryAx then "`sorry`" else s!"`{privateToUserName a}`"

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
      m!"`{f}` depends on {shownAxioms bad}"
  let types ← if stx[2].isNone then pure #[] else liftTermElabM (checkedProviders stx[2])
  -- What makes each a provider is as much relied on, whether its module is listed or not.
  for (t, type) in types do
    for p in providerExt.getState env do
      if p.type == type then
        for n in [p.inst, p.inst ++ `possible] do
          if env.contains n then
            let bad := (← liftCoreM (collectAxioms n)).filter (!standardAxioms.contains ·)
            unless bad.isEmpty do
              problems := problems.push m!"what makes `{t.getId}` a `{p.header}` depends on {shownAxioms bad}"
  let mut anyRule := false
  for n in consts.qsort Name.lt do
    let f := privateToUserName n
    let isProp := isCFunction env n "prop_"
    if isProp || isCFunction env n "witness_" then
      let hs ← liftTermElabM (headersOfName n)
      unless hs.isEmpty do
        anyRule := anyRule || isProp
        -- A witness is one case, of one provider.
        problems := problems ++ (← liftTermElabM <| if isProp then
            unprovedOf names n hs "#property" types else unprovedOf names n hs "#witness" #[])
        continue
    if isProp && !names.contains (f ++ `holds) then
      problems := problems.push m!"`{f}` is a property without `#property {f}`"
    if isCFunction env n "witness_" && !names.contains (f ++ `holds) then
      problems := problems.push m!"`{f}` is a witness without `#witness {f}`"
  if !types.isEmpty && !anyRule then
    throwErrorAt stx[2] "these modules have no property about a header's struct, to be proved of a type"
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
