module

public meta import Lean.Elab.Command
public import CStyle.Property
public meta import CStyle.Property
public meta import CStyle.Implements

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
property about any provider of a header is proved of `T`, for the values where `c` is true. -/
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

/-- A type after `of`: the condition it is given there, if any. A type can be there twice, for headers
that it provides with two conditions. -/
structure Claimed where
  ref : Ident
  type : Name
  said : Option (Ident × Name)

/-- The types that a `#check_api` names after `of`. -/
meta def claimedTypes (stx : Syntax) : TermElabM (Array Claimed) := do
  let env ← getEnv
  stx[1].getSepArgs.mapM fun s => do
    let ref : Ident := ⟨s[0]⟩
    let (_, type) ← providerType ref
    unless (providerExt.getState env).any (·.type == type) do
      throwErrorAt ref "`{ref.getId}` provides no header"
    let said ← (optional? s[1]).mapM fun _ => do
      let c : Ident := ⟨s[1][1]⟩
      return (c, ← realizeGlobalConstNoOverloadWithInfo c)
    return { ref, type, said }

/-- What `#property f of T` or `#witness f of T` states for the type `type`, and whether the modules
declaring `names` prove just that. -/
meta def provedOf (names : NameSet) (f : Name) (cmd : String) (ref : Ident) (type : Name) :
    TermElabM (Holds × Bool) := do
  let want ← holdsStatementOf f (mkIdentFrom ref (`_root_ ++ f)) cmd (some (ref, type))
  let some info := (← getEnv).find? want.name | return (want, false)
  return (want, names.contains want.name && info.type == want.statement)

/-- What is wrong with how the modules declaring `names` prove `f`, a property or a witness (`cmd`)
about any provider of `hs`, if nothing says of which type: some provider has to have it, and by a
theorem that assumes no condition, as the check would not show it. -/
meta def unprovedOfAny (names : NameSet) (f : Name) (hs : Array CHeader) (cmd : String) :
    TermElabM (Option MessageData) := do
  let env ← getEnv
  let u := privateToUserName f
  let mut under? : Option (Name × Name) := none
  for p in providerExt.getState env do
    if p.header != hs[0]!.name || hs.any fun h => (provider? env h.name p.type).isNone then continue
    let (want, proved) ← provedOf names f cmd (mkIdent p.type) p.type
    if proved then
      let some c := want.assumed | return none
      under? := some (p.type, c)
  if let some (t, c) := under? then
    return m!"`{u}` is proved of `{t}` only where `{c}` is true: say so, `#check_api … of {t} where {c}`"
  return m!"`{u}` is about any `{hs[0]!.name}`, and proved of none: it needs `{cmd} {u} of T`"

/-- What is wrong with how the modules declaring `names` prove the property `f`, about any provider of
`hs`, of the type `t`, and the condition that its theorem has to assume. -/
meta def unprovedOf (names : NameSet) (f : Name) (hs : Array CHeader) (t : Claimed) :
    TermElabM (Option MessageData × Option Name) := do
  let env ← getEnv
  let u := privateToUserName f
  if let some h := hs.find? fun h => (provider? env h.name t.type).isNone then
    return (m!"`{u}` is about `{h.name}`, which `{t.ref.getId}` does not provide", none)
  let (want, proved) ← provedOf names f "#property" t.ref t.type
  return (if proved then none else
    some m!"`{u}` is not proved of `{t.ref.getId}`: it needs `#property {u} of {t.ref.getId}`", want.assumed)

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
  let all : NameSet := consts.foldl (·.insert ·) {}
  let types ← if stx[2].isNone then pure #[] else liftTermElabM (claimedTypes stx[2])
  -- What makes each a provider is as much relied on, whether its module is listed or not.
  for t in types do
    for p in providerExt.getState env do
      if p.type == t.type then
        for n in [p.inst, p.inst ++ `possible] do
          if env.contains n then
            let bad := (← liftCoreM (collectAxioms n)).filter (!standardAxioms.contains ·)
            unless bad.isEmpty do
              problems := problems.push m!"what makes `{t.ref.getId}` a `{p.header}` depends on {shownAxioms bad}"
  let mut anyRule := false
  -- The conditions that the rules' theorems assume, each with the type it is about.
  let mut assumed : Array (Name × Name) := #[]
  for n in consts.qsort Name.lt do
    let f := privateToUserName n
    let isProp := isCFunction env n "prop_"
    if isProp || isCFunction env n "witness_" then
      let hs ← liftTermElabM (headersOfName n)
      unless hs.isEmpty do
        anyRule := anyRule || isProp
        -- A witness is one case, of one provider.
        if types.isEmpty || !isProp then
          if let some m ← liftTermElabM <|
              unprovedOfAny all n hs (if isProp then "#property" else "#witness") then
            problems := problems.push m
          continue
        for t in types, i in [0:types.size] do
          if (types.extract 0 i).any (·.type == t.type) then continue
          let (wrong?, c?) ← liftTermElabM (unprovedOf all n hs t)
          if let some m := wrong? then problems := problems.push m
          if let some c := c? then
            unless assumed.contains (t.type, c) do assumed := assumed.push (t.type, c)
        continue
    if isProp || isCFunction env n "witness_" then
      let (kind, cmd) := if isProp then ("property", "#property") else ("witness", "#witness")
      if !all.contains (n ++ `holds) then
        problems := problems.push m!"`{f}` is a {kind} without `{cmd} {f}`"
      else if (← liftTermElabM (provedPlain? n)) != some true then
        problems := problems.push m!"`{f}.holds` does not state what `{cmd} {f}` does"
  if !types.isEmpty && !anyRule then
    throwErrorAt stx[2] "these modules have no property about a header's struct, to be proved of a type"
  -- The check says every condition that a theorem assumes, and no other.
  for (type, c) in assumed do
    unless types.any fun t => t.type == type && (t.said.map (·.2)) == some c do
      let some t := types.find? (·.type == type) | continue
      throwErrorAt t.ref "the rules of `{t.ref.getId}` are proved only of values where `{c}` is true: \
        say so, `{t.ref.getId} where {c}`"
  for t in types do
    if let some (c, n) := t.said then
      unless assumed.contains (t.type, n) do
        throwErrorAt c "no rule here is about values of `{t.ref.getId}` where `{c.getId}` is true: leave out \
          `where {c.getId}`"
  -- `implements f` declares `f.impl.cGlue`, C's `f` calling the implementation.
  if consts.any (· matches .str (.str _ "impl") "cGlue") then
    let exports := consts.filterMap fun
      | .str f "cExport" => some f
      | _ => none
    let refined := refinementsProved env
    for n in exports.qsort Name.lt do
      let f := privateToUserName n
      if !names.contains (f ++ `refines) then
        problems := problems.push m!"`{f}` is an export without `refines {f}`"
      -- The record is made by `refines`, of a theorem that depends on the standard axioms alone: one
      -- that does not is a problem already.
      else if !(refined.any fun r => r.fn == n && !r.initially) &&
          !(axioms.any fun (a, _) => privateToUserName a == f ++ `refines) then
        problems := problems.push m!"`{f}.refines` was not proved by `refines {f}`"
  unless problems.isEmpty do
    throwError m!"the API's checks fail:{indentD (MessageData.joinSep problems.toList "\n")}"

end CStyle

end
