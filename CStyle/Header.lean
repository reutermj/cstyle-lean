module

public meta import Lean.Elab.Command
public import CStyle.Struct

/-!
# Headers for exported functions

`c_header% Net.Api` is the C header of the module `Net.Api`: the prototype of each function it
declares with `export`, in the order it declares them, after the types they use. Each type comes
after the types its own declaration needs, as C requires: a struct after the structs it holds. A
type C cannot declare, such as a `lean struct`, is an error naming the function that uses it.

`c_header% [f, g]` is the header of the exports `f` and `g`, in that order, from any module.
-/

public section

namespace CStyle

open Lean Elab Term Meta

namespace ApiRule
/-- `c_header% M`: the C header of the module `M`'s exports. `c_header% [f, g]`: the header of the
exports `f` and `g`. -/
scoped syntax (name := cHeaderTerm) (priority := high)
  "c_header%" (ident <|> ("[" ident,* "]")) : term
end ApiRule
namespace Ext.Api
attribute [scoped term_parser high] ApiRule.cHeaderTerm
end Ext.Api

/-- `c_header%` where `CStyle.Ext.Api` is not open. -/
syntax (name := cHeaderClosed) "c_header%" (ident <|> ("[" ident,* "]")) : term

@[term_elab cHeaderClosed] meta def elabCHeaderClosed : TermElab := fun stx _ =>
  throwErrorAt stx[0] "`c_header%` is the API pattern's, which needs `open CStyle.Ext.Api`"

/-- The string the declaration `n` is defined as. -/
meta def stringDecl? (env : Environment) (n : Name) : Option String := do
  let .defnInfo d ← env.find? n | none
  let .lit (.strVal s) := d.value.consumeMData | none
  return s

/-- The names in a list written by `usesText`. -/
meta def usesOf (env : Environment) (n : Name) : List Name :=
  ((stringDecl? env n).getD "").splitOn "," |>.filter (!·.isEmpty) |>.map String.toName

structure HeaderState where
  seen : NameSet := {}
  decls : Array String := #[]
  /-- A struct with C's layout is declared: the header holds only on the targets of that layout. -/
  layouts : Bool := false
  /-- A declaration uses `ssize_t`, which is POSIX's, in `<sys/types.h>`. -/
  sysTypes : Bool := false

/-- Declares the type `n`, which `user` uses, after the types it uses. -/
meta partial def declareType (user n : Name) : StateT HeaderState TermElabM Unit := do
  if n == ``ssize_t then
    modify fun s => { s with sysTypes := true }
    return
  if (← get).seen.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  let env ← getEnv
  if let some decl := stringDecl? env (n ++ `cTypeDecl) then
    for u in usesOf env (n ++ `cTypeUses) do declareType n u
    modify fun s => { s with decls := s.decls.push decl.trimAscii.toString,
                             layouts := s.layouts || (getLayout? env n).isSome }
    return
  -- `struct Tag`, declared with the typedef `Name`, is `Name` (or the other way round): the
  -- declaration is that of `Name`.
  if let some (.defnInfo d) := env.find? n then
    if let .const m _ := d.value.consumeMData then
      return ← declareType user m
  throwError "`{user}` uses `{n}`, which has no C declaration for a header: a header can declare \
    structs with C's layout, enums, typedefs and incomplete structs"

/-- The exports of the module `m`, in the order it declares them. -/
meta def moduleExports (ref : Syntax) (m : Name) : TermElabM (Array Name) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? m | throwErrorAt ref "`{m}` is not an imported module"
  let fs := env.header.moduleData[idx.toNat]!.constNames.filterMap fun
    | .str f "cExport" => some f
    | _ => none
  -- Sorted by where they are declared: a module records its constants in no particular order.
  let keyed ← fs.mapM fun f => do
    let pos := (← findDeclarationRanges? f).map (·.range.pos)
    return ((pos.map (·.line)).getD 0, (pos.map (·.column)).getD 0, f)
  return (keyed.qsort fun (l, c, f) (l', c', f') =>
    l < l' || (l == l' && (c < c' || (c == c' && f.lt f')))).map (·.2.2)

/-- The standard headers of the types a header or printed file uses, which a kernel module has
under other names: `linux/types.h` declares `ssize_t` too. A freestanding compiler has
`<stdbool.h>`, `<stddef.h>` and `<stdint.h>` of its own, but `ssize_t` is POSIX's, in a libc's
`<sys/types.h>`: with `sysTypes`, a freestanding build stops with an error saying so. -/
meta def cIncludes (sysTypes : Bool := false) : String :=
  let sysTypes := if sysTypes then "#if __STDC_HOSTED__
#include <sys/types.h>
#else
#error \"ssize_t is POSIX's, from <sys/types.h>, which a freestanding target does not have\"
#endif
" else ""
  s!"#ifdef __KERNEL__
#include <linux/types.h>
#else
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
{sysTypes}#endif
"

/-- The header holding the prototypes of the exports `fs`, after the types they use. -/
meta def cHeaderOf (fs : Array Name) : TermElabM String := do
  let env ← getEnv
  let (protos, st) ← (fs.mapM fun f => do
    for u in usesOf env (f ++ `cExportUses) do declareType f u
    return (stringDecl? env (f ++ `cExport)).getD "").run {}
  let body := "\n\n".intercalate (st.decls.toList ++ ["\n".intercalate protos.toList])
  let layout := if st.layouts then "
// The structs have the layouts of the System V ABI on little-endian targets, which Clang and GCC
// use on Linux and macOS for x86-64 and ARM64.
#if defined(_WIN32) || !defined(__BYTE_ORDER__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error \"CStyle structs have the System V layout of little-endian targets\"
#endif
" else ""
  return s!"// Generated by CStyle from Lean declarations. Do not edit.
#pragma once

{cIncludes st.sysTypes}{layout}
{body}
"

@[term_elab CStyle.ApiRule.cHeaderTerm] meta def elabCHeader : TermElab := fun stx _ => do
  let arg := stx[1]
  let fs ← if arg.isIdent then moduleExports arg arg.getId
    else arg[1].getSepArgs.mapM fun f => do
      let n ← realizeGlobalConstNoOverloadWithInfo f
      unless (← getEnv).contains (n ++ `cExport) do throwErrorAt f "`{n}` is not an `export`"
      return n
  return mkStrLit (← cHeaderOf fs)

end CStyle

end
