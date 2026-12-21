module

public meta import Lean.Elab.Command
public import CStyle.Struct
public meta import CStyle.CAst

/-!
# Headers for exported functions

`c_header% Net.Api` is the C header of the module `Net.Api`: the prototype of each function it
declares with `export`, in the order it declares them, after the types they use. Each type comes
after the types its own declaration needs, as C requires: a struct after the structs it holds. A
type C cannot declare, such as a `lean struct`, is an error naming the function that uses it.

`c_header% [f, g]` is the header of the exports `f` and `g`, in that order, from any module.

A type that the header of another API declares is that API's: the header includes the other API's
header, named by its module (`Net.Socket` is `"Net/Socket.h"`), instead of declaring the type
again. The other APIs are those whose spec modules the exports' modules import. A type of another
module that their headers do not declare, such as a model or a type of a module without exports,
is declared here inside `#ifndef CSTYLE_TYPE_<name>` (`CSTYLE_TAG_<tag>` for a type C names only
by its tag), named after its C name, as every header declaring it does, so that a file including
several of them declares it once.

The header also declares, as macros after the types, the constants (`const nh_status NH_OK = 0;`)
whose type is one it declares, from the modules of its exports and of those types, by value: a
caller compares what a function returns with them. A constant of a type the header does not
declare, or of no integer type, is not in it. A macro that would rename a name in the header, or
two constants with one name, are an error.
-/

public section

namespace CStyle

open Lean Elab Term Meta
open CStyle.CAst (Ty litText)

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
  /-- Each type's declaration, after the types it needs. -/
  decls : Array (Name × String) := #[]
  /-- A struct with C's layout is declared: the header holds only on the targets of that layout. -/
  layouts : Bool := false
  /-- A declaration uses `ssize_t`, which is POSIX's, in `<sys/types.h>`. -/
  sysTypes : Bool := false
  /-- The modules whose types are declared here, when types of other APIs are theirs: empty to
  declare every type. -/
  own : Array Name := #[]
  /-- The other APIs whose headers this one may include, by spec module, with the types each of
  those headers declares itself (see `apiOwners`), once a type needs them. -/
  owners : Option (Array (Name × NameSet)) := none
  /-- The other APIs whose headers declare types used here, by module. -/
  apis : Array Name := #[]
  /-- The types those headers declare. -/
  foreign : NameSet := {}

/-- Whether the module `m` declares exports: it is an API's. -/
meta def hasExports (env : Environment) (m : Name) : Bool :=
  match env.getModuleIdx? m with
  | some idx => env.header.moduleData[idx.toNat]!.constNames.any (· matches .str _ "cExport")
  | none => false

/-- The path of the header of the API whose spec is the module `m`: `Net.Socket` is
`Net/Socket.h`. -/
meta def apiHeaderPath (m : Name) : String :=
  "/".intercalate (m.components.map (·.toString (escape := false))) ++ ".h"

/-- The exports of the module `m`, in the order it declares them. -/
meta def moduleExports (ref : Syntax) (m : Name) : TermElabM (Array Name) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? m | throwErrorAt ref "`{m}` is not an imported module"
  let fs := env.header.moduleData[idx.toNat]!.constNames.filterMap fun
    | .str f "cExport" => some f
    | _ => none
  let keyed := fs.map fun f => (((stringDecl? env (f ++ `cExportOrder)).bind String.toNat?).getD 0, f)
  return (keyed.qsort fun (k, f) (k', f') => k < k' || (k == k' && f.lt f')).map (·.2)

/-- The modules that the modules `ms` import, directly or not. -/
meta def importsOf (env : Environment) (ms : Array Name) : NameSet := Id.run do
  let direct (m : Name) : Array Name :=
    if m == env.mainModule then env.header.imports.map (·.module)
    else match env.getModuleIdx? m with
      | some idx => env.header.moduleData[idx.toNat]!.imports.map (·.module)
      | none => #[]
  let mut seen : NameSet := {}
  let mut todo := ms.flatMap direct
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    unless seen.contains m do
      seen := seen.insert m
      todo := todo ++ direct m
  return seen

/-- The declaration `decl` of the type `n`, made only once in a file however often it appears:
inside `#ifndef`, with a guard named after what C names the type, which is unique in a C program.
A tag, `struct n`, and an ordinary identifier, a typedef name, are separate in C, so they have
separate guards: `CSTYLE_TAG_n` for a type C names only by its tag, `CSTYLE_TYPE_n` otherwise. -/
meta def typeGuarded (env : Environment) (n : Name) (decl : String) : String :=
  let c := match privateToUserName n with
    | .str _ s => s
    | m => m.toString (escape := false)
  let spellings := ((stringDecl? env (n ++ `cSpelling)).getD "typedef").splitOn ","
  let guard := (if spellings.contains "typedef" then "CSTYLE_TYPE_" else "CSTYLE_TAG_") ++ c
  s!"#ifndef {guard}\n#define {guard}\n{decl}\n#endif"

mutual
/-- Declares the type `n`, which `user` uses, after the types it uses. -/
meta partial def declareType (user n : Name) : StateT HeaderState TermElabM Unit := do
  if n == ``ssize_t then
    modify fun s => { s with sysTypes := true }
    return
  if (← get).seen.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  let env ← getEnv
  -- Another API's only if its header declares it: not a type of its spec its prototypes do not
  -- use, such as its model, and possibly one declared in a module without exports. A type of the
  -- header's own modules is in no header they import.
  let own := (← get).own
  let home := (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!) |>.getD env.mainModule
  if !own.isEmpty && !own.contains home then
    let owners ← match (← get).owners with
      | some os => pure os
      | none => do
        let os ← apiOwners own
        modify fun s => { s with owners := some os }
        pure os
    if let some (m, _) := owners.find? (·.2.contains n) then
      modify fun s => { s with apis := if s.apis.contains m then s.apis else s.apis.push m,
                               foreign := s.foreign.insert n }
      return
  if let some decl := stringDecl? env (n ++ `cTypeDecl) then
    for u in usesOf env (n ++ `cTypeUses) do declareType n u
    let decl := decl.trimAscii.toString
    -- A type of another module that no included header declares, such as a model or a type of a
    -- module without exports, may be declared by other headers too, which one file can include
    -- together: each declaration is guarded, by the type's name, so that the first one counts.
    let decl := if !own.isEmpty && !own.contains home then typeGuarded env n decl else decl
    modify fun s => { s with decls := s.decls.push (n, decl),
                             layouts := s.layouts || (getLayout? env n).isSome }
    return
  -- `struct Tag`, declared with the typedef `Name`, is `Name` (or the other way round): the
  -- declaration is that of `Name`.
  if let some (.defnInfo d) := env.find? n then
    if let .const m _ := d.value.consumeMData then
      return ← declareType user m
  throwError "`{user}` uses `{n}`, which has no C declaration for a header: a header can declare \
    structs with C's layout, enums, typedefs and incomplete structs"

/-- The APIs whose headers a header of the modules `own` may include: the modules with exports
that `own` imports, imported ones first, each with the types its header declares itself rather
than including from another. A module whose header cannot be made, for whatever error, declares
none: the header then declares those types itself, guarded as any type of another module is
(`typeGuarded`), so that a declaration in another header the same file includes does not clash. -/
meta partial def apiOwners (own : Array Name) : TermElabM (Array (Name × NameSet)) := do
  let env ← getEnv
  let imported := importsOf env own
  let apis := env.header.moduleNames.filter fun m =>
    imported.contains m && !own.contains m && hasExports env m
  apis.filterMapM fun m => do
    try
      let fs ← moduleExports .missing m
      let ((), st) ← (fs.forM fun f => do
        for u in usesOf env (f ++ `cExportUses) do declareType f u).run { own := #[m] }
      return some (m, st.seen.toList.foldl (init := {}) fun ts n =>
        if st.foreign.contains n then ts else ts.insert n)
    catch _ => return none
end

/-- The words C or its standard headers reserve, which the core lets a name be: keywords, and the
types and macros of the headers a header or printed file includes, the kernel's among them. -/
meta def reservedWords : List String :=
  ["auto", "register", "volatile", "restrict", "inline", "goto", "asm", "typeof", "signed",
   "unsigned", "short", "long", "int", "char", "float", "double", "void", "extern", "static",
   "const", "sizeof", "typedef", "struct", "union", "enum", "switch", "case", "default", "if",
   "else", "while", "do", "for", "return", "break", "continue", "bool", "true", "false", "NULL",
   "current", "linux", "unix", "alignas", "alignof", "constexpr", "nullptr", "static_assert",
   "thread_local",
   "int8_t", "int16_t", "int32_t", "int64_t", "uint8_t", "uint16_t", "uint32_t", "uint64_t",
   "size_t", "ssize_t", "intptr_t", "uintptr_t", "ptrdiff_t", "INT8_MIN", "INT16_MIN", "INT32_MIN",
   "INT64_MIN", "INT8_MAX", "INT16_MAX", "INT32_MAX", "INT64_MAX", "UINT8_MAX", "UINT16_MAX",
   "UINT32_MAX", "UINT64_MAX", "SIZE_MAX", "SSIZE_MAX", "INTPTR_MIN", "INTPTR_MAX", "UINTPTR_MAX",
   "PTRDIFF_MIN", "PTRDIFF_MAX", "offsetof", "u8", "u16", "u32", "u64", "s8", "s16", "s32", "s64"]

/-- The Lean scalar type `n` as a C type. -/
meta def tyOfName? : Name → Option Ty
  | ``Bool => some .bool
  | ``UInt8 => some .u8 | ``UInt16 => some .u16 | ``UInt32 => some .u32 | ``UInt64 => some .u64
  | ``Int8 => some .i8 | ``Int16 => some .i16 | ``Int32 => some .i32 | ``Int64 => some .i64
  | ``USize => some .size | ``ISize => some .ssize
  | _ => none

/-- The Lean type `t` as a C type, unless it has none here. -/
meta def tyOfLean? (t : Expr) : TermElabM (Option Ty) := do
  return (← Meta.whnfR t).constName?.bind tyOfName?

/-- The constant of the Lean definition `n`, of type `t`. -/
meta def constValue? (n : Name) (t : Ty) : TermElabM (Option Int) := do
  let env ← getEnv
  let whnf (e : Expr) : Option Expr := (Kernel.whnf env {} e).toOption
  let nat? (e : Expr) : Option Nat := do
    match ← whnf e with
    | .lit (.natVal v) => some v
    | .const ``Nat.zero _ => some 0
    | _ => none
  let c := Lean.mkConst n
  let toNat (f : Name) := (nat? (mkApp (Lean.mkConst f) c)).map fun (v : Nat) => (v : Int)
  let toInt (f : Name) : Option Int := do
    match ← whnf (mkApp (Lean.mkConst f) c) with
    | .app (.const ``Int.ofNat _) v => return ((← nat? v : Nat) : Int)
    | .app (.const ``Int.negSucc _) v => return -((← nat? v : Nat) : Int) - 1
    | _ => none
  return match t with
    | .bool => match whnf c with
      | some (.const ``Bool.true _) => some 1
      | some (.const ``Bool.false _) => some 0
      | _ => none
    | .u8 => toNat ``UInt8.toNat | .u16 => toNat ``UInt16.toNat
    | .u32 => toNat ``UInt32.toNat | .u64 => toNat ``UInt64.toNat
    | .i8 => toInt ``Int8.toInt | .i16 => toInt ``Int16.toInt
    | .i32 => toInt ``Int32.toInt | .i64 => toInt ``Int64.toInt
    | _ => none

/-- The constant `v` of type `t` as a macro's body: in parentheses unless it is one token. -/
meta def constMacroText (t : Ty) (v : Int) : String :=
  let text := (litText t v false).1
  if text.startsWith "-" || text.startsWith "(" then s!"({text})" else text

/-- The constants a header declares, with their C names and values: those of the types it
declares, from the modules of the exports `fs` and of those types. Two of them with one C name are
an error. -/
meta def headerConsts (fs : Array Name) :
    StateT HeaderState TermElabM (Array (Name × String × String)) := do
  let env ← getEnv
  let mods := (fs ++ (← get).seen.toArray).foldl (init := #[]) fun ms f =>
    let m := (env.getModuleIdxFor? f).map (env.header.moduleNames[·.toNat]!) |>.getD env.mainModule
    if ms.contains m then ms else ms.push m
  let mut out := #[]
  for m in mods do
    let names := if m == env.mainModule then env.constants.map₂.toList.map (·.1) |>.toArray
      else (env.getModuleIdx? m).map (env.header.moduleData[·.toNat]!.constNames) |>.getD #[]
    let cs := names.filterMap fun | .str x "cConst" => some x | _ => none
    for x in cs do
      let some ty := (← getConstInfo x).type.consumeMData.constName? | continue
      unless (← get).seen.contains ty && !(← get).foreign.contains ty do continue
      let some t ← tyOfLean? (Lean.mkConst ty) | continue
      let some v ← constValue? x t | continue
      out := out.push (v, x, t)
  -- By value: an imported module's declarations have no positions to order them by.
  let sorted := out.qsort fun (v, x, _) (v', x', _) => v < v' || (v == v' && x.lt x')
  for (_, x, _) in sorted do
    if let some (_, y, _) := sorted.find? fun (_, y, _) => y != x && y.getString! == x.getString! then
      throwError "the header declares the constants `{x}` and `{y}` as the macro \
        `{x.getString!}`: rename one"
  return sorted.map fun (v, x, t) => (x, x.getString!, constMacroText t v)

/-- The identifiers in the C text `s`, outside string literals and `//` comments. Words in a `/* */`
comment or a character literal count too: a name found there is refused needlessly, never missed. -/
meta def cIdents (s : String) : Std.HashSet String := Id.run do
  let mut out := {}
  let mut cur := ""
  let mut str := false
  let mut comment := false
  let mut prev := ' '
  for ch in s.toList do
    if comment then
      if ch == '\n' then comment := false
    else if str then
      if ch == '"' && prev != '\\' then str := false
    else if ch.isAlphanum || ch == '_' then
      cur := cur.push ch
    else
      unless cur.isEmpty do out := out.insert cur; cur := ""
      if ch == '"' then str := true
      else if ch == '/' && prev == '/' then comment := true
    prev := ch
  return if cur.isEmpty then out else out.insert cur

/-- Checks that no macro of the header's constants `consts` renames a word of C or its headers, or
a name in the declaration of a type it declares (`decls`) or in the prototype of an export
(`protos`): a parameter, a member, a type, an enumerator or a function. -/
meta def checkConstNames (consts : Array (Name × String × String)) (decls : Array (Name × String))
    (protos : Array (Name × String)) : TermElabM Unit := do
  for (x, c, _) in consts do
    if reservedWords.contains c then
      throwError "the constant `{x}` would be the macro `{c}` in the header, a word of C or its \
        headers: rename it"
  for (n, text, what) in decls.map (fun (n, d) => (n, d, "the declaration of")) ++
      protos.map (fun (f, p) => (f, p, "the prototype of")) do
    let ids := cIdents text
    for (x, c, _) in consts do
      if ids.contains c then
        throwError "the constant `{x}` is the macro `{c}` in the header, which would rename `{c}` \
          in {what} `{n}`: rename one"

/-- The standard headers of the types a header or printed file uses, which a kernel module has
under other names: `linux/types.h` declares `ssize_t` too. A freestanding compiler has
`<stdbool.h>`, `<stddef.h>` and `<stdint.h>` of its own, but `ssize_t` is POSIX's, in a libc's
`<sys/types.h>`: with `sysTypes`, a freestanding build stops with an error saying so.

After them, an assertion that the target is LP64: the core's `long`, `size_t` and pointers are 64
bits, and the printer spells sizes with `ul`, so a 32-bit build would compile to something else. -/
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
_Static_assert(sizeof(long) == 8 && sizeof(size_t) == 8 && sizeof(void *) == 8,
  \"CStyle's C is for LP64 targets: long, size_t and pointers of 64 bits\");
"

/-- The modules declaring `fs`. -/
meta def modulesOf (env : Environment) (fs : Array Name) : Array Name :=
  fs.foldl (init := #[]) fun ms f =>
    let m := (env.getModuleIdxFor? f).map (env.header.moduleNames[·.toNat]!) |>.getD env.mainModule
    if ms.contains m then ms else ms.push m

/-- The `#include`s of other APIs' headers. -/
meta def apiIncludes (apis : Array Name) : String :=
  String.join (apis.toList.map fun m => s!"#include \"{apiHeaderPath m}\"\n")

/-- The header holding the prototypes of the exports `fs`, after the types they use. With
`apis`, the types of other APIs are theirs: the header includes their headers. -/
meta def cHeaderOf (fs : Array Name) (apis := true) : TermElabM String := do
  let env ← getEnv
  let own := if apis then modulesOf env fs else #[]
  let ((protos, consts), st) ← (do
    let protos ← fs.mapM fun f => do
      for u in usesOf env (f ++ `cExportUses) do declareType f u
      return (stringDecl? env (f ++ `cExport)).getD ""
    return (protos, ← headerConsts fs)).run { own }
  checkConstNames consts st.decls (fs.zip protos)
  let defines := if consts.isEmpty then [] else
    ["\n".intercalate (consts.toList.map fun (_, c, v) => s!"#define {c} {v}")]
  let body := "\n\n".intercalate (st.decls.toList.map (·.2) ++ defines ++ ["\n".intercalate protos.toList])
  let layout := if st.layouts then "
// The structs have the layouts of the System V ABI on little-endian targets, which Clang and GCC
// use on Linux and macOS for x86-64 and ARM64.
#if defined(_WIN32) || !defined(__BYTE_ORDER__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error \"CStyle structs have the System V layout of little-endian targets\"
#endif
" else ""
  return s!"// Generated by CStyle from Lean declarations. Do not edit.
#pragma once

{cIncludes st.sysTypes}{if st.apis.isEmpty then "" else "\n" ++ apiIncludes st.apis}{layout}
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
