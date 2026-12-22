module

public meta import Lean.Elab.Command
public meta import Lean.Compiler.NameMangling
public import CStyle.Syntax
public meta import CStyle.Header

/-!
Implementations: `implements T f(params) { ... }` is the code C runs for the exported function
`f`, whose declaration, `export T f<M *m>(params) { ... }`, is its spec. The implementation has the
export's C prototype and no model parameters: it keeps its state in static variables and calls the
real platform.

It is the Lean function `f.impl`, so `f` remains the spec. A call in it of an `extern` without its
model argument, `g(x)`, is the platform's real function. In Lean, which has only the `extern`'s
model to go by, it is the model: `f.impl` takes the `extern`'s model parameters first, as hidden
ones, and passes them to `g`, so proofs read the implementation's platform calls as their models.
The compiled code calls C's `g` instead, through `f.impl.g`, whose Lean definition is `g` and
whose compiled code (`implemented_by`) is the C call. The hidden model parameters do not exist in
C: the compiled code passes them `default`, and the real calls leave them as they are.

A call of another export with an implementation, `h(x)`, is that implementation, `h.impl`, as C
would call it; a call of `f` itself is `f.impl`.

C calls the implementation through `f`, a C function generated with the export's prototype
(`f.impl.cGlue`, collected by `c_glue%`). It keeps the static variables between calls, each in an
`IO.Ref` the module initializes to the variable's initial value, and passes and writes back the
arguments. Only what C and Lean both represent crosses: scalars, handles (pointers to incomplete
structs), structs with C's layout, as copies of their bytes, and pointers to them for the function
to write through.
-/

public section

namespace CStyle

open Lean Elab Command

-- `s[i]` on `Syntax` leaves the goal `True`; close it before `get_elem_tactic`'s slower rules
-- (see `CStyle/Syntax.lean`).
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| exact True.intro)

/-- `cstyle_implements% d sig`: the function `d`, with the C prototype `sig`, implementing the
export of its name. -/
syntax (name := cImplements) "cstyle_implements%" cdecl str : command

/-- The string `f.suffix` records, if CStyle made one. -/
meta def recordOf? (f : Syntax) (suffix : Name) : Term.TermElabM (Option String) := do
  let some (.defnInfo d) ← cDecl? f suffix | return none
  let .lit (.strVal s) := d.value.consumeMData | return none
  return some s

/-- The parameters of the C declaration `text` without its `void`: those of `T f(params);`, or
the model parameters `params` alone. -/
meta def parseParams (text : String) : CommandElabM (Array Syntax) := do
  match Parser.runParserCategory (← getEnv) `cdecl text with
  | .ok stx =>
    let ps := (normalizeNames stx)[6].getSepArgs
    return ps.filter (!isVoidParam ·)
  | .error e => throwError "cannot read the C declaration `{text}`: {e}"

/-- The model parameters `text` records (`f.cModel`), as parameters. -/
meta def parseModel (text : String) : CommandElabM (Array Syntax) :=
  if text.isEmpty then pure #[] else parseParams s!"void cstyle_model({text});"

/-- The name of a parameter. -/
meta def paramName (p : Syntax) : Name := if p[3].getNumArgs == 0 then .anonymous else p[3][0].getId

/-! ### Crossing between C and Lean -/

/-- A type as C and as Lean's compiled code have it, and how Lean boxes it: a scalar, a handle, or
a struct with C's layout. -/
structure CScalar where
  /-- The C type, `int32_t`. -/
  c : String
  /-- The type Lean's compiled code uses for it, `uint32_t`. -/
  abi : String
  /-- The function boxing it, none for an object. -/
  box : String
  unbox : String
  /-- A struct with C's layout: its name and `sizeof`. -/
  struct? : Option (Name × Nat) := none

/-- The scalar the Lean type `t` is, if it is one. -/
meta def scalarOf? (t : Expr) : MetaM (Option CScalar) := do
  let t ← Meta.whnfR t
  let small (c abi : String) : CScalar := ⟨c, abi, "lean_box", "lean_unbox", none⟩
  return match t.constName? with
  | some ``UInt8 => small "uint8_t" "uint8_t"
  | some ``UInt16 => small "uint16_t" "uint16_t"
  | some ``UInt32 => some ⟨"uint32_t", "uint32_t", "lean_box_uint32", "lean_unbox_uint32", none⟩
  | some ``UInt64 => some ⟨"uint64_t", "uint64_t", "lean_box_uint64", "lean_unbox_uint64", none⟩
  | some ``Int8 => small "int8_t" "uint8_t"
  | some ``Int16 => small "int16_t" "uint16_t"
  | some ``Int32 => some ⟨"int32_t", "uint32_t", "lean_box_uint32", "lean_unbox_uint32", none⟩
  | some ``Int64 => some ⟨"int64_t", "uint64_t", "lean_box_uint64", "lean_unbox_uint64", none⟩
  | some ``Bool => small "bool" "uint8_t"
  | some ``USize => some ⟨"size_t", "size_t", "lean_box_usize", "lean_unbox_usize", none⟩
  | some ``Float => some ⟨"double", "double", "lean_box_float", "lean_unbox_float", none⟩
  | some ``Float32 => some ⟨"float", "float", "lean_box_float32", "lean_unbox_float32", none⟩
  | _ => none

/-- A handle, `T *` for an incomplete struct `T`, is its identity, a `uintptr_t`. -/
meta def handleScalar : CScalar :=
  ⟨"void *", "uint64_t", "lean_box_uint64", "lean_unbox_uint64", none⟩

meta def crossesAsHandle (t : Expr) : MetaM Bool := do
  let cls := mkApp (mkConst ``CHandle) t
  return (← Meta.trySynthInstance cls) matches .some _

/-- The struct with C's layout the Lean type `t` is, if it is one. It crosses as its raw storage
(see `CStyle.Struct`): its bytes in a `uint8_t`..`uint64_t` up to 8 bytes, in a constructor object
of words up to `8 * maxWords`, and in a `ByteArray` past that, whether Lean holds the struct as that
storage or as a structure of its members. C copies the struct's bytes into and out of the storage;
Lean converts it with the struct's `CCast`s, the one from storage clearing padding and making
members canonical, so C's padding never reaches Lean. -/
meta def structOf? (ref : Syntax) (t : Expr) : TermElabM (Option CScalar) := do
  let env ← getEnv
  let some n := (← Meta.whnfR t).constName? | return none
  let some target := layoutTarget? env n | return none
  let some l := getLayout? env target | return none
  -- An unboxing compiler keeps words and structures of members as values, whose ABI this does
  -- not follow.
  if isAttribute env `unboxed_struct && (l.isTyped || 8 < l.size) then
    throwErrorAt ref "`{l.cType}` cannot cross between C and Lean under a compiler that unboxes \
      structs"
  let abi := if l.size ≤ 8 then s!"uint{capacityOf l.size}_t" else "lean_object *"
  let (box, unbox) := if l.size ≤ 2 then ("lean_box", "lean_unbox")
    else if l.size ≤ 4 then ("lean_box_uint32", "lean_unbox_uint32")
    else if l.size ≤ 8 then ("lean_box_uint64", "lean_unbox_uint64")
    else ("", "")
  return some ⟨l.cType, abi, box, unbox, some (target, l.size)⟩

/-- How a C parameter crosses into Lean. -/
inductive Crossing where
  /-- `T x`, a scalar or struct, or `T *x` for a handle `T *`: passed as it is. -/
  | value (s : CScalar)
  /-- `T *x`, written through when the function changes `*x`: Lean takes `*x` and returns its
  new value. A handle's is `T **x`. -/
  | through (s : CScalar)

meta instance : Inhabited Crossing := ⟨.value ⟨"", "", "", "", none⟩⟩

meta def Crossing.scalar : Crossing → CScalar
  | .value s | .through s => s

/-- C's declaration of `x` of type `ty`: `int32_t x`, `void *x`. -/
meta def cVarDecl (ty x : String) : String :=
  if ty.endsWith "*" then ty ++ x else ty ++ " " ++ x

/-- C's parameter list of `ps`: `(void)` for none. -/
meta def cParamList (ps : Array String) : String :=
  s!"({if ps.isEmpty then "void" else ", ".intercalate ps.toList})"

/-- C's declaration of `x`, a value of `s`. -/
meta def CScalar.decl (s : CScalar) (x : String) : String := cVarDecl s.c x

/-- Whether Lean's compiled code has a value of `s` as an object. -/
meta def CScalar.isObject (s : CScalar) : Bool := s.box.isEmpty

/-- `e`, a value of `s` as Lean's compiled code has it, boxed. -/
meta def CScalar.boxed (s : CScalar) (e : String) : String :=
  if s.isObject then e else s!"{s.box}({e})"

/-- `e`, a boxed value of `s`, as Lean's compiled code has it. -/
meta def CScalar.unboxed (s : CScalar) (e : String) : String :=
  if s.isObject then e else s!"{s.unbox}({e})"

/-- Where the bytes of the object `e`, a struct's raw storage of `size` bytes, are. -/
meta def storageBytes (size : Nat) (e : String) : String :=
  if size ≤ 8 * maxWords then s!"lean_ctor_scalar_cptr({e})" else s!"lean_sarray_cptr({e})"

/-- `e`, a C value of `s`, as Lean's compiled code has it: a struct's raw storage, new. -/
meta def CScalar.toAbi (s : CScalar) (e : String) : String :=
  match s.struct? with
  | some (_, size) =>
    let copy (dst : String) := s!"__builtin_memcpy({dst}, &cstyle_s, sizeof cstyle_s); "
    let start := s!"(\{ {s.decl "cstyle_s"} = {e}; "
    if size ≤ 8 then
      start ++ s!"{s.abi} cstyle_w = 0; " ++ copy "&cstyle_w" ++ "cstyle_w; })"
    else
      -- Words past the struct's last byte are zero, as in storage Lean makes.
      let alloc := if size ≤ 8 * maxWords then
          let n := 8 * ((size + 7) / 8)
          s!"lean_object *cstyle_o = lean_alloc_ctor(0, 0, {n}); \
            __builtin_memset(lean_ctor_scalar_cptr(cstyle_o), 0, {n}); "
        else s!"lean_object *cstyle_o = lean_alloc_sarray(1, {size}, {size}); "
      start ++ alloc ++ copy (storageBytes size "cstyle_o") ++ "cstyle_o; })"
  | none => if s.c.endsWith "*" then s!"({s.abi})(uintptr_t){e}" else s!"({s.abi}){e}"

/-- `e`, a value of `s` as Lean's compiled code has it, as C's. A struct's storage is read, not
consumed. -/
meta def CScalar.ofAbi (s : CScalar) (e : String) : String :=
  match s.struct? with
  | some (_, size) =>
    let copy (src : String) := s!"{s.decl "cstyle_s"}; \
      __builtin_memcpy(&cstyle_s, {src}, sizeof cstyle_s); cstyle_s; })"
    if size ≤ 8 then s!"(\{ {s.abi} cstyle_w = {e}; " ++ copy "&cstyle_w"
    else s!"(\{ " ++ copy (storageBytes size e)
  | none => if s.c.endsWith "*" then s!"({s.c})(uintptr_t){e}" else s!"({s.c}){e}"

/-- How the parameter `p`, whose Lean type is `t`, crosses between C and Lean. -/
meta def crossingOf (p : Syntax) (t : Expr) : TermElabM Crossing := do
  let stars := p[2].getNumArgs
  let fail {α} : TermElabM α := throwErrorAt p "`{cParamText p}` cannot cross between C and \
    Lean: only scalars, handles, structs with C's layout and pointers to them can, a pointer only \
    to be read and written through"
  if p[3].getNumArgs > 0 && p[3][1].getNumArgs > 0 then fail
  if let some s ← scalarOf? t then
    if stars == 0 then return .value s
    if stars == 1 then return .through s
  if ← crossesAsHandle t then
    if stars == 1 then return .value handleScalar
    if stars == 2 then return .through handleScalar
  if let some s ← structOf? p t then
    if stars == 0 then return .value s
    if stars == 1 then return .through s
  fail

/-- How a function's result crosses: `none` for `void`. -/
meta def resultOf (ref : Syntax) (t : Expr) : TermElabM (Option CScalar) := do
  if (← Meta.whnfR t).isConstOf ``Unit || (← Meta.whnfR t).isConstOf ``PUnit then return none
  if let some s ← scalarOf? t then return some s
  if ← crossesAsHandle t then return some handleScalar
  if let some s ← structOf? ref t then return some s
  throwErrorAt ref "the result cannot cross between C and Lean: only scalars, handles and structs \
    with C's layout can"

/-- The Lean type `t` as a term: a constant, as the types that cross are. -/
meta def crossingType (ref : Syntax) (t : Expr) : TermElabM Term := do
  let t ← instantiateMVars t
  let some n := t.constName? | throwErrorAt ref "cannot name the Lean type `{t}`"
  return mkCIdentFrom ref n

/-- The Lean type Lean's compiled code passes C a value of `s` as, whose Lean type is `t`: a
struct's raw storage. -/
meta def abiType (ref : Syntax) (s : Option CScalar) (t : Expr) : TermElabM Term := do
  match s.bind (·.struct?) with
  | some (_, size) =>
    if size ≤ 8 then return mkCIdentFrom ref (.mkSimple s!"UInt{capacityOf size}")
    if size ≤ 8 * maxWords then return mkCIdentFrom ref (.str `CStyle s!"Words{(size + 7) / 8}")
    return mkCIdentFrom ref ``ByteArray
  | none => crossingType ref t

/-- `x`, a Lean value of `s`, as Lean's compiled code passes it to C: a struct as its raw
storage. -/
meta def toAbiTerm (ref : Syntax) (s : Option CScalar) (t : Expr) (x : Term) : TermElabM Term := do
  if (s.bind (·.struct?)).isNone then return x
  `((CCast.cast $x : $(← abiType ref s t)))

/-- `x`, a value of `s` as Lean's compiled code has it from C, as a Lean value: a struct from its
raw storage. -/
meta def ofAbiTerm (ref : Syntax) (s : Option CScalar) (x : Term) : TermElabM Term := do
  match s.bind (·.struct?) with
  | some (n, _) => `((CCast.cast $x : $(mkCIdentFrom ref n)))
  | none => return x

/-- A Lean function `f`'s explicit parameters' types, and its result's type without the
references it returns. `refs` lists which parameters it returns. -/
meta def signatureOf (f : Name) (refs : Array Nat) : TermElabM (Array Expr × Expr) := do
  let info ← getConstInfo f
  Meta.forallTelescopeReducing info.type fun xs body => do
    let mut ps := #[]
    -- An array parameter's storage and its instance are implicit: its type is the storage, which
    -- does not cross.
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isExplicit then ps := ps.push d.type
    if refs.isEmpty then return (ps, body)
    let some (r, _) := (← Meta.whnfR body).prod? | throwError "`{f}` returns no references"
    return (ps, r)

/-- C expressions for the parts of the Lean tuple `t`, which has `n`. -/
meta def tupleParts (t : String) (n : Nat) : Array String := Id.run do
  let mut parts := #[]
  let mut rest := t
  for _ in [0:n - 1] do
    parts := parts.push s!"lean_ctor_get({rest}, 0)"
    rest := s!"lean_ctor_get({rest}, 1)"
  return parts.push rest

/-- The references `f` returns, as `f.cRefs` records them. -/
meta def refsOfName (f : Syntax) : CommandElabM (Array Nat) := liftTermElabM (refsOf f)

/-! ### Platform calls -/

/-- The C statement expression calling the platform's `g`, whose parameters cross as `crossings`
and result as `result`, with the arguments `#1`, `#2`, ... as Lean's compiled code has them, and
giving back its result and, after it, what it wrote through each parameter in `outs`, a Lean
tuple. `types` declares the structs that cross. -/
meta def platformCallC (g : String) (crossings : Array Crossing) (result : Option CScalar)
    (outs : Array Nat) (types : String := "") : String := Id.run do
  let decls := crossings.map fun c => match c with
    | .value s => s.c
    | .through s => s.decl "*"
  let retC := result.map (·.c) |>.getD "void"
  -- Declared here: Lean's C for the module has no header declaring it. Structs can be declared
  -- only in the block, and each block's is a type of its own, so two blocks declaring `g` with
  -- them would conflict: `g` is declared without its parameters and called through a pointer of
  -- its type.
  let (decl, callee) := if types.isEmpty then (s!"extern {retC} {g}{cParamList decls}; ", g)
    else (s!"{types} extern void {g}(void); ", s!"(({retC} (*){cParamList decls}){g})")
  let mut src := s!"(\{ {decl}"
  let mut args := #[]
  for (c, k) in crossings.zipIdx do
    match c with
    | .value s => args := args.push (s.ofAbi s!"#{k + 1}")
    | .through s =>
      src := src ++ s!"{s.decl s!"cstyle_v{k}"} = {s.ofAbi s!"#{k + 1}"}; "
      args := args.push s!"&cstyle_v{k}"
  let call := s!"{callee}({", ".intercalate args.toList})"
  match result with
  | some s => src := src ++ s!"{s.decl "cstyle_r"} = {call}; "
  | none => src := src ++ s!"{call}; "
  let boxedR := match result with
    | some s => s.boxed (s.toAbi "cstyle_r")
    | none => "lean_box(0)"
  if outs.isEmpty then
    return src ++ (match result with
      | some s => s.toAbi "cstyle_r"
      | none => "lean_box(0)") ++ "; })"
  let vals := #[boxedR] ++ outs.map fun k =>
    let s := crossings[k]!.scalar
    s.boxed (s.toAbi s!"cstyle_v{k}")
  src := src ++ s!"lean_object *cstyle_t = {vals.back!}; "
  for v in vals.pop.reverse do
    src := src ++ s!"\{ lean_object *cstyle_p = lean_alloc_ctor(0, 2, 0); \
      lean_ctor_set(cstyle_p, 0, {v}); lean_ctor_set(cstyle_p, 1, cstyle_t); cstyle_t = cstyle_p; } "
  return src ++ "cstyle_t; })"

/-- The C declarations of the structs that cross as `ss`, each after the types it needs. -/
meta def structDecls (user : Name) (ss : Array CScalar) : TermElabM String := do
  let (_, st) ← (ss.forM fun (s : CScalar) => do
    if let some (n, _) := s.struct? then declareType user n).run {}
  return " ".intercalate (st.decls.toList.map (·.2))

/-- Declares `shim`, the real call of the `extern` `g` that an implementation makes: in Lean `g`
itself, which proofs read; compiled, `shim.ffi`, C's call of `g`. -/
meta def platformCall (g : Ident) (shim : Ident) : CommandElabM Unit := do
  let gName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo g)
  let some proto ← liftTermElabM (recordOf? g `cExtern) | throwErrorAt g "`{g}` is not an `extern`"
  if (← liftTermElabM (recordOf? g `cStatics)).isSome then
    throwErrorAt g "`{g.getId}` uses static variables: an `extern` is the platform's, not the \
      module's"
  let m := (← liftTermElabM (modelParamsOf g))
  let refs ← refsOfName g
  let cParams ← parseParams proto
  let (ps, r) ← liftTermElabM (signatureOf gName refs)
  unless ps.size == m + cParams.size do
    throwErrorAt g "`{g.getId}` takes {ps.size - m} parameters, but its C prototype {cParams.size}"
  let crossings ← liftTermElabM <| cParams.zipIdx.mapM fun (p, k) => crossingOf p ps[m + k]!
  let result ← liftTermElabM (resultOf g r)
  -- What C gives back: what it writes through. The other references `g` returns are its model,
  -- which the real call leaves as it is, and pointers passed by value.
  let outs := refs.filter fun i => i ≥ m && crossings[i - m]! matches .through _
  let cName := g.getId.eraseMacroScopes.toString (escape := false)
  let types ← liftTermElabM <| structDecls gName (crossings.map (·.scalar) ++ result.toArray)
  let inline := platformCallC cName crossings result (outs.map (· - m)) types
  let cRs := crossings.map (some ·.scalar)
  let cTys ← liftTermElabM <| (ps.extract m).zipIdx.mapM fun (t, k) => abiType g cRs[k]! t
  let outTys ← liftTermElabM <| outs.mapM fun i => abiType g cRs[i - m]! ps[i]!
  let rTy ← liftTermElabM (abiType g result r)
  let ffiRet ← if outs.isEmpty then pure rTy else `($rTy × $(← liftMacroM (mkProd outTys)))
  -- Borrowed: C only reads a struct's storage.
  let ffiTy ← cTys.foldrM (fun t acc => `((@& $t) → $acc)) ffiRet
  let ffi := mkIdentFrom shim (shim.getId ++ `ffi)
  let impl := mkIdentFrom shim (shim.getId ++ `realImpl)
  let hs := (Array.range m).map fun k => mkIdentFrom g (.mkSimple s!"__h{k}")
  let xs := (Array.range cParams.size).map fun k => mkIdentFrom g (.mkSimple s!"__x{k}")
  let os := (Array.range outs.size).map fun k => mkIdentFrom g (.mkSimple s!"__o{k}")
  let rv := mkIdentFrom g `__r
  -- Each reference `g` returns: what C wrote back, or the model or pointer as it was.
  let mut back : Array Term := #[]
  let mut o := 0
  for i in refs do
    if i < m then back := back.push hs[i]!
    else if outs.contains i then
      back := back.push (← liftTermElabM (ofAbiTerm g cRs[i - m]! os[o]!))
      o := o + 1
    else back := back.push xs[i - m]!
  let args ← liftTermElabM <| xs.zipIdx.mapM fun (x, k) => toAbiTerm g cRs[k]! ps[m + k]! x
  let call ← `($ffi $args*)
  let rv' ← liftTermElabM (ofAbiTerm g result rv)
  let body ← if refs.isEmpty then liftTermElabM (ofAbiTerm g result call)
    else if outs.isEmpty then `(($(← liftTermElabM (ofAbiTerm g result call)), $(← mkTuple back)))
    else `(match $call:term with | ($rv, $os,*) => ($rv', $(← mkTuple back)))
  let gc := mkCIdentFrom g gName
  for cmd in #[
      -- `c` unhygienic: the backend's name.
      ← `(command| @[extern $(mkIdent `c):ident inline $(Syntax.mkStrLit inline):str]
        public opaque $ffi : $ffiTy),
      ← `(command| public def $impl : type_of% @$gc := fun $(hs ++ xs)* => $body),
      ← `(command| @[implemented_by $impl:ident, expose]
        public def $shim : type_of% @$gc := @$gc)] do
    elabCommand cmd
  -- Its calls are `g`'s.
  for suffix in [`cModelParams, `cRefs, `cPtrDecls, `cPtrParams, `cModel] do
    if let some v ← liftTermElabM (recordOf? g suffix) then
      let x := mkIdentFrom shim (shim.getId ++ suffix)
      elabCommand (← `(command| @[expose] public def $x : String := $(Syntax.mkStrLit v)))
where
  mkTuple (ts : Array Term) : CommandElabM Term := do
    if ts.size == 1 then return ts[0]! else `(($(ts[0]!), $(ts.extract 1),*))

/-! ### Implementations -/

/-- The functions `s` calls without model arguments. -/
meta partial def plainCallees (s : Syntax) : Array Syntax :=
  let here := if s.isOfKind ``eCall then #[s[0]] else #[]
  s.getArgs.foldl (fun acc a => acc ++ plainCallees a) here

/-- `s` with each call `g(args)` of a function in `callees` a call of the function it maps `g` to,
passing it the model parameters of that name: `to<m, ...>(args)`. -/
meta partial def redirectCalls (callees : Array (Name × Name × Array Name)) (s : Syntax) : Syntax :=
  let s := s.setArgs (s.getArgs.map (redirectCalls callees))
  if !s.isOfKind ``eCall then s else
  match callees.find? (·.1 == s[0].getId) with
  | none => s
  | some (_, to, models) =>
    let f := mkIdentFrom s[0] to
    if models.isEmpty then s.setArg 0 f else
    let ms := models.map fun x => Syntax.node .none ``eVar #[mkIdentFrom s[0] x]
    Syntax.node .none ``ApiRule.eModelCall #[f, mkAtomFrom s[0] "<",
      mkNullNode (mkSepArray ms (mkAtom ",")), mkAtomFrom s[0] ">", mkAtomFrom s[1] "(", s[2],
      mkAtomFrom s[3] ")"]

/-- Declares `f.impl.cEntry`, which C's `f` calls: it takes the static variables from where the
module keeps them between calls, calls the implementation, and puts them back. Returns C's `f`,
defined with `f`'s prototype `sig`. -/
meta def entryPoint (f : Ident) (fName : Name) (n : Nat) (cParams : Array Syntax) (sig : String) :
    CommandElabM String := do
  let implName := fName ++ `impl
  let implId := mkIdentFrom f (f.getId ++ `impl)
  let refs ← refsOfName implId
  let (ps, r) ← liftTermElabM (signatureOf implName refs)
  -- The static variables it takes, after the hidden model parameters (`f.cStatics`).
  let record := (← liftTermElabM (recordOf? implId `cStatics)).getD ""
  let statics := (record.splitOn ",").filter (!·.isEmpty) |>.toArray.map fun e =>
    Name.mkSimple ((e.splitOn ":").headD e)
  let first := n + statics.size
  unless ps.size == first + cParams.size do
    throwErrorAt f "`{implName}` takes {ps.size} parameters, not {first + cParams.size}"
  let crossings ← liftTermElabM <| cParams.zipIdx.mapM fun (p, k) => crossingOf p ps[first + k]!
  let result ← liftTermElabM (resultOf f r)
  -- Each static variable lives in an `IO.Ref` between calls, made once per module.
  let env ← getEnv
  for x in statics do
    if !env.contains (mkPrivateName env (x ++ `cRef)) then
      let xId := mkIdentFrom f x
      let ref := mkIdentFrom f (x ++ `cRef)
      elabCommand (← `(command| private initialize $ref : IO.Ref (type_of% $xId) ← IO.mkRef $xId))
  let xs := (Array.range cParams.size).map fun k => mkIdentFrom f (.mkSimple s!"__x{k}")
  let cRs := crossings.map (some ·.scalar)
  let tys ← liftTermElabM <| (ps.extract first).zipIdx.mapM fun (t, k) => abiType f cRs[k]! t
  let binders ← (xs.zip tys).mapM fun (x, t) => `(Lean.Parser.Term.bracketedBinderF| ($x : $t))
  let mut args : Array Term := #[]
  for _ in [0:n] do args := args.push (← `((default)))
  for (x, i) in statics.zipIdx do
    let ref := mkIdentFrom f (x ++ `cRef)
    -- One the implementation writes is taken out, so that it holds the only reference.
    args := args.push (← if refs.contains (n + i) then `((← ST.Ref.swap $ref default))
      else `((← ST.Ref.get $ref)))
  args := args ++ (← liftTermElabM <| xs.zipIdx.mapM fun (x, k) =>
    ofAbiTerm f cRs[k]! x)
  let outs := refs.filter fun i => i ≥ first && crossings[i - first]! matches .through _
  let rTy ← liftTermElabM (abiType f result r)
  let outTys := outs.map fun i => tys[i - first]!
  let retTy ← if outs.isEmpty then pure rTy else `($rTy × $(← liftMacroM (mkProd outTys)))
  let call ← `($implId $args*)
  let rv := mkIdentFrom f `__r
  let as := refs.map fun i => mkIdentFrom f (.mkSimple s!"__a{i}")
  let callAbi ← liftTermElabM (toAbiTerm f result r call)
  let body ← if refs.isEmpty then `(Lean.Parser.Term.doSeq| return $callAbi) else do
    let mut items : Array (TSyntax `doElem) := #[]
    for (i, a) in refs.zip as do
      if i ≥ n && i < first then
        let ref := mkIdentFrom f (statics[i - n]! ++ `cRef)
        items := items.push (← `(doElem| ST.Ref.set $ref $a))
    let back ← liftTermElabM <| outs.mapM fun i =>
      toAbiTerm f cRs[i - first]! ps[i]! as[refs.idxOf i]!
    let rv' ← liftTermElabM (toAbiTerm f result r rv)
    items := items.push (← if back.isEmpty then `(doElem| return $rv')
      else `(doElem| return ($rv', $back,*)))
    `(Lean.Parser.Term.doSeq| match $call:term with | ($rv, $as,*) => do $[$items:doElem]*)
  let sym := (implName ++ `cEntry).mangle "cstyle_"
  let entry := mkIdentFrom f (f.getId ++ `impl ++ `cEntry)
  elabCommand (← `(command| @[export $(mkIdent (.mkSimple sym))] private def $entry $binders* :
    BaseIO $retTy := do $body))
  -- C: `f`, with the export's prototype, as the header declares it, so that C checks the two
  -- agree.
  let names := cParams.map fun p => (paramName p).toString (escape := false)
  let abiRet := if outs.isEmpty then (result.map (·.abi)).getD "lean_object *" else "lean_object *"
  let mut src := s!"{cVarDecl abiRet sym}{cParamList (crossings.map (·.scalar.abi))};\n"
  src := src ++ s!"{(sig.dropEnd 1).trimAscii} \{\n"
  let cargs := (crossings.zip names).map fun (c, x) => match c with
    | .value s => s.toAbi x
    | .through s => s.toAbi s!"*{x}"
  src := src ++ s!"  {cVarDecl abiRet "cstyle_r"} = {sym}({", ".intercalate cargs.toList});\n"
  if outs.isEmpty then
    src := src ++ match result with
      | some s =>
        if s.isObject then
          s!"  {s.decl "cstyle_v"} = {s.ofAbi "cstyle_r"};\n  lean_dec(cstyle_r);\n  return cstyle_v;\n"
        else s!"  return {s.ofAbi "cstyle_r"};\n"
      | none => "  lean_dec(cstyle_r);\n"
  else
    let parts := tupleParts "cstyle_r" (outs.size + 1)
    for (i, part) in outs.zip (parts.extract 1) do
      let s := crossings[i - first]!.scalar
      src := src ++ s!"  *{names[i - first]!} = {s.ofAbi (s.unboxed part)};\n"
    if let some s := result then
      src := src ++ s!"  {s.decl "cstyle_v"} = {s.ofAbi (s.unboxed parts[0]!)};\n"
    src := src ++ "  lean_dec(cstyle_r);\n"
    if result.isSome then src := src ++ "  return cstyle_v;\n"
  return src ++ "}\n"

/-- The model parameters the function `f`, with the C parameters `params`, takes hidden, for the
calls in `body` without model arguments that make platform calls: each `extern`'s is the
platform's, through the shim `owner.g` (`platformCall`); a helper's is the helper itself; and in an
implementation (`self` is `f.impl`), an export's with an implementation is that implementation.
Each is passed the model parameters of its name, as are `f`'s own calls, of `self`. Returns them,
each with the function it is for, the calls to redirect (`redirectCalls`), and the shims to
declare. `what` names `f` in errors. -/
meta def hiddenModel (f : Ident) (owner self : Name) (params : Array Syntax) (body : Syntax)
    (what : String) :
    CommandElabM (Array (Syntax × Name) × Array (Name × Name × Array Name) × Array (Ident × Ident)) := do
  let implementation := self != f.getId
  let article := if what.startsWith "i" then "an" else "a"
  let mut ghosts : Array (Syntax × Name) := #[]
  let mut redirects : Array (Name × Name × Array Name) := #[]
  let mut platform : Array (Ident × Ident) := #[]
  let mut seen : Array Name := #[]
  for g in plainCallees body do
    let gId := g.getId
    if gId == f.getId || seen.contains gId then continue
    seen := seen.push gId
    let isExtern := (← liftTermElabM (recordOf? g `cExtern)).isSome
    let isHelper := !isExtern && (← liftTermElabM (isPlatformCallee g))
    let implemented := implementation && (← liftTermElabM (cDecl? g `impl)).isSome &&
      (← liftTermElabM (recordOf? g `cExport)).isSome
    unless isExtern || isHelper || implemented do continue
    let model ← liftTermElabM (recordOf? g (if implemented then `impl.cModel else `cModel))
    let ps ← parseModel (model.getD "")
    for p in ps do
      -- Whatever writes it takes it, so none takes it `const`.
      let p := p.setArg 0 mkNullNode
      match ghosts.find? (paramName ·.1 == paramName p) with
      | some (q, h) =>
        unless cParamText q == cParamText p do
          throwErrorAt g "`{gId}` takes a model parameter `{cParamText p}`, but `{h}` takes \
            `{cParamText q}`: {article} {what} calling both cannot pass the same one"
      | none => ghosts := ghosts.push (p, gId)
    let target := if isExtern then owner ++ gId else if isHelper then gId else gId ++ `impl
    if isExtern then platform := platform.push (⟨g⟩, mkIdentFrom g target)
    redirects := redirects.push (gId, target, ps.map paramName)
  redirects := redirects.push (f.getId, self, ghosts.map (paramName ·.1))
  let taken := params.map paramName ++ (localsIn body).map (·.getId)
  for (p, g) in ghosts do
    if taken.contains (paramName p) then
      throwErrorAt f "`{paramName p}` is a model parameter of `{g}`, which this {what} takes \
        hidden to call it: a parameter or local of the same name would hide it"
  return (ghosts, redirects, platform)

@[command_elab cImplements] meta def elabCImplements : CommandElab := fun stx => do
  let d := stx[1]
  let some sig := stx[2].isStrLit? | throwUnsupportedSyntax
  let f : Ident := ⟨d[4]⟩
  let some spec ← liftTermElabM (recordOf? f `cExport) |
    throwErrorAt f "`{f.getId}` is not an `export`: an implementation implements one declared \
      before it"
  unless spec == sig do
    throwErrorAt f "an implementation has the C prototype of its export, `{spec}`, not `{sig}`"
  let fName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo f)
  if (← getEnv).contains (fName ++ `impl) then
    throwErrorAt f "`{f.getId}` has an implementation already"
  let body := d[8]
  let params := d[6].getSepArgs
  let (ghosts, redirects, platform) ←
    hiddenModel f (f.getId ++ `impl) (f.getId ++ `impl) params body "implementation"
  let n := ghosts.size
  let implId := mkIdentFrom f (f.getId ++ `impl)
  let cParams := params.filter (!isVoidParam ·)
  let impl := ((d.setArg 4 implId).setArg 6 (mkNullNode (mkSepArray (ghosts.map (·.1) ++ cParams)
    (mkAtom ",")))).setArg 8 (redirectCalls redirects body)
  for (g, shim) in platform do
    platformCall g shim
  -- Its static variables are found as any function's are (`staticsDefn`).
  for c in ← liftMacroM (transFunction impl n "implements" sig #[]) do
    elabCommand c
  unless (← getEnv).contains (fName ++ `impl) do
    throwErrorAt f "an implementation cannot call functions declared by a prototype and not yet \
      defined"
  recordSource "implements" f.getId d
  let glue ← entryPoint f fName n cParams spec
  let glueId := mkIdentFrom f (f.getId ++ `impl ++ `cGlue)
  elabCommand (← `(command| @[expose] public def $glueId : String := $(Syntax.mkStrLit glue)))

/-! ### Helpers

A function without a keyword or model parameters that makes a platform call, `g(x)` for an `extern`
`g<M *m>`, is an implementation's helper, as C code factors platform calls into helpers. Its calls
are an implementation's: `f` takes the model parameters hidden, first, passing them on, and calls C's
`g` through its own shim, `f.g`. It records its model parameters (`f.cModel`), so that a function
calling it without model arguments, an implementation or another helper, takes and passes them
too. A function with model parameters is a spec function, whose calls pass the model. -/

@[command_elab cHelper] meta def elabCHelper : CommandElab := fun stx => do
  let d := stx[1]
  let some sig := stx[2].isStrLit? | throwUnsupportedSyntax
  let f : Ident := ⟨d[4]⟩
  let body := d[8]
  -- Callers held back for a prototype were checked as passing no model arguments.
  if ← callsPending f.getId body then
    throwErrorAt f "functions calling each other through prototypes cannot make platform calls: \
      `{f.getId}` does"
  let params := d[6].getSepArgs
  let (ghosts, redirects, platform) ← hiddenModel f f.getId f.getId params body "helper"
  let n := ghosts.size
  let cParams := params.filter (!isVoidParam ·)
  let helper := (d.setArg 6 (mkNullNode (mkSepArray (ghosts.map (·.1) ++ cParams)
    (mkAtom ",")))).setArg 8 (redirectCalls redirects body)
  for (g, shim) in platform do
    platformCall g shim
  recordSource "function" f.getId d
  let isStatic := (optional? d[0]).isSome
  let model := mkIdentFrom f (f.getId ++ `cModel)
  let text := Syntax.mkStrLit (", ".intercalate (ghosts.toList.map (cParamText ·.1)))
  elabCommand (← if isStatic then `(command| private def $model : String := $text)
    else `(command| @[expose] public def $model : String := $text))
  for c in ← liftMacroM (transFunction helper n (if isStatic then "static" else "") sig #[]) do
    elabCommand c

namespace ApiRule
/-- `c_glue% M`: the C code of the module `M`'s implementations (`f.impl.cGlue`): for each, C's
`f`, which calls it, defined with the export's prototype. The types the prototypes use are declared
first, as their header does. `c_glue% M₁, M₂` is that of several modules, such as all of an API's,
some of which have none. `c_glue% M "api.h"` includes the header `api.h` instead, so that the code
is compiled against the header C callers include. -/
scoped syntax (name := cGlueTerm) (priority := high) "c_glue%" ident,+ (str)? : term
end ApiRule
namespace Ext.Api
attribute [scoped term_parser high] ApiRule.cGlueTerm
end Ext.Api

/-- `c_glue%` where `CStyle.Ext.Api` is not open. -/
syntax (name := cGlueClosed) "c_glue%" ident,+ (str)? : term

@[term_elab cGlueClosed] meta def elabCGlueClosed : Term.TermElab := fun stx _ =>
  throwErrorAt stx[0] "`c_glue%` is the API pattern's, which needs `open CStyle.Ext.Api`"

@[term_elab CStyle.ApiRule.cGlueTerm] meta def elabCGlue : Term.TermElab := fun stx _ => do
  let env ← getEnv
  let ms := stx[1].getSepArgs
  let names ← ms.flatMapM fun m => do
    let some idx := env.getModuleIdx? m.getId | throwErrorAt m "unknown module `{m.getId}`"
    return env.header.moduleData[idx.toNat]!.constNames.filter fun n => n matches .str _ "cGlue"
  let names := names.qsort (·.toString < ·.toString)
  let decls ← match stx[2][0]?.bind (·.isStrLit?) with
    | some h => pure s!"#include \"{h}\"\n"
    | none =>
      -- `f.impl.cGlue` implements `f`.
      let header ← cHeaderOf (names.map (·.getPrefix.getPrefix)) (apis := false)
      -- Its first lines, a comment and `#pragma once`, are a header's.
      pure ("\n".intercalate ((header.splitOn "\n").drop 2))
  let mods := ", ".intercalate (ms.toList.map (toString ·.getId))
  let mut src := s!"// The C functions of the implementations in {mods}, generated by CStyle.\n\
    #include <lean/lean.h>\n{decls}"
  for n in names do
    let some (.defnInfo d) := env.find? n | continue
    let .lit (.strVal s) := d.value.consumeMData | continue
    src := src ++ "\n" ++ s
  return mkStrLit src


/-! ### Refinements proved

`c_source%` assumes a refinement's invariant where an implementation begins, once each export of
the module is proved to keep it from where the implementation starts (`CStyle.Print`). Where it
runs, the refinements' module is imported without `import all`, which leaves their theorems out,
so each is recorded as it is proved. -/

/-- A refinement theorem proved, by `refines` or `refines initially`, with Lean's standard axioms
alone. -/
structure RefinementProved where
  /-- The export it is about, or the function `refines initially` names. -/
  fn : Name
  initially : Bool
  /-- The module of the implementation, whose static variables it is about. -/
  mod : Name
  /-- The invariant, by the name of its C function (`CSource.name`). -/
  inv : Option Name

meta instance : Inhabited RefinementProved := ⟨⟨.anonymous, false, .anonymous, none⟩⟩

/-- Every refinement proved, the imported ones by module. -/
meta initialize refinementExt :
    SimplePersistentEnvExtension RefinementProved
      (Array (Array RefinementProved) × Array RefinementProved) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun es => (es, #[])
    addEntryFn := fun (es, new) e => (es, new.push e) }

/-- Every refinement proved, here or in a module imported. -/
meta def refinementsProved (env : Environment) : Array RefinementProved :=
  let (imported, new) := refinementExt.getState env
  imported.flatten ++ new

end CStyle

end
