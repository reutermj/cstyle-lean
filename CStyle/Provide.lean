module

public meta import Lean.Elab.Command
public import CStyle.Syntax
public meta import CStyle.Syntax

/-!
Headers, and the types that provide them.

A header is what C calls one: a struct whose members nobody outside sees, and the prototypes of the
calls on it.

```c
#header kv_store {
  typedef struct kv_store kv_store;

  kv_store kv_new(void);
  enum kv_status kv_get(const kv_store *store, uint32_t key, uint32_t *word);
}
```

In C a program has one definition of `struct kv_store`. Here each provider is one: a header is the
class `kv_store` of the types that have these calls, and a function that names the struct is about
any of them (`headerUse`, in `CStyle.Syntax`). `#provide kv_store with table` makes `table`
one, by the functions that are its calls. Each is checked against its prototype, and adapted to it
where it writes less than the prototype allows.

For each call, `T.provides.H.call` proves that the call of a `T` is that function; `simp` uses it.

`where is_possible by tac` says which values of `T` there can be: `tac` proves that the calls that
make one make a possible one, and that the others keep it so. Rules of `T` are then about possible ones
only (`CStyle.Property`).
-/

public section

namespace CStyle

open Lean Elab Command Meta

-- `s[i]` on `Syntax` leaves the goal `True`; close it before `get_elem_tactic`'s slower rules
-- (see `CStyle/Syntax.lean`).
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| exact True.intro)

@[command_elab headerClosed] meta def elabHeaderClosed : CommandElab := fun stx =>
  throwErrorAt stx[0] "`#header` is the API pattern's, which needs `open CStyle.Ext.Api`"

/-- Elaborates `cmd`: whether it reported no error. -/
meta def elabOk (cmd : Syntax) : CommandElabM Bool := do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  elabCommand cmd
  let ok := !(← get).messages.hasErrors
  modify fun s => { s with messages := before ++ s.messages }
  return ok

/-! ## `#header` -/

/-- A struct's name in its own header: it, or its tag, `struct tag`. -/
structure OwnStruct where
  name : Name
  tag? : Option Name := none
  /-- It has a `typedef` name, so it is written without `struct`. -/
  isTypedef : Bool
  base? : Option CHeader := none

/-- The prototype `s` with the header's own struct its hidden parameter `var`, and whether it names
it. Another header's struct is an error, unless it is the same one (`base`). -/
meta partial def nameOwn (own : OwnStruct) (var : Name) (s : Syntax) :
    StateT Bool CommandElabM Syntax := do
  if s.isOfKind ``tyName || s.isOfKind ``tyStruct then
    let bare := s.isOfKind ``tyName
    let x := s[if bare then 0 else 1]
    let isOwn := if bare then own.isTypedef && x.getId == own.name
      else own.tag? == some x.getId
    if !isOwn && bare && x.getId == own.name then
      throwErrorAt x "write `struct {x.getId}`: `{x.getId}` is a struct tag, not a `typedef` name"
    let other? ← if isOwn then pure none else (headerOfType? s : CommandElabM _)
    if let some h := other? then
      unless own.base?.any (·.root == h.root) do
        throwErrorAt x "`{h.name}` is the struct of another header: a prototype here is about \
          `{own.name}` alone. To build on that header, declare `typedef {h.name} {own.name};`"
    if isOwn || other?.isSome then
      set true
      return Syntax.node .none ``tyName #[mkIdentFrom x var]
  match s with
  | .node info k args => return .node info k (← args.mapM (nameOwn own var))
  | _ => return s

/-- A prototype as Lean has it. -/
structure ProtoDecl where
  binders : Array (TSyntax ``Parser.Term.bracketedBinder)
  args : Array Ident
  ret : Term
  refs : Array Nat
  ptrs : Array Nat
  decls : Array Nat

/-- A name for the unnamed `n`th parameter that is none of `named`: `arg3`, `arg3_`, and so on. -/
meta def unusedArg (named : Array Syntax) (n : Nat) : Name :=
  let names := (List.range (named.size + 1)).map fun k => Name.mkSimple s!"arg{n}{"".pushn '_' k}"
  (names.find? fun x => !named.any (·.getId == x)).getD .anonymous

/-- The prototype `d`, whose handle parameters are `handles`, as `transFun` has a function of that
prototype: a `T *` is the `T` it points to, and comes back with the result unless it is `const`. -/
meta def protoDecl (d : Syntax) (handles : Array Name) (var : Name) : MacroM ProtoDecl := do
  let isOwn (t : Syntax) := t.isOfKind ``tyName && t[0].getId == var
  let mut binders := #[]
  let mut args := #[]
  let mut refs := #[]
  let mut ptrs := #[]
  let mut decls := #[]
  let mut refTypes := #[]
  let params := d[6].getSepArgs.filter (!isVoidParam ·)
  let xNames := params.filterMap fun p => optional? p[3]
  for (x, k) in xNames.zipIdx do
    if (xNames.extract 0 k).any (·.getId == x.getId) then
      Macro.throwErrorAt x s!"`{d[4].getId}` has two parameters `{x.getId}`"
  for (p, k) in params.zipIdx do
    let isConst := (optional? p[0]).isSome
    let stars := p[2].getNumArgs
    let named := (optional? p[3]).isSome
    let x := if named then (⟨p[3][0]⟩ : Ident) else mkIdentFrom p (unusedArg xNames (k + 1))
    let isArray := named && p[3][1].getNumArgs > 0
    if isOwn p[1] && (isArray || stars > 1) then
      Macro.throwErrorAt p "a prototype takes the header's struct by value or by pointer: an array \
        of them, or a pointer to a pointer, is not supported"
    if isArray && stars > 0 then
      Macro.throwErrorAt p "an array of pointers as a parameter is not supported"
    let t : TSyntax `ctype := ⟨p[1]⟩
    let mut ty ← if stars == 2 then ptrType t
      else if stars == 1 then `(c_valty% ($(← transType t))) else transType t
    if isArray then
      let σ := mkIdentFrom x (.mkSimple s!"__{x.getId.toString}_storage")
      binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| {$σ : Type}))
      binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| [CArray $σ $ty]))
      ty := σ
    binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($x : $ty)))
    args := args.push x
    if stars > 0 || isArray then decls := decls.push k
    if stars == 2 then ptrs := ptrs.push k
    -- `T *const *p` cannot be assigned; `const T **p` can be.
    let written := if stars == 2 then (optional? p[2][0][1]).isNone
      else (stars == 1 || isArray) && !isConst && !handles.contains x.getId
    if written then
      refs := refs.push k
      refTypes := refTypes.push ty
  let isPtr := (optional? d[3]).isSome
  if isPtr && isOwn d[2] then
    Macro.throwErrorAt d[2] "a prototype returns the header's struct by value: a pointer to one is not \
      supported"
  let ret ← if isPtr then ptrType ⟨d[2]⟩ else transType ⟨d[2]⟩
  let ret ← if refs.isEmpty then pure ret else `($ret × $(← mkProd refTypes))
  return { binders, args, ret, refs, ptrs, decls }

/-- The header's struct as `item` declares it, if it does: `struct T;`, `typedef struct Tag T;` or
`typedef base T;`. -/
meta def ownStruct? (name : Name) (item : Syntax) : CommandElabM (Option OwnStruct) := do
  let complete (x : Syntax) : CommandElabM (Option OwnStruct) :=
    throwErrorAt x "`{x.getId}` is declared already: a header's struct is incomplete, `typedef struct \
      {name} {name};`, or another header's, `typedef other_struct {name};`"
  let resolves (x : Syntax) : CommandElabM Bool := liftCoreM do
    try discard <| resolveGlobalConstNoOverload x; pure true catch _ => pure false
  match item.getKind with
  | ``dIncomplete =>
    unless item[1].getId == name do return none
    unless firstAtom? item[0] == some "struct" do
      throwErrorAt item[1] "a header is about a struct, not a union"
    return some { name, tag? := name, isTypedef := false }
  | ``dTypedef =>
    unless item[2].getId == name do return none
    if let some h ← headerOfType? item[1] then return some { name, isTypedef := true, base? := h }
    unless item[1].isOfKind ``tyStruct do return ← complete item[2]
    unless firstAtom? item[1][0] == some "struct" do
      throwErrorAt item[2] "a header is about a struct, not a union"
    let tag := item[1][1]
    if tag.getId != name then if ← resolves tag then return ← complete tag
    return some { name, tag? := tag.getId, isTypedef := true }
  | ``dTypedefStruct => if item[10].getId == name then complete item[10] else return none
  | ``dStruct => if item[3].getId == name then complete item[3] else return none
  | _ => return none

@[command_elab CStyle.ApiRule.header] meta def elabHeader : CommandElab := fun stx => do
  let x : Ident := ⟨stx[1]⟩
  let name := x.getId
  unless name.isAtomic do
    throwErrorAt x "a header's struct has no dots in its name: declare the header in `namespace \
      {name.getPrefix}`"
  let ns ← getCurrNamespace
  if (← getEnv).contains (ns ++ name) then throwErrorAt x "`{ns ++ name}` is declared already"
  let mut own? : Option OwnStruct := none
  let mut protos : Array (Syntax × String) := #[]
  for item in stx[3].getArgs do
    let item := normalizeNames item
    if let some own ← ownStruct? name item then
      if own?.isSome then throwErrorAt item "`{name}` is declared twice"
      own? := own
      continue
    -- `extern` on a prototype says nothing, in C.
    let isExtern := item.isOfKind ``ApiRule.dLinked && firstAtom? item[0] == some "extern" &&
      (optional? item[4]).isNone
    match if isExtern then ``dExtern else item.getKind with
    | ``dFun | ``dProto | ``dExtern =>
      let some (fn, _, kind, sig, _) ← liftMacroM (asFunction? item) | throwUnsupportedSyntax
      if kind == "static" then
        throwErrorAt fn[4] "`{fn[4].getId}` is `static`, this file's own: a header has the calls \
          that others make"
      unless fn.isOfKind ``dProto do
        throwErrorAt fn[4] "a header has no bodies: `{fn[4].getId}` is a prototype here, `{sig}`, and \
          each provider has its own. A function that is the same for every provider goes after the \
          header"
      if own?.isNone then
        throwErrorAt fn[4] "declare the header's struct first: `typedef struct {name} {name};`"
      if protos.any (·.1[4].getId == fn[4].getId) then
        throwErrorAt fn[4] "`{fn[4].getId}` is declared twice"
      if (← getEnv).contains (ns ++ fn[4].getId) then
        throwErrorAt fn[4] "`{fn[4].getId}` is defined already, and a header's prototype is the name of \
          every provider's function: a provider's own goes in a namespace, such as its type's"
      protos := protos.push (fn, sig)
    | ``ApiRule.dModel | ``ApiRule.dLinked =>
      throwErrorAt item "a header is plain C: its prototypes have no `export` and no model \
        parameters, `f<...>`"
    | ``dTypedef =>
      if let some own := own? then
        let t := item[1]
        if (own.isTypedef && t.isOfKind ``tyName && t[0].getId == name) ||
            (t.isOfKind ``tyStruct && own.tag? == some t[1].getId) then
          throwErrorAt item[2] "another name for a header's struct is not supported: write `{name}` for \
            `{item[2].getId}`"
      elabCommand (Syntax.node .none ``cdeclCmd #[item])
    | ``dStatic => throwErrorAt item "a header has no variables: what a provider keeps is in its struct"
    | _ => elabCommand (Syntax.node .none ``cdeclCmd #[item])
  let some own := own? |
    throwErrorAt x "this header does not declare `{name}`: it needs `typedef struct {name} {name};`"
  if protos.isEmpty then throwErrorAt x "this header has no prototypes"
  let root := (own.base?.map (·.root)).getD (ns ++ name)
  let var := headerVar root
  let v := mkIdent var
  let mut decls : Array (Syntax × String × Ident × ProtoDecl) := #[]
  for (fn, sig) in protos do
    let (d, isAbout) ← (nameOwn own var fn).run false
    unless isAbout do
      throwErrorAt fn[4] "`{fn[4].getId}` does not take or return `{name}`, so a call of it would not \
        say of which one"
    let p ← liftMacroM (protoDecl d (← handleParams d) var)
    let field := mkIdentFrom fn[4] (.mkSimple ("_".intercalate (fn[4].getId.components.map toString)))
    if let some (g, _) := decls.find? (·.2.2.1.getId == field.getId) then
      throwErrorAt fn[4] "`{fn[4].getId}` and `{g.getId}` have one name in Lean, `{field.getId}`: rename one"
    decls := decls.push (fn[4], sig, field, p)
  let fields ← decls.mapM fun (_, _, field, p) => do
    let type ← p.binders.foldrM (fun b t => `($b:bracketedBinder → $t)) p.ret
    `(Parser.Command.structExplicitBinder| ($field:ident : $type))
  unless ← elabOk (← `(command| public class $x:ident ($v : Type) where __make :: $[$fields]*)) do
    return
  let cls := mkIdent (`_root_ ++ ns ++ name)
  for (f, _, field, p) in decls do
    let call := mkIdent (`_root_ ++ ns ++ name ++ field.getId)
    let body ← if p.args.isEmpty then `($call:ident) else `($call $p.args*)
    let record (suffix : Name) (value : String) : CommandElabM Unit := do
      unless value.isEmpty do
        elabCommand (← `(command| @[expose] public def $(mkIdentFrom f (f.getId ++ suffix)):ident :
          String := $(Syntax.mkStrLit value)))
    let text (ks : Array Nat) := ",".intercalate (ks.toList.map toString)
    record `cRefs (text p.refs)
    record `cPtrDecls (text p.decls)
    record `cPtrParams (text p.ptrs)
    record `cHeaders (ns ++ name).toString
    elabCommand (← `(command| @[expose] public def $(⟨f⟩):ident {$v : Type} [$cls $v] $p.binders* :
      $p.ret := $body))
  for c in ← liftMacroM (if own.isTypedef && own.tag?.isSome
      then tagAlias (mkNullNode #[mkIdentFrom x own.tag?.get!]) x "struct"
      else return #[← spellingCmd x [if own.isTypedef then "typedef" else "struct"]]) do
    elabCommand c
  let h : CHeader := {
    name := ns ++ name, base := own.base?.map (·.name), root
    calls := decls.map fun (f, sig, field, _) => (ns ++ f.getId, ns ++ name ++ field.getId, sig) }
  modifyEnv (headerExt.addEntry · (h.name, h))
  if let some tag := own.tag? then
    if tag != name then modifyEnv (headerExt.addEntry · (ns ++ tag, h))

/-! ## `#provide` -/

/-- That the type `type` provides the header `header`, by the instance `inst`. -/
structure Provider where
  header : Name
  type : Name
  inst : Name
  /-- `T.provides.H.call`, for each call. -/
  lemmas : Array Name
  /-- The C function saying which values are possible, at the header's root. -/
  possible : Option Name

meta instance : Inhabited Provider := ⟨⟨.anonymous, .anonymous, .anonymous, #[], none⟩⟩

meta initialize providerExt :
    SimplePersistentEnvExtension Provider (Array Provider) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun es => es.foldl (· ++ ·) #[]
    addEntryFn := (·.push) }

/-- How `type`, by `typeName?`, provides the header `header`, if it does. -/
meta def provider? (env : Environment) (header type : Name) : Option Provider :=
  (providerExt.getState env).find? fun p => p.header == header && p.type == type

/-- The type that `t` names, and that type without the `typedef`s that lead to it. -/
meta def providerType (t : Ident) : TermElabM (Name × Name) := do
  let n ← realizeGlobalConstNoOverloadWithInfo t
  if let some h := header? (← getEnv) n then
    throwErrorAt t "`{h.name}` is a header's struct, not a type that provides one"
  let c ← mkConstWithLevelParams n
  unless (← whnfR (← inferType c)).isSort do throwErrorAt t "`{t.getId}` is not a type"
  return (n, (← whnfR c).constName?.getD n)

/-- The element type of the array parameter `x` among `xs`, whose storage is its caller's. -/
meta def arrayElem? (xs : Array Expr) (x : Expr) : MetaM (Option Expr) := do
  let σ ← inferType x
  unless xs.contains σ do return none
  xs.findSomeM? fun i => do
    let t ← inferType i
    return if t.isAppOfArity ``CArray 2 && t.appFn!.appArg! == σ then some t.appArg! else none

/-- What a call of type `r` returns in C, where it writes through `refs` of its parameters. -/
meta def cResult (r : Expr) (refs : Array Nat) : MetaM Expr := do
  if refs.isEmpty then return r
  let r ← whnfR r
  return if r.isAppOfArity ``Prod 2 then r.appFn!.appArg! else r

/-- The constant `n` applied to the type `type` and its instances of the classes `n` takes next. -/
meta def atType (n : Name) (type : Expr) (insts : Array Expr) : MetaM Expr := do
  return mkAppN (← mkConstWithLevelParams n) (#[type] ++ insts)

/-- The member of a provider's instance that is its function `f`, for the header's call `call` with
the prototype `sig`, whose type at the provider is `callType`. Errors are at `ref`. -/
meta def fitCall (ref : Syntax) (f call : Name) (sig : String) (callType : Expr) :
    TermElabM Term := do
  let id := mkIdentFrom ref (`_root_ ++ f)
  let callId := mkIdent (`_root_ ++ call)
  let shown := privateToUserName f
  let fail {α} (why : MessageData) : TermElabM α :=
    throwErrorAt ref "`{shown}` cannot be `{call}`, `{sig}`: {why}"
  if isPrivateName f then fail "it is `static`, so that only its own file can call it"
  unless (← staticNamesOf id).isEmpty do
    fail "it uses static variables: what it keeps has to be in its own struct"
  let some info := (← getEnv).find? f | fail "it is not declared"
  if let some h := (← headersOf id)[0]? then
    fail m!"it is itself about any `{h.name}`, and no one provider's"
  let fRefs ← refsOf id
  let refs ← refsOf callId
  forallTelescope callType fun xs ret => do
  forallTelescope info.type fun ys fRet => do
    let explicit (zs : Array Expr) := zs.filterM fun z => return (← z.fvarId!.getBinderInfo).isExplicit
    let (ex, ey) := (← explicit xs, ← explicit ys)
    unless ex.size == ey.size do
      fail m!"it takes {ey.size} parameter{if ey.size == 1 then "" else "s"}, not {ex.size}"
    let mut exact := fRefs == refs
    for (x, y) in ex.zip ey, k in [0:ex.size] do
      let yName := (← y.fvarId!.getUserName).eraseMacroScopes
      let wrong (want got : MessageData) : TermElabM Unit :=
        fail m!"its parameter `{yName}` is {got}, not {want}"
      match ← arrayElem? xs x, ← arrayElem? ys y with
      | some a, some b => unless ← isDefEq a b do wrong m!"an array of `{a}`" m!"an array of `{b}`"
      | some a, none => wrong m!"an array of `{a}`" m!"`{← inferType y}`"
      | none, some b =>
        -- A type that is an array itself, such as `Vector b 4`, is passed as one.
        let a ← inferType x
        unless (← trySynthInstance (mkApp2 (mkConst ``CArray) a b)) matches .some _ do
          wrong m!"`{a}`" m!"an array of `{b}`"
      | none, none =>
        let (a, b) := (← inferType x, ← inferType y)
        unless ← isDefEq a b do
          -- One that compares the pointer with `NULL` takes the pointer, where the call has a value.
          let some b' ← ptrTarget? b | wrong m!"`{a}`" m!"`{b}`"
          unless ← isDefEq a b' do wrong m!"`{a}`" m!"`{b}`"
          exact := false
      if fRefs.contains k && !refs.contains k then
        fail m!"it writes through its parameter `{yName}`, which the prototype does not let it"
    let (r, fr) := (← cResult ret refs, ← cResult fRet fRefs)
    unless ← isDefEq r fr do fail m!"it returns `{fr}`, not `{r}`"
    -- By position: the names are the header's, and may be anything.
    let fresh := fun (x : Expr) => mkIdent (.mkSimple s!"x{(xs.idxOf x) + 1}")
    let names := ex.map fresh
    if names.isEmpty then return id
    -- An array's storage is the caller's: hidden parameters, where the call has them.
    let binders ← xs.mapM fun x => do
      let n := fresh x
      match ← x.fvarId!.getBinderInfo with
      | .default => `(Parser.Term.funBinder| $n:ident)
      | .instImplicit => `(Parser.Term.funBinder| [_])
      | _ => `(Parser.Term.funBinder| {$n})
    if exact then return ← `(fun $binders* => $id $names*)
    -- What it does not write is as it was.
    let num (k : Nat) := Syntax.mkNumLit (toString k)
    let args ← names.mapIdxM fun k x => `(c_arg% $id $(num k) $x)
    let call ← `(c_res% $id r)
    let result ← if refs.isEmpty then pure call else
      `(($call, $(← liftMacroM <| mkPair (← refs.mapM fun k =>
          `(c_ref% $id $(num k) r $(names[k]!))))))
    `(fun $binders* => let r := $id $args*; $result)

/-- `c_provided% call inst`: that the header's call `call` of the type `inst` is about is the member
`inst` gives for it. -/
syntax (name := cProvided) "c_provided%" ident ident ident : term

@[term_elab cProvided] meta def elabCProvided : Term.TermElab := fun stx _ => do
  let call ← realizeGlobalConstNoOverload stx[1]
  let field ← realizeGlobalConstNoOverload stx[2]
  let inst := mkConst (← realizeGlobalConstNoOverload stx[3])
  let type := (← whnfR (← inferType inst)).appArg!
  let f ← atType call type #[inst]
  forallTelescope (← inferType f) fun xs _ => do
    -- The instance's members as written, not unfolded further: the function each names.
    let value ← withTransparency .all (whnf inst)
    let some (.ctorInfo ctor) := value.getAppFn.constName?.bind (← getEnv).find?
      | throwError "`{inst}` cannot be read:{indentExpr value}"
    let some i := (getStructureFields (← getEnv) ctor.induct).idxOf? (.mkSimple field.getString!)
      | throwError "unreachable: `{field}` is not a member"
    let value := value.getAppArgs[i + 1]!
    mkForallFVars xs (← mkEq (mkAppN f xs) (← zetaReduce (value.beta xs)))

/-! ### Which values are the struct

A statement about a provider `T` is made from the declaration for any provider, `f : {α : Type} → [H α]
→ ...`, and `T` is filled in last (`atProviderOf`). There, what a prototype or a rule calls `struct H`
has the type `α`, a variable, and nothing else does: every other parameter's type was written without
`α`, so it cannot be equal to it. Once `T` is filled in this can no longer be told: where `T` is
`uint32_t`, so is every other `uint32_t`. -/

/-- What `state` says of `f xs`, for the function `f` about any provider, and that at the provider
`type` with the instances `insts`. `state` gets the struct's type `α`, a function `ok : α → Bool`, which
is `c?` at the provider, the parameters `xs` and `f xs`. -/
meta def atProviderOf (f : Name) (type : Expr) (insts : Array Expr) (c? : Option Name)
    (state : Expr → Expr → Array Expr → Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let f ← mkConstWithLevelParams f
  forallBoundedTelescope (← inferType f) (some (1 + insts.size)) fun zs t => do
    let α := zs[0]!
    withLocalDeclD `ok (← mkArrow α (mkConst ``Bool)) fun ok => forallTelescope t fun xs _ => do
      let some s ← state α ok xs (mkAppN f (zs ++ xs)) | return none
      let ok' := match c? with
        | some c => mkConst c
        | none => .lam `x type (mkConst ``Bool.true) .default
      return some ((← mkLambdaFVars (zs.push ok) (← mkForallFVars xs s)).beta (#[type] ++ insts.push ok'))

/-- Those of the parameters `xs` that are the struct, whose type is `α`. -/
meta def structsOf (α : Expr) (xs : Array Expr) : MetaM (Array Expr) :=
  xs.filterM fun x => return (← inferType x).consumeMData == α

/-- The parts of `e`, the result of a call and what it writes, that are the struct, of the type `α`. -/
meta partial def partsOf (α e : Expr) : MetaM (Array Expr) := do
  let t := (← inferType e).consumeMData
  if t == α then return #[e]
  if t.isAppOfArity ``Prod 2 then
    return (← partsOf α (← mkAppM ``Prod.fst #[e])) ++ (← partsOf α (← mkAppM ``Prod.snd #[e]))
  if t.containsFVar α.fvarId! then throwError "unreachable: a prototype returns the struct within a `{t}`"
  return #[]

/-- `body`, where `ok x` is true of each `x` of `structs`. -/
meta def assuming (ok : Expr) (structs : Array Expr) (body : Expr) : MetaM Expr :=
  structs.foldrM (fun x b => return .forallE `possible (← isOk ok x) b .default) body
where
  isOk (ok x : Expr) : MetaM Expr := mkEq (mkApp ok x) (mkConst ``Bool.true)

/-- That each call of the header, of the type that the instance `inst` is about, returns and writes only
structs for which `c` is true when it is given such ones. -/
meta def keptStatement (c : Name) (type inst : Expr) (calls : Array Name) : MetaM (Array Expr) :=
  calls.filterMapM fun call => atProviderOf call type #[inst] c fun α ok xs e => do
    let parts ← partsOf α e
    if parts.isEmpty then return none
    let goals ← parts.mapM (assuming.isOk ok)
    some <$> assuming ok (← structsOf α xs) (goals.pop.foldr mkAnd goals.back!)

/-- What the header's call `call` does with its structs: whether it takes one, and whether it gives one,
by returning or writing it. -/
meta def structUse (call : Name) : MetaM (Bool × Bool) := do
  let f ← mkConstWithLevelParams call
  forallTelescope (← inferType f) fun xs _ =>
    return (!(← structsOf xs[0]! xs).isEmpty, !(← partsOf xs[0]! (mkAppN f xs)).isEmpty)

namespace ApiRule
/-- `#provide H with T`: the type `T` provides the header `H`. Each call `f` is `T.f`, or `f` in the
namespace of the `#provide`, or what the list says: `{ .f = g }`. With `where c by tac`, rules are
about the values for which the C function `c` is true: `tac` proves that the calls give no others. -/
scoped syntax (name := provide) (priority := high) "#provide " ident " with " ident
  (" {" sepBy("." ident " = " ident, ",", ", ", allowTrailingSep) "}")?
  (" where " ident " by " Parser.Tactic.tacticSeq)? : command
end ApiRule
namespace Ext.Api
attribute [scoped command_parser high] ApiRule.provide
end Ext.Api

/-- `#provide` where `CStyle.Ext.Api` is not open. -/
syntax (name := provideClosed) "#provide " ident " with " ident
  (" {" sepBy("." ident " = " ident, ",", ", ", allowTrailingSep) "}")?
  (" where " ident " by " Parser.Tactic.tacticSeq)? : command

@[command_elab provideClosed] meta def elabProvideClosed : CommandElab := fun stx =>
  throwErrorAt stx[0] "`#provide` is the API pattern's, which needs `open CStyle.Ext.Api`"

/-- The header that `x` names. -/
meta def headerNamed (x : Ident) : CoreM CHeader := do
  let n ← realizeGlobalConstNoOverloadWithInfo x
  let some h := header? (← getEnv) n | throwErrorAt x "`{x.getId}` is not declared by a `#header`"
  return h

@[command_elab CStyle.ApiRule.provide] meta def elabProvide : CommandElab := fun stx => do
  let (hId, tId) : Ident × Ident := (⟨stx[1]⟩, ⟨stx[3]⟩)
  let h ← liftCoreM (headerNamed hId)
  let (tName, type) ← liftTermElabM (providerType tId)
  let env ← getEnv
  let t := tId.getId
  for p in providerExt.getState env do
    -- Two names of one type, such as `Vector b 4`, are one provider: Lean would take either's calls.
    if p.header == h.name && (← liftTermElabM <| withReducible <| isDefEq (mkConst p.type) (mkConst type)) then
      throwErrorAt tId (if p.type == type || p.type == tName then m!"`{t}` provides `{h.name}` already"
        else m!"`{t}` is the same type as `{p.type}`, which provides `{h.name}` already")
  let root? := provider? env h.root type
  if let some b := h.base then
    if (provider? env b type).isNone then
      throwErrorAt tId "`{t}` does not provide `{b}`, which every `{h.name}` is too: it needs \
        `#provide {b} with {t}` before this"
  -- Which function is which call.
  let ns ← getCurrNamespace
  let short (call : Name) := call.replacePrefix h.name.getPrefix .anonymous
  let items := stx[4][1].getSepArgs
  for (i, k) in items.zipIdx do
    unless h.calls.any (short ·.1 == i[1].getId) do
      throwErrorAt i[1] "`{h.name}` has no call `{i[1].getId}`: it has \
        {", ".intercalate (h.calls.toList.map fun c => s!"`{short c.1}`")}"
    if (items.extract 0 k).any (·[1].getId == i[1].getId) then
      throwErrorAt i[1] "`{i[1].getId}` is given twice"
  let mut fns : Array (Name × Syntax) := #[]
  let mut missing : Array String := #[]
  for (call, _, sig) in h.calls do
    let s := short call
    if let some i := items.find? (·[1].getId == s) then
      fns := fns.push (← liftCoreM (realizeGlobalConstNoOverloadWithInfo i[3]), i[3])
      continue
    -- A member of the struct is not a function somebody wrote: `T.x` of a `T` with a member `x`.
    let isMember := env.contains (tName ++ modifyNameOf s) || env.isProjectionFn (tName ++ s)
    let found := (if isMember then [] else [tName ++ s]) ++ (if ns ++ s == call then [] else [ns ++ s])
    match found.eraseDups.filter env.contains with
    | [] => missing := missing.push s!"`{s}`, `{sig}`"
    | [f] => fns := fns.push (f, tId)
    | f :: g :: _ =>
      throwErrorAt tId "both `{f}` and `{g}` could be `{s}`: say which, `#provide {hId.getId} with {t} \
        \{ .{s} = {f} }`"
  unless missing.isEmpty do
    throwErrorAt tId m!"`{t}` lacks calls of `{h.name}`. Define each as `{t}.<call>`, or say which \
      function it is, `#provide {hId.getId} with {t} \{ .<call> = <function> }`:\
      {indentD (MessageData.joinSep (missing.toList.map toMessageData) "\n")}"
  -- The condition.
  let cond? := optional? stx[5] |>.map fun _ => (stx[5][1], stx[5][3])
  let possible ← cond?.mapM fun (c, _) => liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo c
    if isPrivateName n then
      throwErrorAt c "`{c.getId}` is `static`: the condition is a part of what the rules say, and \
        `#check_api` has to name it"
    if let some k := (← headersOf c)[0]? then
      throwErrorAt c "`{c.getId}` is about any `{k.name}`: a condition is about `{t}`, \
        `bool {c.getId}(const {t} *x)`"
    unless ← isDefEq (← inferType (← mkConstWithLevelParams n))
        (← mkArrow (mkConst type) (mkConst ``Bool)) do
      throwErrorAt c "`{c.getId}` has to take a `{t}` alone, without writing it or comparing its \
        pointer, and return `bool`: `bool {c.getId}(const {t} *x)`"
    if h.name == h.root then
      unless ← h.calls.anyM fun (call, _, _) => return (← structUse call) == (false, true) do
        throwErrorAt c "`{h.name}` has no call that makes one, `{h.name} f(void)`, so nothing \
          would show that any is possible: rules could be true of none"
    else if root?.bind (·.possible) != some n then
      throwErrorAt c "`{t}` provides `{h.root}` without this condition: both are about the same \
        struct, so `#provide {h.root} with {t}` has to have it too"
    return n
  if h.name == h.root then pure () else if possible.isNone then
    if let some c := root?.bind (·.possible) then
      if ← liftTermElabM <| h.calls.anyM fun (call, _, _) => return (← structUse call).2 then
        throwErrorAt tId "`{t}` provides `{h.root}` where `{c}`, so the calls of `{h.name}` have to \
          keep that true: add `where {c} by ...`"
  -- The instance: taken back if what follows fails, so that nothing half provided stays.
  let base := tName ++ `provides ++ h.name
  let inst := mkIdentFrom tId (`_root_ ++ base)
  let vals ← liftTermElabM <| (h.calls.zip fns).mapM fun ((call, field, sig), f, ref) => do
    let type' ← withLocalDeclD `self (mkApp (mkConst h.name) (mkConst type)) fun self => do
      inferType (← atType field (mkConst type) #[self])
    fitCall ref f call sig type'
  let fields := h.calls.map fun (_, field, _) => mkIdent (field.replacePrefix h.name .anonymous)
  unless ← elabOk (← `(command| @[expose] public instance $inst:ident :
      $(mkIdent (`_root_ ++ h.name)) $(mkIdentFrom tId (`_root_ ++ type)) :=
        { $[$fields:ident := $vals],* })) do return
  let lemmas ← h.calls.mapM fun (call, field, _) => do
    let n := base ++ short call
    elabCommand (← `(command| @[simp] public theorem $(mkIdentFrom tId (`_root_ ++ n)) :
      c_provided% $(mkIdent (`_root_ ++ call)) $(mkIdent (`_root_ ++ field)) $inst := by
        intros; rfl))
    return n
  if let (some c, some (ref, tac)) := (possible, cond?) then
    try liftTermElabM do
      let goals ← keptStatement c (mkConst type) (mkConst base) (h.calls.map (·.1))
      let goal := if goals.isEmpty then mkConst ``True else goals.pop.foldr mkAnd goals.back!
      let proof ← Term.withoutErrToSorry do
        let p ← Term.elabTermEnsuringType (← `(by $(⟨tac⟩):tacticSeq)) goal
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars p
      if proof.hasSorry || proof.hasSyntheticSorry || proof.hasMVar then
        throwErrorAt ref "the proof that the calls keep `{c}` true did not finish"
      addDecl (.thmDecl { name := base ++ `possible, levelParams := [], type := goal, value := proof })
    catch ex =>
      setEnv env
      throw ex
  modifyEnv (providerExt.addEntry · { header := h.name, type, inst := base, lemmas, possible })
where
  /-- `modify_x`, which every struct has for its member `x`. -/
  modifyNameOf (s : Name) : Name := .mkSimple s!"modify_{s}"

end CStyle

end
