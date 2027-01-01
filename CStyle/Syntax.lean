module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Tactic.Simp.Simproc
public meta import Lean.Meta.AppBuilder
public import CStyle.Runtime

/-!
C syntax for Lean.

Top-level C declarations (functions, `struct`, `union`, `enum`, `const`) are Lean commands,
and, where `CStyle.Ext.Lean` is open, `c!(e)` is a C expression in term position. Everything
translates to ordinary Lean: functions become `def`s whose bodies are `Id.run do` blocks, so C's
mutable locals, loops, `break`, `continue` and early `return` map onto Lean's `do` notation, and
the result is pure Lean that proofs can unfold.

Keywords Lean does not already reserve (`struct`, `switch`, `case`, `default`, `uint32_t`, ...)
are matched as identifiers, so importing this module does not take those names away from Lean
code.
-/


public section

namespace CStyle

open Lean

/- Indexing `Syntax` (`s[i]`) leaves the side goal `True`, but `get_elem_tactic` tries its
`macro_rules` newest first, so `trivial` comes last, after `rw ... at *` and `omega` over the whole
local context: in a long `do` block that costs about 0.1 s per index. Try `True.intro` first. -/
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| exact True.intro)

declare_syntax_cat ctype (behavior := both)
declare_syntax_cat cexpr (behavior := both)
declare_syntax_cat csimple (behavior := both)
declare_syntax_cat cstmt (behavior := both)
declare_syntax_cat cdecl (behavior := both)
/-- A C name: an identifier, or a word Lean reserves, such as `end` or `in`, which C does not. -/
declare_syntax_cat cname (behavior := both)

/-! ## Types -/

/-- `c_type% "struct" X`: the type `X`, spelled `struct X` (or bare, for `""`) as C allows. -/
syntax (name := cType) "c_type%" str ident : term

/-- A type name: `uint32_t`, `bool`, a typedef, a struct declared with `typedef`. -/
syntax (name := tyName) ident : ctype
/-- `unsigned int`, `long long`, `signed char`, ...: C's integer types by size. -/
syntax (name := tyWords) (&"unsigned" <|> &"signed" <|> &"long" <|> &"short")
  (&"char" <|> &"short" <|> &"int" <|> &"long")+ : ctype
syntax (name := tyStruct) (&"struct" <|> &"union") ident : ctype
syntax (name := tyEnum) &"enum" ident : ctype

syntax (name := cnameId) ident : cname
syntax (name := cnameKw) ("in" <|> "at" <|> "by" <|> "do" <|> "end" <|> "fun" <|> "have" <|> "let" <|> "show" <|> "from" <|> "open" <|> "then" <|> "with" <|> "match" <|> "local" <|> "where" <|> "deriving" <|> "instance" <|> "structure" <|> "class" <|> "def" <|> "theorem" <|> "section" <|> "namespace" <|> "mutual" <|> "variable" <|> "universe" <|> "import" <|> "export" <|> "unless" <|> "calc" <|> "macro" <|> "syntax" <|> "private" <|> "public" <|> "protected" <|> "partial" <|> "abbrev" <|> "opaque" <|> "inductive" <|> "example" <|> "axiom" <|> "attribute" <|> "nomatch" <|> "nofun" <|> "try" <|> "catch" <|> "finally" <|> "mut") : cname

/-! ## Expressions, with C's precedence -/

syntax:max (name := eNum) num : cexpr
syntax:max (name := eSci) scientific : cexpr
/-- A literal with a suffix, `1u`, `10UL`, `1.5f`, has the suffix's type: `u` is `uint32_t`, `l`
and `ll` are `int64_t`, `ul` and `ull` are `uint64_t`, `f` is `float`. -/
syntax:max (name := eSuffixed) (num <|> scientific) noWs ident : cexpr
/-- A character constant is the value of its `char`, as in C: `'a'` is 97, `'\xff'` is -1. -/
syntax:max (name := eChar) char : cexpr
/-- A string literal is a `char` array: its bytes, a `\x` escape as one byte and any other
character as UTF-8, and a terminating zero. -/
syntax:max (name := eStr) str : cexpr
syntax:max (name := eVar) cname : cexpr
syntax:max (name := eParen) "(" cexpr ")" : cexpr
syntax:max (name := eCall) ident "(" cexpr,* ")" : cexpr
/-! The API pattern's rules exist where `CStyle.Ext.Api` is open. They are declared in
`CStyle.ApiRule` and made parsers scoped to `CStyle.Ext.Api` by `attribute [scoped ...]`, so that
opening it adds no names: a C function named `property` stays the only `property`. (A rule named
`ApiRule.x` inside `Ext.Api` would be scoped to `Ext.Api.ApiRule` instead.) -/
namespace ApiRule
/-- `f<host>(x)`: a call of a function with model parameters, passing its model arguments first. A
model argument is parsed above comparisons, so the `>` closing them is never a greater-than: one
holding a comparison needs parentheses. C reads `a < b > (c)` as comparisons, as it is where
`CStyle.Ext.Api` is not open; where it is, a call, and an error when `a` has no model parameters. -/
scoped syntax:max (name := eModelCall) (priority := high) atomic(ident "<" cexpr:56,+ ">" "(") cexpr,* ")" : cexpr
end ApiRule
namespace Ext.Api
attribute [scoped cexpr_parser high] ApiRule.eModelCall
end Ext.Api
/-- `f<m>()` or `f<m>(x, y)` where `CStyle.Ext.Api` is not open: a model call, which as C would be
comparisons with `()` or a comma expression, which this C does not have. With one argument,
`f<m>(x)`, C's comparisons are meant. -/
-- Up to the `,` in `atomic`, so that `a < b > (c)` fails it without consuming any input.
syntax:max (name := eModelCallClosed) atomic(ident "<" cexpr:56,+ ">" "(" (")" <|> cexpr ","))
  (cexpr,+ ")")? : cexpr
syntax:max (name := eIndex) cexpr:max "[" cexpr "]" : cexpr
syntax:max (name := eMember) cexpr:max "." cname : cexpr
syntax:max (name := eArrow) cexpr:max "->" cname : cexpr
syntax cfieldInit := "." cname " = " cexpr
/-- `{ .x = 1, .y = 2 }` as a value, of the type its context expects: a member's, in a nested
designated initializer. -/
syntax:max (name := eBraceInit) "{" cfieldInit,+ "}" : cexpr
syntax:max (name := eCompound) "(" ctype ")" "{" cfieldInit,* "}" : cexpr
/-- `{ 1, 2 }` as a value, of the type its context expects, its members in order: a member's, in a
nested initializer. -/
syntax:max (name := eBraceList) "{" cexpr,+ "}" : cexpr
syntax:100 (name := eCast) "(" ctype ")" cexpr:100 : cexpr
/-- `(T *)n`: a cast to a pointer, which makes a handle (`CHandle`) from its identity. -/
syntax:100 (name := ePtrCast) "(" (&"const")? ctype "*" ")" cexpr:100 : cexpr
syntax:100 (name := eNeg) "-" cexpr:100 : cexpr
syntax:100 (name := eNot) "!" cexpr:100 : cexpr
syntax:100 (name := eCompl) "~" cexpr:100 : cexpr
syntax:100 (name := eDeref) "*" cexpr:100 : cexpr
syntax:100 (name := eAddr) "&" cexpr:100 : cexpr
syntax:max (name := eSizeof) &"sizeof" "(" ctype ("*")* ")" : cexpr
syntax:70 cexpr:70 " * " cexpr:71 : cexpr
syntax:70 cexpr:70 " / " cexpr:71 : cexpr
syntax:70 cexpr:70 " % " cexpr:71 : cexpr
syntax:65 cexpr:65 " + " cexpr:66 : cexpr
syntax:65 cexpr:65 " - " cexpr:66 : cexpr
syntax:60 cexpr:60 " << " cexpr:61 : cexpr
syntax:60 cexpr:60 " >> " cexpr:61 : cexpr
syntax:55 cexpr:55 " < " cexpr:56 : cexpr
syntax:55 cexpr:55 " <= " cexpr:56 : cexpr
syntax:55 cexpr:55 " > " cexpr:56 : cexpr
syntax:55 cexpr:55 " >= " cexpr:56 : cexpr
syntax:50 cexpr:50 " == " cexpr:51 : cexpr
syntax:50 cexpr:50 " != " cexpr:51 : cexpr
syntax:45 cexpr:45 " & " cexpr:46 : cexpr
syntax:40 cexpr:40 " ^ " cexpr:41 : cexpr
syntax:35 cexpr:35 " | " cexpr:36 : cexpr
syntax:30 cexpr:30 " && " cexpr:31 : cexpr
syntax:25 cexpr:25 " || " cexpr:26 : cexpr
syntax:20 (name := eCond) cexpr:21 " ? " cexpr " : " cexpr:20 : cexpr


meta def isCIdChar (c : Char) : Bool := c.isAlphanum || c == '_'

mutual
/-- The rest of `cs` after a C lvalue at its start: `x`, `*p`, `(*p)`, `p->n`, `a[i].m`. -/
meta partial def skipLvalue (cs : List Char) : Option (List Char) := do
  let rest ← match cs with
    | '*' :: cs => skipLvalue cs
    | '(' :: cs => do
      let ')' :: r ← skipLvalue cs | none
      pure r
    | c :: cs => if c.isAlpha || c == '_' then pure (cs.dropWhile isCIdChar) else none
    | [] => none
  skipPostfix rest

/-- The rest of `cs` after the member accesses and indexes at its start, `.m`, `->n`, `[i]`. -/
meta partial def skipPostfix : List Char → Option (List Char)
  | '.' :: c :: cs | '-' :: '>' :: c :: cs =>
    if c.isAlpha || c == '_' then skipPostfix (cs.dropWhile isCIdChar) else none
  | '[' :: cs => match cs.dropWhile (fun c => c != ']' && c != '\n') with
    | ']' :: cs => skipPostfix cs
    | _ => none
  | cs => some cs
end

/-- The first line comment in `ws`, whitespace between two tokens, that reads as a C decrement:
`--`, a C lvalue and then `;`, `)` or `,`, as in `--x;` or `--p->n)`. Its offset in characters,
its length, and the lvalue. A space after `--` makes an ordinary comment. -/
meta partial def decrComment? (ws : List Char) (i : Nat := 0) :
    Option (Nat × Nat × String) :=
  match ws with
  | [] => none
  | '/' :: '-' :: cs => skipBlock cs (i + 2) 1
  | '-' :: '-' :: cs =>
    let next := cs.dropWhile (· != '\n')
    match skipLvalue cs with
    | some r =>
      let lv := cs.take (cs.length - r.length)
      match r.dropWhile (fun c => c == ' ' || c == '\t') with
      | c :: _ =>
        if c == ';' || c == ')' || c == ',' then
          some (i, 2 + lv.length, String.ofList lv |>.trimAscii.toString)
        else decrComment? next (i + 2 + cs.length - next.length)
      | [] => none
    | none => decrComment? next (i + 2 + cs.length - next.length)
  | _ :: cs => decrComment? cs (i + 1)
where
  /-- Past the end of a block comment, nested `depth` deep. -/
  skipBlock : List Char → Nat → Nat → Option (Nat × Nat × String)
    | '-' :: '/' :: cs, i, 1 => decrComment? cs (i + 2)
    | '-' :: '/' :: cs, i, d => skipBlock cs (i + 2) (d - 1)
    | '/' :: '-' :: cs, i, d => skipBlock cs (i + 2) (d + 1)
    | _ :: cs, i, d => skipBlock cs (i + 1) d
    | [], _, _ => none

/-- The error for a comment that reads as a decrement of `lv`. -/
meta def decrMessage (lv : String) : String :=
  s!"`--` starts a Lean comment, so this is not a decrement: write `{lv} -= 1`"

/-- Whether `cs` starts, after spaces, with `;`, `)` or `,`, as what follows a decrement does. -/
meta def endsDecr (cs : List Char) : Bool :=
  match cs.dropWhile (fun c => c == ' ' || c == '\t') with
  | c :: _ => c == ';' || c == ')' || c == ','
  | [] => false

/-- The first decrement in `cs`, C source starting at `pos`, that Lean reads as a comment: `x--`
(`x--;`, `while (x--)`, `y = x--;`) or a comment `--x` (`--x;`, `for (...; --i)`), followed by `;`,
`)` or `,`. Where its `--` is, and the lvalue. Lean's comments and C's string and character
literals are skipped; `-- text` is a comment. -/
meta partial def findDecr? (cs : List Char) (pos : String.Pos.Raw) (prev := ' ') :
    Option (String.Pos.Raw × String) :=
  match cs with
  | [] => none
  | '/' :: '-' :: cs => skipBlock cs (pos + '/' + '-') 1
  | '-' :: '-' :: rest =>
    match skipLvalue rest with
    | some r => if endsDecr r then some (pos, lvText rest r) else skipLine rest (pos + '-' + '-')
    | none => skipLine rest (pos + '-' + '-')
  | c :: rest =>
    if c == '"' || c == '\'' then skipQuoted c rest (pos + c)
    else if (c.isAlpha || c == '_') && !isCIdChar prev then
      match skipLvalue cs with
      | some ('-' :: '-' :: r) =>
        if endsDecr r then
          let lv := cs.take (cs.length - r.length - 2)
          some (lv.foldl (· + ·) pos, lvText cs ('-' :: '-' :: r))
        else findDecr? rest (pos + c) c
      | _ => findDecr? rest (pos + c) c
    else findDecr? rest (pos + c) c
where
  lvText (cs r : List Char) : String :=
    String.ofList (cs.take (cs.length - r.length)) |>.trimAscii.toString
  skipLine (cs : List Char) (pos : String.Pos.Raw) : Option (String.Pos.Raw × String) :=
    let line := cs.takeWhile (· != '\n')
    findDecr? (cs.drop line.length) (line.foldl (· + ·) pos)
  skipQuoted (q : Char) : List Char → String.Pos.Raw → Option (String.Pos.Raw × String)
    | '\\' :: c :: cs, pos => skipQuoted q cs (pos + '\\' + c)
    | c :: cs, pos =>
      if c == q || c == '\n' then findDecr? cs (pos + c) else skipQuoted q cs (pos + c)
    | [], _ => none
  /-- Past the end of a block comment, nested `depth` deep. -/
  skipBlock : List Char → String.Pos.Raw → Nat → Option (String.Pos.Raw × String)
    | '-' :: '/' :: cs, pos, 1 => findDecr? cs (pos + '-' + '/')
    | '-' :: '/' :: cs, pos, d => skipBlock cs (pos + '-' + '/') (d - 1)
    | '/' :: '-' :: cs, pos, d => skipBlock cs (pos + '/' + '-') (d + 1)
    | c :: cs, pos, d => skipBlock cs (pos + c) d
    | [], _, _ => none

/-- The byte of `s` at `p`, or 0 past its end. -/
meta def srcByte (s : String) (p : String.Pos.Raw) : UInt8 :=
  if h : p < s.rawEndPos then s.getUTF8Byte p h else 0

/-- Where the C declaration starting at `p` in `s` ends, as far as its layout tells: before the
first line after its first that is not indented, or after it if it is the closing `}`. -/
meta partial def declEnd (s : String) (p stop : String.Pos.Raw) (first := true) : String.Pos.Raw :=
  if p ≥ stop then stop else
  let b := srcByte s p
  if !first && !(b == 32 || b == 9 || b == 10 || b == 13) then
    if b == 125 then lineEnd p else p
  else declEnd s ⟨(lineEnd p).byteIdx + 1⟩ stop false
where
  lineEnd (p : String.Pos.Raw) : String.Pos.Raw :=
    if p ≥ stop || srcByte s p == 10 then p else lineEnd ⟨p.byteIdx + 1⟩

/-- A C declaration. Where it fails to parse, the error is a decrement that Lean reads as a
comment, if its text has one (`findDecr?`), at its `--`: with part of a line taken as a comment,
the declaration fails to parse further on, with an error that does not say why. Declarations that
parse, as `{ x--; }` may as something else, are checked as they are translated
(`checkNoIncDec`). -/
meta def cdeclChecked : Parser.Parser :=
  let p := Parser.categoryParser `cdecl 0
  { p with fn := fun c s =>
    let start := s.pos
    let size := s.stackSize
    let s := p.fn c s
    if !s.hasError || c.quotDepth > 0 then s else
    let stop := declEnd c.inputString start c.endPos
    match findDecr? (Substring.Raw.toString ⟨c.inputString, start, stop⟩).toList start with
    | some (pos, lv) => (s.restore size start).mkUnexpectedErrorAt (decrMessage lv) pos
    | none => s }

@[combinator_formatter cdeclChecked]
meta def cdeclChecked.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.categoryParser.formatter `cdecl
@[combinator_parenthesizer cdeclChecked]
meta def cdeclChecked.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `cdecl 0

/-! ## Statements -/

syntax cinit := atomic("{" cexpr,* "}") <|> cexpr
syntax cdeclarator := ("*")* cname ("[" (cexpr)? "]")? (" = " cinit)?
syntax cvardecl := (&"const")? ctype cdeclarator,+

syntax (name := assign) cexpr " = " cexpr : csimple
syntax (name := compoundAssign) cexpr (" += " <|> " -= " <|> " *= " <|> " /= " <|> " %= " <|>
  " &= " <|> " |= " <|> " ^= " <|> " <<= " <|> " >>= ") cexpr : csimple
/-- `x++` and `++x`, which are an error (`checkNoIncDec`): `--` starts a Lean comment, so the core
has neither, and C code writes `x += 1` and `x -= 1`. -/
syntax (name := postIncr) cexpr "++" : csimple
@[inherit_doc postIncr] syntax (name := preIncr) "++" cexpr : csimple

syntax cblock := "{" cstmt* "}"
syntax cforinit := cvardecl <|> csimple,+
-- `!`: a case's statements end at the next label, which would otherwise parse as the start of
-- an assignment to a variable named `case`.
syntax ccaseStmt := !(&"case" <|> &"default") cstmt
syntax ccaseLabel := (&"case" cexpr) <|> &"default"
syntax ccase := ccaseLabel ":" ccaseStmt*

syntax (name := sBlock) cblock : cstmt
syntax (name := sDecl) cvardecl ";" : cstmt
syntax (name := sSimple) csimple ";" : cstmt
syntax (name := sExpr) cexpr ";" : cstmt
syntax (name := sReturn) "return" (cexpr)? ";" : cstmt
syntax (name := sBreak) "break" ";" : cstmt
syntax (name := sContinue) "continue" ";" : cstmt
syntax (name := sIf) "if" "(" cexpr ")" cstmt (" else " cstmt)? : cstmt
syntax (name := sWhile) "while" "(" cexpr ")" cstmt : cstmt
syntax (name := sDoWhile) "do" cstmt "while" "(" cexpr ")" ";" : cstmt
syntax (name := sFor) "for" "(" (cforinit)? ";" (cexpr)? ";" csimple,* ")" cstmt : cstmt
syntax (name := sSwitch) &"switch" "(" cexpr ")" "{" ccase* "}" : cstmt

/-! ## Declarations -/

/-- A `*` in a parameter, `const` when what it points to cannot be assigned: `T *const *p`. -/
syntax cstar := "*" (&"const")?
syntax cparam := (&"const")? ctype (cstar)* (cname ("[" "]")?)?
syntax cfield := ctype ("*")* (cname)? ("[" (cexpr)? "]")? (" : " num)? ";"
syntax cenumItem := ident (" = " cexpr)?

syntax (name := dFun) (&"static")? (&"inline")? ctype ("*")* ident "(" cparam,* ")" cblock : cdecl
/-- A prototype, `bool is_even(uint32_t n);`: functions calling each other declare one first. -/
syntax (name := dProto) (&"static")? (&"inline")? ctype ("*")* ident "(" cparam,* ")" ";" : cdecl
/-- `<nh_host *host>` after a function's name: its model parameters, which exist in specs and proofs
only. The function takes them first; its C prototype leaves them out. -/
syntax cmodelParams := "<" cparam,+ ">"
/-- `extern T f(...);`, which C reads as `T f(...);`, and `extern T f(...) { ... }`, as the same
definition without `extern`. -/
syntax (name := dExtern) &"extern" ctype ("*")* ident "(" cparam,* ")" (cblock <|> ";") : cdecl
/-- `extern uint32_t x;`: a variable defined elsewhere, which this module cannot reach. -/
syntax (name := dExternVar) &"extern" cvardecl ";" : cdecl

/-! The four-part API pattern's declarations exist where `CStyle.Ext.Api` is open. Where it is not,
the same forms, which are not C, are an error saying so: these rules, of a lower priority, match
them, and `transDecl` reports it. -/

/-- A function with model parameters where `CStyle.Ext.Api` is not open. -/
syntax (name := dApiClosed) (&"static")? (&"inline")? ctype ("*")* ident cmodelParams
  "(" cparam,* ")" (cblock <|> ";") : cdecl
/-- `export` or `implements` where `CStyle.Ext.Api` is not open. -/
syntax (name := dApiClosedLinked) ("export" <|> &"implements") ctype ("*")* ident (cmodelParams)?
  "(" cparam,* ")" (cblock <|> ";") : cdecl
/-- An `extern` with model parameters where `CStyle.Ext.Api` is not open. -/
syntax (name := dApiClosedExtern) &"extern" ctype ("*")* ident cmodelParams
  "(" cparam,* ")" (cblock <|> ";") : cdecl
/-- `refines f with ...` where `CStyle.Ext.Api` is not open, and `refines` a name, never one C has
(`refines f` followed by a name). -/
syntax (name := dRefinesClosed) &"refines" (&"initially")? ident " with " ident (", " ident)? " by "
  Lean.Parser.Tactic.tacticSeq : cdecl

namespace ApiRule
/-- A function with model parameters, `nh_status claim<nh_host *host>(nh_device *dev) { ... }`. -/
scoped syntax (name := dModel) (priority := high) (&"static")? (&"inline")? ctype ("*")* ident
  cmodelParams "(" cparam,* ")" (cblock <|> ";") : cdecl
/-- `export`, part of the public API, whose C prototype goes in the generated header; `extern`,
a platform call, whose body is its model; or `implements`, the implementation of an `export`,
which C calls (see `CStyle.Implements`). -/
scoped syntax (name := dLinked) (priority := high) ("export" <|> &"extern" <|> &"implements") ctype
  ("*")* ident (cmodelParams)? "(" cparam,* ")" (cblock <|> ";") : cdecl
end ApiRule
namespace Ext.Api
attribute [scoped cdecl_parser high] ApiRule.dModel
attribute [scoped cdecl_parser high] ApiRule.dLinked
end Ext.Api

namespace ApiRule
/-- `#header kv_store { typedef struct kv_store kv_store; ... }`: the struct, which each
provider decides, and the prototypes of its calls (see `CStyle.Provide`). -/
scoped syntax (name := header) (priority := high) "#header " ident "{" cdecl* "}" : command
end ApiRule
namespace Ext.Api
attribute [scoped command_parser high] ApiRule.header
end Ext.Api
/-- `#header` where `CStyle.Ext.Api` is not open. -/
syntax (name := headerClosed) "#header " ident "{" cdecl* "}" : command

/-- An attribute in `__attribute__((...))`, with its arguments if it has any. -/
syntax cattrSpec := ident ("(" cexpr,* ")")?
/-- `__attribute__((packed))`, GCC's and Clang's spelling. Only `packed` is supported, on a struct
or union, in the positions where both compilers apply it to the type (see `packedAttr`). -/
syntax cattr := &"__attribute__" "(" "(" cattrSpec,* ")" ")"
/-- `struct T { ... };`, `struct __attribute__((packed)) T { ... };` or
`struct T { ... } __attribute__((packed));`, and the same for `union`. An attribute before
`struct` parses only to say that GCC and Clang ignore it there. -/
syntax (name := dStruct) cattr* (&"struct" <|> &"union") cattr* ident "{" cfield* "}" cattr* ";"
  : cdecl
syntax (name := dEnum) &"enum" ident "{" cenumItem,* "}" ";" : cdecl
/-- `struct T;`: an incomplete struct, whose pointers are opaque handles (`CHandle`). -/
syntax (name := dIncomplete) (&"struct" <|> &"union") ident ";" : cdecl
/-- A variant of a `lean union`, with its members. -/
syntax cvariant := ident ("{" cfield* "}")? ";"
syntax (name := dConst) &"const" ctype ident " = " cexpr ";" : cdecl
/-- `static uint32_t next_id = 1;`: a variable of the module, which only its functions use. -/
syntax (name := dStatic) &"static" cvardecl ";" : cdecl
syntax (name := dTypedef) &"typedef" ctype ident ";" : cdecl
/-- `typedef struct [T] { ... } N;`, packed by `__attribute__((packed))` after `struct` or after
the closing brace. The other positions parse only to say that GCC and Clang ignore it there. -/
syntax (name := dTypedefStruct) cattr* &"typedef" cattr* (&"struct" <|> &"union") cattr* (ident)?
  "{" cfield* "}" cattr* ident cattr* ";" : cdecl
syntax (name := dTypedefEnum) &"typedef" &"enum" (ident)? "{" cenumItem,* "}" ident ";" : cdecl

/-! Lean interop's declarations, `lean struct` and `lean union`, exist where `CStyle.Ext.Lean` is
open, declared in `CStyle.LeanRule` as the API pattern's are in `CStyle.ApiRule`, so that opening
it adds no names. Where it is not open, they are an error saying so; they are never C, where
`lean struct T` is two type specifiers. -/

namespace LeanRule
/-- `lean struct T { ... };`, a Lean `structure` (see `transStruct`). -/
scoped syntax (name := dLeanStruct) (priority := high) &"lean" &"struct" ident "{" cfield* "}" ";"
  : cdecl
scoped syntax (name := dLeanTypedefStruct) (priority := high) &"typedef" &"lean" &"struct"
  (ident)? "{" cfield* "}" ident ";" : cdecl
/-- `lean union T { A { ... }; B; };`, a Lean inductive type (see `transTagged`). -/
scoped syntax (name := dLeanTagged) (priority := high) &"lean" &"union" ident "{" cvariant* "}"
  ";" : cdecl
scoped syntax (name := dLeanTypedefTagged) (priority := high) &"typedef" &"lean" &"union" (ident)?
  "{" cvariant* "}" ident ";" : cdecl
end LeanRule
namespace Ext.Lean
attribute [scoped cdecl_parser high] LeanRule.dLeanStruct
attribute [scoped cdecl_parser high] LeanRule.dLeanTypedefStruct
attribute [scoped cdecl_parser high] LeanRule.dLeanTagged
attribute [scoped cdecl_parser high] LeanRule.dLeanTypedefTagged
end Ext.Lean
/-- `lean struct` or `lean union`, plain or in a `typedef`, where `CStyle.Ext.Lean` is not open. -/
syntax (name := dLeanClosed) (&"typedef")? &"lean" (&"struct" <|> &"union") (ident)? "{"
  (atomic(cvariant) <|> cfield)* "}" (ident)? ";" : cdecl

/-! ## Member access

`p.points[i].x` becomes `c_path% p .points [i] .x`, and assigning to it
`p := c_update% p .points [i] .x with (fun old => new)`. Their elaborators (CStyle.Struct) see the
types along the path: inside a struct with C's layout the whole path becomes one offset into the
struct's storage, so a nested member is read or written in place rather than by copying out the
structs and arrays around it. -/

/-- `c_first% a b`: `a` if it elaborates, otherwise `b`. C's `(x) - y` is a cast of `-y` when `x`
names a type and a subtraction otherwise; the parser cannot tell, so elaboration decides. -/
syntax (name := cFirst) "c_first%" term:max term:max : term

@[term_elab cFirst] meta def elabCFirst : Lean.Elab.Term.TermElab := fun stx expected? => do
  let saved ← saveState
  try
    Lean.Elab.Term.withoutErrToSorry do
      let e ← Lean.Elab.Term.elabTermEnsuringType stx[1] expected?
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      return e
  catch _ =>
    saved.restore
    Lean.Elab.Term.elabTermEnsuringType stx[2] expected?

/-- `c_flit% 1.5`: a float literal. Where the context expects a `double` or `float` it is
`Float.ofBits` of the literal's bits, computed when elaborating. Lean compiles `1.5` to
`Float.ofScientific 15 true 1`, which it computes, with arbitrary-precision arithmetic, each time
it runs when it fails to lift it out as a constant, as it does inside a branch on a `bool`. -/
syntax (name := cFloatLit) "c_flit%" scientific : term

@[term_elab cFloatLit] meta def elabCFloatLit : Lean.Elab.Term.TermElab := fun stx expected? => do
  let some (m, sign, e) := stx[1].isScientificLit? | Lean.Elab.throwUnsupportedSyntax
  if let some ty ← Lean.Elab.Term.tryPostponeIfHasMVars? expected? then
    let ty ← Lean.Meta.whnfR ty
    if ty.isConstOf ``Float then
      let bits := (OfScientific.ofScientific m sign e : Float).toBits
      return mkApp (mkConst ``Float.ofBits) (toExpr bits)
    if ty.isConstOf ``Float32 then
      let bits := (OfScientific.ofScientific m sign e : Float32).toBits
      return mkApp (mkConst ``Float32.ofBits) (toExpr bits)
  Lean.Elab.Term.elabTermEnsuringType stx[1] expected?

/-- `c_ilit% n`, `c_ilit% -n`: an integer literal. Where the context expects a signed type it is the
literal's two's complement bits as that type's unsigned one, `Int32.ofUInt32 (n : UInt32)`, which
the compiler represents as the unsigned type: a constant, where `(n : Int32)` would be a call to
`Int32.ofNat` computed once at startup and read through a check at each use. -/
syntax (name := cIntLit) "c_ilit%" ("-")? num : term

@[term_elab cIntLit] meta def elabCIntLit : Lean.Elab.Term.TermElab := fun stx expected? => do
  let n := stx[2].isNatLit?.getD 0
  -- `-0` is the `int` 0, which converts to `0.0`, not `-0.0`.
  let neg := stx[1].getNumArgs > 0 && n != 0
  -- A hex or binary literal that only an unsigned type holds is unsigned in C, and negating it
  -- gives an unsigned value: `-0x80000000` is 2147483648.
  let text := if stx[2][0].isAtom then stx[2][0].getAtomVal else ""
  let hex := text.startsWith "0x" || text.startsWith "0X" || text.startsWith "0b" ||
    text.startsWith "0B"
  let unsignedBits : Nat :=
    if !hex then 0 else if 2 ^ 31 ≤ n && n < 2 ^ 32 then 32
    else if 2 ^ 63 ≤ n && n < 2 ^ 64 then 64 else 0
  if neg && unsignedBits > 0 then
    let v := (2 ^ unsignedBits - n) % 2 ^ unsignedBits
    return ← Lean.Elab.Term.elabTermEnsuringType (← `(c_ilit% $(Syntax.mkNumLit (toString v)):num)) expected?
  if let some ty ← Lean.Elab.Term.tryPostponeIfHasMVars? expected? then
    let ty ← Lean.Meta.whnfR ty
    let signed : List (Name × Name × Name × Nat) := [
      (``Int8, ``Int8.ofUInt8, ``UInt8, 8), (``Int16, ``Int16.ofUInt16, ``UInt16, 16),
      (``Int32, ``Int32.ofUInt32, ``UInt32, 32), (``Int64, ``Int64.ofUInt64, ``UInt64, 64)]
    if let some (_, ctor, unsigned, bits) := signed.find? (ty.isConstOf ·.1) then
      let bits := if neg then (2 ^ bits - n % 2 ^ bits) % 2 ^ bits else n % 2 ^ bits
      let lit ← Lean.Elab.Term.elabTermEnsuringType (Lean.Syntax.mkNumLit (toString bits))
        (some (mkConst unsigned))
      return mkApp (mkConst ctor) lit
  let lit := Lean.Syntax.mkNumLit (toString n)
  if neg then Lean.Elab.Term.elabTermEnsuringType (← `(-$lit)) expected?
  else Lean.Elab.Term.elabTermEnsuringType lit expected?

/-! ## C's arithmetic

An operator's operands have C's types. An integer narrower than `int` (`uint8_t`, `int16_t`, a bit
field narrower than `int`) is promoted to `int`; an unsuffixed literal has its own type (`int`,
`long`, or for hex `unsigned int` or `unsigned long`, by its value; `1.5` is `double`); and two
operands of different types convert to a common one, by C's usual arithmetic conversions. The
result converts to the type a declaration, assignment, argument or `return` expects.

Where C would convert a variable so that its value changes (`int32_t` to `uint32_t`, `int64_t` to
`double`), the operands are an error instead: a restriction, keeping C's surprising signed and
unsigned comparisons out. A constant converts as C converts it. So does a result stored to a type
narrower than `int`, which C computes in `int` and the store narrows. -/

/-- `c_arith% "+" a b`: C's `a + b`, and so for every binary operator but `&&` and `||`;
`c_arith% "-" a` and `c_arith% "~" a`: the unary operators. -/
syntax (name := cArith) "c_arith%" str term:max (term:max)? (" c_facts% " num)? : term

/-- `c_cond% c a b`: C's `c ? a : b`, where `c` is a `Bool`. The arms convert to their common
type, promoted, as a binary operator's operands do. -/
syntax (name := cCond) "c_cond%" term:max term:max term:max (" c_facts% " num)? : term

/-- An arithmetic type: its Lean type, and how C sees it. -/
meta structure ArithTy where
  ty : Expr
  name : Name
  float : Bool := false
  signed : Bool := false
  bits : Nat
  deriving Inhabited

/-- C's name for an arithmetic type, for messages. -/
meta def ArithTy.cName (t : ArithTy) : String :=
  match t.name with
  | ``UInt8 => "uint8_t" | ``UInt16 => "uint16_t" | ``UInt32 => "uint32_t"
  | ``UInt64 => "uint64_t" | ``USize => "size_t" | ``Int8 => "int8_t" | ``Int16 => "int16_t"
  | ``Int32 => "int32_t" | ``Int64 => "int64_t" | ``ISize => "ssize_t" | ``Float32 => "float"
  | ``Float => "double" | n => toString n

meta def ArithTy.int : ArithTy := { ty := mkConst ``int32_t, name := ``Int32, signed := true, bits := 32 }

/-- `ty` as an arithmetic type, if it is one. -/
meta def arithTy? (ty : Expr) : MetaM (Option ArithTy) := do
  let ty := (← instantiateMVars ty).consumeMData
  let some name := (← Lean.Meta.whnfR ty).constName? | return none
  let mk (float signed : Bool) (bits : Nat) : Option ArithTy := some { ty, name, float, signed, bits }
  return match name with
    | ``UInt8 => mk false false 8 | ``UInt16 => mk false false 16 | ``UInt32 => mk false false 32
    | ``UInt64 => mk false false 64 | ``USize => mk false false 64
    | ``Int8 => mk false true 8 | ``Int16 => mk false true 16 | ``Int32 => mk false true 32
    | ``Int64 => mk false true 64 | ``ISize => mk false true 64
    | ``Float32 => mk true true 32 | ``Float => mk true true 64
    | _ => none

/-- Whether every value of `o` is a value of `t`. -/
meta def ArithTy.fitsIn (o t : ArithTy) : Bool :=
  if t.float then
    if o.float then t.bits ≥ o.bits
    else o.bits - (if o.signed then 1 else 0) ≤ (if t.bits == 64 then 53 else 24)
  else if o.float then false
  else if o.signed then t.signed && t.bits ≥ o.bits
  else if t.signed then t.bits > o.bits else t.bits ≥ o.bits

/-- Whether the integer `v` is a value of `t`. -/
meta def ArithTy.holds (t : ArithTy) (v : Int) : Bool :=
  if t.float then false
  else if t.signed then -(2 ^ (t.bits - 1) : Int) ≤ v && v < 2 ^ (t.bits - 1)
  else 0 ≤ v && v < 2 ^ t.bits

/-- The type of `a op b` by C's usual arithmetic conversions, for operands already promoted. -/
meta def ArithTy.common (a b : ArithTy) : ArithTy :=
  if a.float || b.float then
    if a.float && b.float then (if b.bits > a.bits then b else a) else if a.float then a else b
  else if a.signed == b.signed then (if b.bits > a.bits then b else a)
  else
    let (u, s) := if a.signed then (b, a) else (a, b)
    if u.bits ≥ s.bits then u else s

/-- A literal's text, `0x1F` or `31`. -/
meta def numText (s : Syntax) : String :=
  match s with
  | .node _ _ #[.atom _ v] => v
  | .atom _ v => v
  | _ => ""

/-- The literal an operand is, with parentheses taken off: `c_ilit% n`, `c_flit% x`, or a bare
number (a character literal). -/
meta partial def litLeaf? (s : Syntax) : Option Syntax :=
  if s.isOfKind ``Lean.Parser.Term.paren then litLeaf? s[1]
  else if s.isOfKind ``cIntLit || s.isOfKind ``cFloatLit || s.isOfKind numLitKind ||
      s.isOfKind scientificLitKind then some s
  else none

/-- An unsuffixed literal's type in C: `int`, then `long`, by its value; a hex or binary literal
also `unsigned int` and `unsigned long`; `double` for a floating one. -/
meta def litTy (leaf : Syntax) : Except String ArithTy := do
  if leaf.isOfKind ``cFloatLit || leaf.isOfKind scientificLitKind then
    return { ty := mkConst ``double, name := ``Float, float := true, signed := true, bits := 64 }
  let num := if leaf.isOfKind ``cIntLit then leaf[2] else leaf
  let n := num.isNatLit?.getD 0
  let text := numText num
  let decimal := !(text.startsWith "0x" || text.startsWith "0X" || text.startsWith "0b" ||
    text.startsWith "0B" || text.startsWith "0o")
  let mk (t : Name) (name : Name) (signed : Bool) (bits : Nat) : ArithTy :=
    { ty := mkConst t, name, signed, bits }
  if n < 2 ^ 31 then return mk ``int32_t ``Int32 true 32
  if !decimal && n < 2 ^ 32 then return mk ``uint32_t ``UInt32 false 32
  if n < 2 ^ 63 then return mk ``int64_t ``Int64 true 64
  if !decimal && n < 2 ^ 64 then return mk ``uint64_t ``UInt64 false 64
  throw s!"`{text}` does not fit a `long`{if decimal then "; write it in hex, or with `ull`" else ""}"

/-- A literal's value in C, if it is an integer: `-0x80000000` negates an `unsigned int`, and is
2147483648. -/
meta def litValue? (leaf : Syntax) : Option Int :=
  if leaf.isOfKind ``cIntLit then
    let n : Int := leaf[2].isNatLit?.getD 0
    if leaf[1].getNumArgs == 0 then some n
    else match litTy leaf with
      | .ok t => some (if t.signed then -n else (-n) % 2 ^ t.bits)
      | .error _ => some (-n)
  else leaf.isNatLit?.map fun n => (n : Int)

/-- What the translator records on a `c_arith%` or `c_cond%` it builds, as `c_facts% n`: whether
it is a constant (`isConstTerm`), whether every literal in it is an `int` (`intLiteralsOnly`), and
whether it holds a floating literal (`hasFloatLeaf`). Each operator elaborated asks these of its
operands, and walking them again at each operator of a long expression was quadratic. -/
meta structure OpFacts where
  const : Bool
  ints : Bool
  float : Bool

/-- The facts recorded on `s`, if it is an operator the translator built. -/
meta def opFacts? (s : Syntax) : Option OpFacts :=
  if (s.isOfKind ``cArith || s.isOfKind ``cCond) && s[4].getNumArgs == 2 then
    let n := s[4][1].isNatLit?.getD 0
    some { const := n % 2 == 1, ints := n / 2 % 2 == 1, float := n / 4 % 2 == 1 }
  else none

/-- Whether `s` is a constant: literals, and operators and casts on them. -/
meta partial def isConstTerm (s : Syntax) : Bool :=
  if (litLeaf? s).isSome then true
  else if let some f := opFacts? s then f.const
  else match s.getKind with
    | ``Lean.Parser.Term.paren | ``Lean.Parser.Term.typeAscription | `CStyle.cStore =>
      isConstTerm s[1]
    | ``cArith => isConstTerm s[2] && (s[3].getNumArgs == 0 || isConstTerm s[3][0])
    | `«term-_» => isConstTerm s[1]
    -- `ok ? 1 : 0`: a value of the literals.
    | ``termIfThenElse => isConstTerm s[3] && isConstTerm s[5]
    | ``cCond => isConstTerm s[2] && isConstTerm s[3]
    | ``Lean.Parser.Term.app =>
      s[0].isIdent && s[0].getId == `CCast.cast && s[1].getArgs.all isConstTerm
    | _ => false

/-- `a op b` with Lean's operators, on operands of one type. -/
meta def leanBinary (op : String) (a b : Term) : MacroM Term :=
  match op with
  | "*" => `($a * $b)
  | "/" => `($a / $b)
  | "%" => `($a % $b)
  | "+" => `($a + $b)
  | "-" => `($a - $b)
  | "<<" => `($a <<< $b)
  | ">>" => `($a >>> $b)
  | "<" => `(decide ($a < $b))
  | "<=" => `(decide ($a ≤ $b))
  | ">" => `(decide ($a > $b))
  | ">=" => `(decide ($a ≥ $b))
  | "==" => `($a == $b)
  | "!=" => `($a != $b)
  | "&" => `($a &&& $b)
  | "^" => `($a ^^^ $b)
  | "|" => `($a ||| $b)
  | _ => Macro.throwUnsupported

meta def leanUnary (op : String) (a : Term) : MacroM Term :=
  match op with
  | "-" => `(-$a)
  | "~" => `(~~~$a)
  | _ => Macro.throwUnsupported

meta def comparisonOps : List String := ["<", "<=", ">", ">=", "==", "!="]

/-- The key under which a bit field's read records its width (see `elabPathRead`). -/
meta def bitFieldKey : Name := `cstyleBitField

/-- The key that marks an operator's result as a constant computed from enumerators, `R | W`,
which `isConstTerm` cannot see in the syntax: a name is an enumerator only once it resolves. -/
meta def enumConstKey : Name := `cstyleEnumConst

/-- The value of the enumerator `n`, recorded in `n.cEnumerator` (see `cstyle_enum%`). -/
meta def enumeratorValue? (env : Environment) (n : Name) : Option Int :=
  match env.find? (n ++ `cEnumerator) with
  | some (.defnInfo d) => match d.value.consumeMData with
    | .lit (.strVal v) => v.toInt?
    | _ => none
  | _ => none

/-- `e` marked as a constant computed from enumerators, where `ops` are all constants and one of
them is an enumerator. -/
meta def markEnumConst (e : Expr) (enumConst : Bool) : Expr :=
  if enumConst then .mdata (KVMap.empty.insert enumConstKey (.ofBool true)) e else e

/-- An operand of `c_arith%` or an arm of `c_cond%`, elaborated. -/
meta structure ArithOperand where
  stx : Term
  /-- The operand, unless it is a literal: a literal is elaborated once its type is known. -/
  e : Expr := default
  /-- Its type, before promotion. -/
  ty : ArithTy
  /-- The values it can have: its type's, or a bit field's. -/
  range : ArithTy
  lit? : Option Syntax := none
  const : Bool
  /-- Whether it is an enumerator, or a constant computed from one (`enumConstKey`): a constant
  the syntax does not show. -/
  enumerator : Bool := false
  deriving Inhabited

/-- The operand's type after the integer promotions. -/
meta def ArithOperand.promoted (o : ArithOperand) : ArithTy :=
  if o.ty.float || o.ty.name == ``Int32 || !o.range.fitsIn .int then o.ty else .int

/-- Whether `s` holds a floating literal anywhere. -/
meta partial def hasFloatLeaf (s : Syntax) : Bool :=
  if let some f := opFacts? s then f.float
  else s.isOfKind ``cFloatLit || s.isOfKind scientificLitKind || s.getArgs.any hasFloatLeaf

/-- Whether every literal in `s` is an `int` in C, and nothing in it gives a type of its own: a
cast, `(int8_t)3`, or a suffix, `1ull`, is not one. -/
meta partial def intLiteralsOnly (s : Syntax) : Bool :=
  if let some f := opFacts? s then f.ints
  else if s.isOfKind ``cIntLit || s.isOfKind numLitKind then
    match litTy s with
    | .ok t => t.name == ``Int32
    | .error _ => false
  -- A cast or a suffix is a type ascription; a cast of an expression is also an application.
  else !(s.isOfKind ``cFloatLit || s.isOfKind scientificLitKind ||
      s.isOfKind ``Lean.Parser.Term.typeAscription || s.isOfKind ``Lean.Parser.Term.app) &&
    s.getArgs.all intLiteralsOnly

/-- `op`, a `c_arith%` or `c_cond%` the translator built, with its facts recorded (see `OpFacts`). -/
meta def withOpFacts (op : Term) : Term :=
  let s := op.raw
  let bit (b : Bool) := if b then 1 else 0
  -- `isConstTerm s`, `intLiteralsOnly s` and `hasFloatLeaf s`, from the operands'.
  let operands := if s.isOfKind ``cCond then #[s[2], s[3]]
    else if s[3].getNumArgs == 0 then #[s[2]] else #[s[2], s[3][0]]
  -- The condition of a `c_cond%` is a `Bool`: only its arms give the result's type.
  let all := if s.isOfKind ``cCond then operands.push s[1] else operands
  let n := bit (operands.all isConstTerm) + 2 * bit (operands.all intLiteralsOnly) +
    4 * bit (all.any hasFloatLeaf)
  ⟨s.setArg 4 (mkNullNode #[mkAtom "c_facts%", Syntax.mkNumLit (toString n)])⟩

open Lean Elab Term Meta in
/-- `e` converted to `t` (a cast where the types differ). -/
meta def castTo (e : Expr) (t : ArithTy) : TermElabM Expr := do
  let some et ← arithTy? (← inferType e) | return e
  if et.name == t.name then return e
  elabTermEnsuringType (← `((CCast.cast $(← exprToSyntax e) : $(← exprToSyntax t.ty)))) t.ty

open Lean Elab Term Meta in
/-- Operand `o` as a value of `t`: a literal elaborated as one, anything else converted. -/
meta def operandAs (o : ArithOperand) (t : ArithTy) : TermElabM Expr := do
  -- C converts a literal that does not fit `t` by keeping its low bits, as `c_ilit%` does.
  if let some leaf := o.lit? then return ← elabTermEnsuringType leaf t.ty
  castTo o.e t

open Lean Elab Term Meta in
/-- What the expected type of `c_arith%` or `c_cond%` asks for: the arithmetic type a result is
stored to, if any. A bit field narrower than `int` is stored to as a type of its width would be. -/
meta def storeTarget (expected? : Option Expr) : TermElabM (Option Expr × Option ArithTy) := do
  let width? := match expected? with
    | some (.mdata d _) => match d.find bitFieldKey with
      | some (.ofNat w) => some w
      | _ => none
    | _ => none
  -- No expected type is no conversion: the result has C's type.
  let expected? ← if expected?.isSome then tryPostponeIfHasMVars? expected? else pure none
  let some t := expected? | return (none, none)
  return (expected?, (← arithTy? t).map fun t => match width? with
    | some w => { t with bits := w }
    | none => t)

open Lean Elab Term Meta in
/-- `build` of the operands elaborated as values of `t`, an integer type narrower than `int`, if
each of them is one. For an operator whose low bits depend only on its operands' low bits, C's
result computed in `int` and narrowed to `t` is the result computed in `t`. Only where every
operand is an integer: a floating constant would be truncated first. -/
meta def narrowAt? (t : ArithTy) (args : Array Term) (build : Array Term → MacroM Term) :
    TermElabM (Option Expr) := do
  if args.any (hasFloatLeaf ·.raw) then return none
  let saved ← saveState
  try
    withoutErrToSorry do
      let es ← args.mapM fun a => do
        let e ← elabTerm a t.ty
        synthesizeSyntheticMVarsNoPostponing
        let some et ← arithTy? (← inferType e) | throwError "not arithmetic"
        unless et.name == t.name do throwError "another type"
        exprToSyntax e
      some <$> elabTermEnsuringType (← liftMacroM (build es)) t.ty
  catch _ => saved.restore; return none

/-- Whether `s`, a constant of `int` literals elaborated where its type is a metavariable and
elaboration may postpone, keeps that type unknown: its literals and operators wait for the type.
A `c_cond%` in it has constant arms of `int` literals too, so it elaborates as an `if`. -/
meta partial def waitsForType (s : Syntax) : Bool :=
  if s.isOfKind ``cIntLit || s.isOfKind numLitKind || s.isOfKind ``cArith then true
  else match s.getKind with
    | ``Lean.Parser.Term.paren => waitsForType s[1]
    | ``cCond => waitsForType s[2] && waitsForType s[3]
    | ``termIfThenElse => waitsForType s[3] && waitsForType s[5]
    | _ => false

/-- Whether `s`, elaborated with no expected type where elaboration may postpone, has a type that
is still a metavariable: `ok ? 1 : 0`. -/
meta partial def untypedConst (s : Syntax) : Bool :=
  if s.isOfKind ``Lean.Parser.Term.paren then untypedConst s[1]
  else s.isOfKind ``cCond && #[s[2], s[3]].all fun a =>
    isConstTerm a && intLiteralsOnly a && waitsForType a

open Lean Elab Term Meta in
/-- The operands, elaborated, or `none` where one is not arithmetic (a `bool`, a handle, a
struct), with the state before them restored. An operand whose type nothing fixes, such as
`ok ? 1 : 0` or a `fun` binder, is made of literals: once nothing more can fix it, it takes the
other operand's type, or `int`, as the literals would. -/
meta def elabOperands (args : Array Term) : TermElabM (Option (Array ArithOperand)) := do
  let before ← saveState
  let mayPostpone := (← read).mayPostpone
  let mut elabs : Array (Option Expr) := #[]
  let mut skipped := false
  for a in args do
    if (litLeaf? a).isSome then elabs := elabs.push none; continue
    -- An operand that comes out untyped postpones the operator below, which restores the state
    -- and elaborates it again: elaborating it now would be wasted, and nested, it multiplies.
    if mayPostpone && untypedConst a then
      skipped := true; elabs := elabs.push none; continue
    let e ← elabTerm a none
    if (← instantiateMVars (← inferType e)).hasExprMVar then
      synthesizeSyntheticMVars (postpone := .yes)
    elabs := elabs.push (some e)
  let untyped (e : Expr) : TermElabM Bool := do
    return (← whnfR (← instantiateMVars (← inferType e))).getAppFn.isMVar
  let mut fixed? : Option Expr := none
  let mut anyUntyped := false
  for e? in elabs do
    if let some e := e? then
      if ← untyped e then anyUntyped := true
      else if let some t ← arithTy? (← inferType e) then
        fixed? := some (if !t.float && t.bits < 32 then mkConst ``int32_t else t.ty)
      else
        before.restore
        return none
  if (anyUntyped || skipped) && mayPostpone then
    before.restore
    tryPostpone
  let mut ops : Array ArithOperand := #[]
  for (a, e?) in args.zip elabs do
    let mut const := isConstTerm a
    let some e := e? | match litTy (litLeaf? a).get! with
      | .ok t => ops := ops.push { stx := a, ty := t, range := t, lit? := litLeaf? a, const }; continue
      | .error msg => throwError msg
    if ← untyped e then
      discard <| isDefEq (← inferType e) (fixed?.getD (mkConst ``int32_t))
      const := true
    if (← instantiateMVars (← inferType e)).hasExprMVar then synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let some ty ← arithTy? (← inferType e) | before.restore; return none
    -- An enumerator is an `int` constant, whatever its enum's type. Converted from its own
    -- type, which holds its value, it is what it would be from `int`.
    if let .const n _ := e.consumeMData then
      if (← getEnv).contains (n ++ `cEnumerator) then
        let o : ArithOperand :=
          { stx := ← exprToSyntax e, e := e.consumeMData, ty := .int, range := .int, const := true }
        ops := ops.push { o with enumerator := true }
        continue
    let enumConst := match e with
      | .mdata d _ => d.getBool enumConstKey
      | _ => false
    -- A bit field narrower than `int` is promoted as a type of its width would be.
    let range := match e with
      | .mdata d _ => match d.find bitFieldKey with
        | some (.ofNat w) => { ty with bits := w }
        | _ => ty
      | _ => ty
    let o : ArithOperand := { stx := ← exprToSyntax e, e := e.consumeMData, ty, range, const }
    ops := ops.push { o with const := const || enumConst, enumerator := enumConst }
  return some ops

open Lean Elab Term Meta in
/-- Checks that converting the operands to `t` keeps the values of those that are not constants:
where C would change one, the code is an error. -/
meta def checkConversions (ops : Array ArithOperand) (t : ArithTy) : TermElabM Unit := do
  for o in ops do
    unless o.const || o.range.fitsIn t do
      let other := (ops.find? (·.ty.name != o.ty.name)).getD o
      throwError m!"`{o.ty.cName}` and `{other.ty.cName}` operands: C converts the \
        `{o.ty.cName}` to `{t.cName}`, which changes some of its values. Cast one of them"

open Lean Elab Term Meta in
/-- `result` converted to `t`, the type it is stored to, where C's conversion is one the core
makes implicitly: from a constant, from `int` to a narrower type, from `double` to `float`, or
keeping the value. -/
meta def storeConvert (result : Expr) (t? : Option ArithTy) (const : Bool) : TermElabM Expr := do
  let some t := t? | return result
  let some rt ← arithTy? (← inferType result) | return result
  if rt.name == t.name then return result
  if const || (rt.name == ``Int32 && !t.float && t.bits < 32) || rt.fitsIn t ||
      (rt.float && t.float) then
    return ← castTo result t
  throwError "C converts this `{rt.cName}` to `{t.cName}`, which changes some of its values: \
    cast it, `({t.cName})(...)`"

open Lean Elab Term Meta in
@[term_elab cArith] meta def elabCArith : TermElab := fun stx expected? => do
  let some op := stx[1].isStrLit? | throwUnsupportedSyntax
  let args : Array Term := #[⟨stx[2]⟩] ++ (if stx[3].getNumArgs == 0 then #[] else #[⟨stx[3][0]⟩])
  let unary := args.size == 1
  let build (ts : Array Term) : MacroM Term :=
    if unary then leanUnary op ts[0]! else leanBinary op ts[0]! ts[1]!
  let (expected?, target?) ← storeTarget expected?
  -- `-1.5` where a `float` is expected: rounding commutes with negation, so negating the literal
  -- at the expected type gives C's value, as a constant. So does wrapping, for a signed literal.
  -- Not for an unsigned one: `-(0x80000000)` is an `unsigned int`, 2147483648 in any wider type.
  if unary && op == "-" then
    if let some leaf := litLeaf? args[0]! then
      if let some t := target? then
        if (litTy leaf).toOption.all (fun lt => lt.float || lt.signed) then
          -- An integer 0 negated is 0, which a floating type holds as `0.0`, not `-0.0`.
          if !(litTy leaf).toOption.any (·.float) && litValue? leaf == some 0 then
            return ← elabTermEnsuringType leaf t.ty
          return ← elabTermEnsuringType (← `(-$(⟨leaf⟩))) t.ty
  if let some t := target? then
    if !t.float && t.bits < 32 then
      let lowBits := if unary then op == "-" || op == "~"
        else ["+", "-", "*", "&", "|", "^"].contains op ||
          (op == "<<" && ((litLeaf? args[1]!).bind litValue? |>.any (fun v => 0 ≤ v && v < (t.bits : Int))))
      if lowBits then
        if let some r ← narrowAt? t args build then return r
  let some ops ← elabOperands args
    | return ← elabTermEnsuringType (← liftMacroM (build args)) expected?
  let result ← if unary then
      let t := ops[0]!.promoted
      elabTermEnsuringType (← liftMacroM (build #[← exprToSyntax (← operandAs ops[0]! t)])) t.ty
    else
      let (a, b) := (ops[0]!, ops[1]!)
      let t ← if op == "<<" || op == ">>" then
          -- A shift has its left operand's promoted type; the count, taken modulo the width,
          -- is converted to it.
          if b.ty.float then throwErrorAt b.stx "a shift count is an integer"
          pure a.promoted
        else
          let t := a.promoted.common b.promoted
          -- A comparison of operands of one type, or with a literal that type holds, gives the
          -- same answer in that type as promoted. Not where C converts the operand to the
          -- literal's type and changes it: `-0xFFFFFFFF` is the `unsigned int` 1, which an
          -- `int32_t` holds, but C compares `x` as an `unsigned int`.
          let same (v l : ArithOperand) : Bool := v.lit?.isNone && !v.ty.float &&
            match l.lit? with
            | none => l.ty.name == v.ty.name
            | some leaf => (litValue? leaf).any v.ty.holds && v.range.fitsIn t
          let t := if comparisonOps.contains op && (same a b || same b a) then
              if a.lit?.isNone then a.ty else b.ty
            else t
          checkConversions ops t
          pure t
      let (ea, eb) := (← operandAs a t, ← operandAs b t)
      elabTermEnsuringType (← liftMacroM (build #[← exprToSyntax ea, ← exprToSyntax eb])) none
  let const := ops.all (·.const)
  return markEnumConst (← storeConvert result target? const) (const && ops.any (·.enumerator))

open Lean Elab Term Meta in
@[term_elab cCond] meta def elabCCond : TermElab := fun stx expected? => do
  let c : Term := ⟨stx[1]⟩
  let args : Array Term := #[⟨stx[2]⟩, ⟨stx[3]⟩]
  let build (ts : Array Term) : MacroM Term := `(if $c then $(ts[0]!) else $(ts[1]!))
  -- Arms of `int` constants, `ok ? 1 : 0`: converting each to the type the context gives is
  -- converting their `int` result to it.
  if args.all fun a => isConstTerm a && intLiteralsOnly a then
    return ← elabTermEnsuringType (← liftMacroM (build args)) expected?
  let (expected?, target?) ← storeTarget expected?
  -- Stored to an integer type no wider than `int`, which every promoted type is at least: the
  -- common type's value narrowed is each arm's narrowed, where both are integers.
  if let some t := target? then
    if !t.float && t.bits ≤ 32 then
      if let some r ← narrowAt? t args build then return r
  let some ops ← elabOperands args
    | return ← elabTermEnsuringType (← liftMacroM (build args)) expected?
  let t := ops[0]!.promoted.common ops[1]!.promoted
  checkConversions ops t
  let arms ← ops.mapM fun o => do exprToSyntax (← operandAs o t)
  let result ← elabTermEnsuringType (← liftMacroM (build arms)) t.ty
  let const := ops.all (·.const)
  return markEnumConst (← storeConvert result target? const) (const && ops.any (·.enumerator))

/-- `t` with parentheses taken off. -/
meta partial def unparenTerm (t : Syntax) : Syntax :=
  if t.isOfKind ``Lean.Parser.Term.paren then unparenTerm t[1] else t

/-- `c_store% v`: the C value `v` where it is stored, as an initializer, an assignment, an
argument, a `return` value, a member, an element or a `const`'s value. -/
syntax (name := cStore) "c_store%" term:max : term

open Lean Elab Term Meta in
/-- `c_store% v` is `v`, elaborated as Lean elaborates it, but where an arithmetic type other than
its own is expected: there C converts it. It converts where the type expected holds every value it
can have (`ArithTy.fitsIn`, by a bit field's width, to a bit field's width), or where it is a
constant; anywhere else C would change some values, and the error names the cast, as for an
operator's operands. A variable of enum type converts by its enum's type. An enumerator is an `int`
constant in C, so stored alone, `int32_t n = A;` for an `unsigned int` enum, it converts as a
literal does, to its value as a literal of the type expected; a local variable of its name hides
it, as Lean resolves it first. -/
@[term_elab cStore] meta def elabCStore : TermElab := fun stx expected? => do
  let v := unparenTerm stx[1]
  -- A path's read checks its type against the one expected, which here may differ.
  let e ← elabTerm v (if v.isOfKind `CStyle.cPath then none else expected?)
  let some expected := expected? | return e
  let ty ← instantiateMVars (← inferType e)
  let expected ← instantiateMVars expected
  -- Most values are stored to their own type: those cost one comparison.
  if ty == expected then return e
  -- A member's type is known once the struct's is: `{ .c = BAD }`.
  if (← whnfR expected).getAppFn.isMVar then
    if (← arithTy? ty).isSome then tryPostpone
    return e
  let (_, some t) ← storeTarget (some expected) | return e
  let some vt ← arithTy? ty | return e
  if vt.name == t.name then return e
  if let .const c _ := e then
    if let some n := enumeratorValue? (← getEnv) c then
      let lit ← if n < 0 then `(c_ilit% - $(Syntax.mkNumLit (toString (-n))):num)
        else `(c_ilit% $(Syntax.mkNumLit (toString n)):num)
      return ← elabTermEnsuringType lit expected
  -- A bit field holds the values of its width; so does a variable bound to one before an
  -- assignment (`transAssignTerm`).
  let lctx ← getLCtx
  let read := match e with
    | .fvar fv => (lctx.find? fv).bind (·.value?) |>.getD e
    | _ => e
  let range := match read with
    | .mdata d _ => match d.find bitFieldKey with
      | some (.ofNat w) => { vt with bits := w }
      | _ => vt
    | _ => vt
  if isConstTerm v || range.fitsIn t then return ← castTo e t
  let shown := if v.isIdent && !v.getId.hasMacroScopes then toString v.getId else "(...)"
  let target := if t.bits == (← arithTy? expected).get!.bits then s!"`{t.cName}`"
    else s!"a {t.bits}-bit `{t.cName}` bit field"
  throwError "C converts this `{vt.cName}` to {target}, which changes some of its values: \
    cast it, `({t.cName}){shown}`"

/-- `c_enumval% e`: the value of an enumerator, `e : int32_t`, computed when elaborating, as a
literal (see `c_ilit%`): `RUNNING = IDLE + 1` would otherwise be computed at startup and read
through a check at each use. -/
syntax (name := cEnumVal) "c_enumval%" term:max : term

@[term_elab cEnumVal] meta def elabCEnumVal : Lean.Elab.Term.TermElab := fun stx _ => do
  let e ← Lean.Elab.Term.elabTermEnsuringType stx[1] (some (mkConst ``Int32))
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let bits ← Lean.Meta.withTransparency .all <|
    Lean.Meta.whnf (mkApp (mkConst ``UInt32.toNat) (mkApp (mkConst ``Int32.toUInt32) (← instantiateMVars e)))
  match bits.rawNatLit? <|> bits.nat? with
  | some k =>
    let lit ← Lean.Elab.Term.elabTermEnsuringType (Lean.Syntax.mkNumLit (toString k))
      (some (mkConst ``UInt32))
    return mkApp (mkConst ``Int32.ofUInt32) lit
  | none => return e

/-- `c_dinit% [x := v, ...]`: the value of the type the context expects, zero but for the members
given, as in a nested designated initializer. -/
syntax (name := cDInit) "c_dinit%" "[" (ident " := " term),* "]" : term

@[term_elab cDInit] meta def elabCDInit : Lean.Elab.Term.TermElab := fun stx expected? => do
  let ty ← Lean.Elab.Term.tryPostponeIfHasMVars expected? "a nested initializer needs its member's type"
  let mut acc ← `((default : $(← Lean.Elab.Term.exprToSyntax ty)))
  for item in stx[2].getSepArgs do
    let x : Ident := ⟨item[0]⟩
    acc ← `($acc |>.$(mkIdentFrom x (.mkSimple s!"modify_{x.getId}")):ident (fun _ => $(⟨item[2]⟩)))
  Lean.Elab.Term.elabTerm acc expected?

/-- `c_pinit% [a, b]`: the struct the context expects, its members in order set to `a`, `b`. -/
syntax (name := cPInit) "c_pinit%" "[" term,* "]" : term

/-- `c_case% s label`: whether `switch (s)` takes `case label`. For a `lean union` the label is a
variant's name and the test is on the tag; otherwise it is `s == label`. -/
syntax (name := cCase) "c_case%" term:max term:max : term

@[term_elab cCase] meta def elabCCase : Lean.Elab.Term.TermElab := fun stx expected? => do
  let s : Term := ⟨stx[1]⟩
  let label := stx[2]
  let ty ← Lean.Meta.whnfR (← instantiateMVars (← Lean.Meta.inferType (← Lean.Elab.Term.elabTerm s none)))
  if let some n := ty.getAppFn.constName? then
    if let some (.defnInfo d) := (← getEnv).find? (n ++ `cVariants) then
      if let .lit (.strVal vs) := d.value.consumeMData then
        unless label.isIdent do throwErrorAt label "a case of a `lean union` names a variant"
        let some k := (vs.splitOn ",").idxOf? label.getId.eraseMacroScopes.toString
          | throwErrorAt label "`{n}` has no variant `{label.getId}`"
        return ← Lean.Elab.Term.elabTerm
          (← `(($s).tag == $(Syntax.mkNumLit (toString k)))) expected?
  Lean.Elab.Term.elabTerm (← `(c_arith% "==" $s $(⟨label⟩))) expected?

/-- The bytes a string literal stores, as in C: a `\x` escape is that one byte, and any other
character its UTF-8 bytes. Lean's own decoding reads `\xff` as the character U+00FF, two bytes.
The error is a message for a literal C would read otherwise. -/
meta partial def strLitBytes (stx : Syntax) : Except String (List UInt8) := do
  let some raw := stx.isLit? strLitKind | throw "bad string literal"
  -- A raw string, `r"..."`, has no escapes.
  if raw.startsWith "r" then
    let some s := Syntax.decodeStrLit raw | throw "bad string literal"
    return s.toUTF8.toList
  let hex (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  let utf8 (c : Char) := c.toString.toUTF8.toList
  let bad : Except String (List UInt8) := throw "bad string literal"
  let rec go : List Char → Except String (List UInt8)
    | [] | ['"'] => return []
    | '\\' :: 'x' :: h₁ :: h₂ :: cs => do
      let (some d₁, some d₂) := (hex h₁, hex h₂) | bad
      -- C reads every hex digit that follows `\x` as part of the escape; Lean reads two.
      if let c :: _ := cs then
        if (hex c).isSome then
          throw s!"C reads every hex digit after `\\x` as part of the escape, so `\\x{h₁}{h₂}{c}` is \
            one escape, not `\\x{h₁}{h₂}` and `{c}`: write the next character as an escape too, \
            `\\x{h₁}{h₂}\\x{(Nat.toDigits 16 c.toNat).asString}`"
      return (16 * d₁ + d₂).toUInt8 :: (← go cs)
    | '\\' :: 'u' :: h₁ :: h₂ :: h₃ :: h₄ :: cs => do
      let (some d₁, some d₂, some d₃, some d₄) := (hex h₁, hex h₂, hex h₃, hex h₄) | bad
      return utf8 (Char.ofNat (16 * (16 * (16 * d₁ + d₂) + d₃) + d₄)) ++ (← go cs)
    | '\\' :: c :: cs =>
      if c.isWhitespace then go (cs.dropWhile Char.isWhitespace)  -- a string gap
      else do
        let some e := (match c with
          | 'n' => some '\n' | 't' => some '\t' | 'r' => some '\r'
          | '\\' => some '\\' | '"' => some '"' | '\'' => some '\''
          | _ => none) | bad
        return utf8 e ++ (← go cs)
    | c :: cs => return utf8 c ++ (← go cs)
  go (raw.toList.drop 1)

/-- The value of a character constant, as in C: its `char`, which is signed, so `'\xff'` is -1.
A character outside one byte, such as `'é'`, is an error, as in Clang. -/
meta def charLitValue (stx : Syntax) : MacroM Int := do
  let some c := stx.isCharLit? | Macro.throwErrorAt stx "bad character literal"
  let raw := (stx.isLit? charLitKind).getD ""
  if raw.startsWith "'\\x" then
    return if c.toNat < 128 then c.toNat else c.toNat - 256
  if c.toNat < 128 then return c.toNat
  Macro.throwErrorAt stx s!"the character constant {raw} does not fit a `char`, which holds one \
    byte: write a character outside ASCII in a string literal"

/-- `c_str% "s"`: the array of the bytes of `s` (see `strLitBytes`) and a zero, of the element type
the context expects, `char` (`int8_t`) when it expects none. -/
syntax (name := cStr) "c_str%" str : term

@[term_elab cStr] meta def elabCStr : Lean.Elab.Term.TermElab := fun stx expected? => do
  let bytes ← match strLitBytes stx[1] with
    | .ok bytes => pure bytes
    | .error msg => throwErrorAt stx[1] msg
  Lean.Elab.Term.tryPostponeIfHasMVars? expected? |> discard
  let elem ← match expected? with
    | some e =>
      let e ← Lean.Meta.whnfR (← instantiateMVars e)
      if e.isAppOfArity ``Array 1 then
        let t := e.appArg!
        if t.hasExprMVar then pure (← `(int8_t)) else pure (← Lean.Elab.Term.exprToSyntax t)
      else if e.getAppFn.isMVar then pure (← `(int8_t))
      else
        -- A fixed array (`cstyle_fixed_array%`), which the `Array` converts to.
        let α ← Lean.Meta.mkFreshExprMVar (some (.sort 1))
        let inst ← Lean.Meta.mkAppM ``CArray #[e, α]
        if (← Lean.Meta.trySynthInstance inst) matches .some _ then
          pure (← Lean.Elab.Term.exprToSyntax (← instantiateMVars α))
        else throwError "a string literal is a `char` array, but `{e}` is expected"
    | none => pure (← `(int8_t))
  let bytes := bytes.map (·.toNat) ++ [0]
  let lits : Array Term := bytes.toArray.map fun b => ⟨(Syntax.mkNumLit (toString b)).raw⟩
  Lean.Elab.Term.elabTerm (← `((#[$lits,*] : Array $elem))) expected?

/-! ## Pointers

A pointer `T *p` is a heap object, `CPtr`: for a struct its own `T.«*»`, otherwise `Option T`. A
heap array is an `Array T`.
A pointer parameter used only through `p->x`, `*p` or `p[i]` takes the value itself, `T`.

A pointer or array parameter that the function writes through is a reference: the function
returns the updated value with its result, `(result, (p₁, p₂, ...))`, and a call passing `&lvalue`,
an array or a pointer writes it back. `<f>.cRefs` lists which parameters are references; the call
elaborators below read it, since a call site cannot see the function's declaration. -/

/-- `c_refback% f k r old`: the new value of argument `k` after the call `r` of `f`, put back
where `old` was taken from. -/
syntax (name := cRefBack) "c_refback%" ident num term:max term:max : term

/-- `c_iftake% f k part a b`: `b` if `f` takes argument `k` by reference and `part`, the argument,
is held by reference (a pointer, an array or a Lean structure), so that taking it out of where it
is leaves the callee the only reference; otherwise `a`. -/
syntax (name := cIfTake) "c_iftake%" ident num term:max term:max term:max : term

/-- `c_ifref% f k a b`: `b` if `f` takes argument `k` by reference, otherwise `a`. -/
syntax (name := cIfRef) "c_ifref%" ident num term:max term:max : term

/-- `c_arg% f k e`: `e` as argument `k` of `f`. A pointer where `f` takes the value is the object
it points to (zero for a pointer holding `NULL`; a literal `NULL` is an error); a value where
`f` takes a pointer is a new object holding it. -/
syntax (name := cArg) "c_arg%" ident num term:max : term
/-- `c_valarg% f k e`: `c_arg% f k e` for a value `e` that nothing writes back, not an lvalue passed
by address: an error if `f` writes through argument `k` and `e` is a number or a C struct, which
`c_arg%` would pass as a new object, so that the write is lost, where C rejects it. -/
syntax (name := cValArg) "c_valarg%" ident num term:max : term
/-- `c_null%`: `NULL`, of the pointer type expected; for a heap array, the empty array. -/
syntax (name := cNull) "c_null%" : term
/-- `c_memberarg% f k e`: `e`, a member or element passed without `&` as argument `k` of `f`,
which the call takes out and writes back as it would `&e`: an error if `f` writes through argument
`k` and `e` is a number or a C struct, not a pointer or an array, where C rejects it. -/
syntax (name := cMemberArg) "c_memberarg%" ident num term:max : term
/-- `c_ptr% (T) e`: the value of a pointer variable `T *x = e`: a heap array if `e` is one,
otherwise a pointer to one `T`. -/
syntax (name := cPtr) "c_ptr%" "(" term ")" term:max : term

/-- `c_call% "place" f a b`: a call in an expression, which cannot write arguments back. `place`
is where the call is, when that is why it is not made first and its arguments written back
(`placeCalls`): `"arm"`, `"case"`, `"length"`, `"const"`, `"lean"` or `"target"`, the index of
an assignment's target. `"args"`: the call is where one passing references is made first, so it
passes none (`notRefsCall`). `"made"`, or empty: not placed. -/
syntax (name := cCall) "c_call%" str ident term:max* : term

/-- `c_addr% "place"`: an argument `&x` of a call that is in `place` (see `c_call%`), which is an
error: only a call made first takes an address. -/
syntax (name := cAddr) "c_addr%" str : term

/-- `t` with each call in it that does not say where it is (`c_call% ""`, `c_addr% ""`) saying it
is in `place` (see `c_call%`). The arms of a `c_cond%` are placed already: only its condition is
walked, so that nested `?:`s are walked once. -/
meta partial def placeCalls (place : String) (t : Syntax) : Syntax :=
  let t := if t.isOfKind ``cCond then t.setArg 1 (placeCalls place t[1])
    else t.setArgs (t.getArgs.map (placeCalls place))
  if (t.isOfKind ``cCall || t.isOfKind ``cAddr) && t[1].isStrLit? == some "" then
    t.setArg 1 (Syntax.mkStrLit place)
  else t

/-- Why a call that writes back cannot be in `place` (see `c_call%`), and what to do instead. -/
meta def placeError? (place : String) : Option String :=
  match place with
  | "arm" => some "cannot be in an arm of `?:`: make the call in an `if` statement"
  | "case" => some "cannot be a `case` label, which is a constant"
  | "length" => some "cannot be in an array's length: make the call into a variable first"
  | "const" => some "cannot be in the value of a constant or an `enum`, which has nothing to write \
      back to"
  | "lean" => some "cannot be in `c!(...)`, which has nothing to write back to: make the call in a \
      C function"
  | "target" => some "cannot be in an index of an assignment's target: make the call into a \
      variable first"
  | _ => none

/-- Throws `msg` at `ref`, unless the same error is already logged there: an expression the
translation puts in two places, as a `for` condition is, is elaborated, and fails, twice. -/
meta def throwOnceAt (ref : Syntax) (msg : String) : Lean.Elab.Term.TermElabM α := do
  if let some pos := ref.getPos? then
    let pos := (← getFileMap).toPosition pos
    for m in (← getThe Core.State).messages.toList do
      if m.severity == .error && m.pos == pos && (← m.data.toString) == msg then
        Lean.Elab.throwAbortTerm
  throwErrorAt ref msg

@[term_elab cAddr] meta def elabCAddr : Lean.Elab.Term.TermElab := fun stx _ => do
  match placeError? (stx[1].isStrLit?.getD "") with
  | some why => throwOnceAt stx s!"a call passing an address, `&x`, {why}"
  | none => throwOnceAt stx "`&` is supported only on the argument of a call"

/-- `c_res% f r`: the result of the call `r` of `f`, without its references. -/
syntax (name := cRes) "c_res%" ident term:max : term
/-- `c_ref% f k r x`: the new value of argument `k` after the call `r` of `f`; `x` if `f` does not
take that argument by reference. -/
syntax (name := cRef) "c_ref%" ident num term:max (term:max)? : term

/-- The declaration `f.suffix` CStyle made for a function `f` of the current namespace itself, and not
for one of the same name outside it. -/
meta def ownDecl? (f : Syntax) (suffix : Name) : Lean.Elab.Term.TermElabM (Option ConstantInfo) := do
  let env ← getEnv
  let n := (← getCurrNamespace) ++ f.getId.eraseMacroScopes ++ suffix
  return env.find? n <|> env.find? (mkPrivateName env n)

/-- The declaration `f.suffix` CStyle made for the function `f`. The current namespace's own comes
first: inside a function being defined, or a `mutual` block of them, `f` is a local, and looking it up
would find a function of the same name outside the namespace, if there is one. -/
meta def cDecl? (f : Syntax) (suffix : Name) : Lean.Elab.Term.TermElabM (Option ConstantInfo) := do
  if let some c ← ownDecl? f suffix then return some c
  if let some d := (← getLCtx).findFromUserName? f.getId.eraseMacroScopes then
    if d.isAuxDecl then return none
  let some n ← (try some <$> Lean.Elab.realizeGlobalConstNoOverloadWithInfo f catch _ => pure none) | return none
  return (← getEnv).find? (n ++ suffix)

/-! ### Headers' structs

`#header kv_store { ... }` (`CStyle.Provide`) declares a struct that each provider decides, and
the prototypes of its calls: the class `kv_store`, of the types that have these calls. A function
naming the struct is about any such type: it takes the type, `__kv_store`, and its calls as
hidden parameters, `{__kv_store : Type} [kv_store __kv_store]`, and the struct's name in it
means that type. `typedef kv_store kv_cache;` in a second header is C's: the same struct, with
more calls. So each header has a root, the first of them, and a function takes one type for all
headers of a root, with the calls of those it names and those its callees take. -/

/-- A header, by its struct. -/
structure CHeader where
  /-- The struct, and the class of the types providing it. -/
  name : Name
  /-- The header it builds on, `typedef base name;`. -/
  base : Option Name := none
  /-- The first header it builds on, or itself: both name the same struct. -/
  root : Name
  /-- Each call's full name, the class's member for it, and its prototype as C text. -/
  calls : Array (Name × Name × String) := #[]

meta instance : Inhabited CHeader := ⟨{ name := .anonymous, root := .anonymous }⟩

/-- The headers, by the names of their structs, a tag among them. -/
meta initialize headerExt :
    Lean.SimplePersistentEnvExtension (Name × CHeader) (Lean.NameMap CHeader) ←
  Lean.registerSimplePersistentEnvExtension {
    addImportedFn := fun es => es.foldl (fun m e => e.foldl (fun m (n, h) => m.insert n h) m) {}
    addEntryFn := fun m (n, h) => m.insert n h }

/-- The header whose struct the constant `n` is, if it is one. -/
meta def header? (env : Environment) (n : Name) : Option CHeader := (headerExt.getState env).find? n

/-- Whether `n` is a call of a header: a prototype in it. -/
meta def isHeaderCall (env : Environment) (n : Name) : Bool :=
  (headerExt.getState env).any fun _ h => h.calls.any (·.1 == n)

/-- The hidden parameter for the struct of the headers of `root`: one name, with the dots of `root`, so
that `a.b` and `a_b` have two. -/
meta def headerVar (root : Name) : Name :=
  .mkSimple s!"__{root.toString (escape := false)}"

/-- The first header of those whose hidden parameter is `x` (`headerVar`), if it is one. -/
meta def structOfVar? (env : Environment) (x : Name) : Option CHeader :=
  ((headerExt.getState env).toList.find? fun (n, h) => h.name == h.root && n == h.name &&
    headerVar h.root == x).map (·.2)

/-- The parameters of `f` that are references. A function's own are declared before it, for its
recursive calls. -/
meta def refsOf (f : Syntax) : Lean.Elab.Term.TermElabM (Array Nat) := do
  let some (.defnInfo d) ← cDecl? f `cRefs | return #[]
  let .lit (.strVal s) := d.value.consumeMData | return #[]
  return ((s.splitOn ",").filterMap String.toNat?).toArray

/-- The number of model parameters of `f`, as `f.cModelParams` records them: declared with its
prototype, or before it, for its recursive calls. -/
meta def modelParamsOf (f : Syntax) : Lean.Elab.Term.TermElabM Nat := do
  let some (.defnInfo d) ← cDecl? f `cModelParams | return 0
  let .lit (.strVal s) := d.value.consumeMData | return 0
  return s.toNat?.getD 0

/-- Whether `CStyle.Ext.Api` is open: whether `cexpr` has its model calls. -/
meta def apiOpen (env : Environment) : Bool :=
  match Parser.getCategory (Parser.parserExtension.getState env).categories `cexpr with
  | some c => c.kinds.contains ``ApiRule.eModelCall
  | none => false

/-- What a model call needs where `CStyle.Ext.Api` is not open. -/
meta def needsApiOpen : String := "a call passing model arguments, `f<...>(...)`, is the API \
  pattern's, which needs `open CStyle.Ext.Api`"

/-- Why a call of `f` passing `n` model arguments is wrong, when `f` has `has` model parameters,
where the API pattern is open (`isOpen`) or not. -/
meta def modelArgsError? (f : Name) (has n : Nat) (isOpen := true) : Option String :=
  if has == n then none
  else if !isOpen && n == 0 then some s!"`{f}` takes {has} model argument{if has == 1 then "" else "s"} \
    first: {needsApiOpen}"
  else if has == 0 then some s!"`{f}` has no model parameters, so `{f}<...>(...)` cannot call it; C's \
    comparisons `a < b > (c)` need parentheses: `(a < b) > (c)`"
  else if n == 0 then some s!"`{f}` takes {has} model argument{if has == 1 then "" else "s"} first: \
    call it `{f}<...>(...)`"
  else some s!"`{f}` takes {has} model argument{if has == 1 then "" else "s"}, not {n}"

/-- `c_notmodel% x`: the variable `x`, the left operand of `<`, which is an error if it is a function
with model parameters: `x<m>(y)` meant as a call. -/
syntax (name := cNotModel) "c_notmodel%" ident (str <|> term:max) : term

/-- `c_notmodel% f e`: `e`, a comparison `f < m` or `(f < m) > (x)`, which is an error if `f` is a
function with model parameters: `f<m>(x)` meant as a call. `c_notmodel% f "msg"`: the error `msg`,
at where the literal is, from translating the comparison, unless that one. -/
@[term_elab cNotModel] meta def elabCNotModel : Lean.Elab.Term.TermElab := fun stx expected? => do
  if (← modelParamsOf stx[1]) > 0 then
    throwErrorAt stx[1] (if apiOpen (← getEnv) then
        s!"`{stx[1].getId}` has model parameters: call it `{stx[1].getId}<...>(...)`"
      else s!"`{stx[1].getId}` has model parameters, and {needsApiOpen}")
  if let some msg := stx[2].isStrLit? then throwErrorAt stx[2] msg
  Lean.Elab.Term.elabTerm stx[2] expected?

/-- `c_modelcheck% f n e`: `e`, a call of `f` passing `n` model arguments, which must be how many
model parameters `f` has. -/
syntax (name := cModelCheckTerm) "c_modelcheck%" ident num term:max : term

@[term_elab cModelCheckTerm] meta def elabCModelCheckTerm : Lean.Elab.Term.TermElab := fun stx expected? => do
  if let some msg := modelArgsError? stx[1].getId (← modelParamsOf stx[1]) (stx[2].isNatLit?.getD 0) then
    throwErrorAt stx[1] msg
  Lean.Elab.Term.elabTerm stx[3] expected?

/-- The static variables whose parameters `f` takes after its model parameters, as `f.cStatics`
records them. -/
meta def staticNamesOf (f : Syntax) : Lean.Elab.Term.TermElabM (Array String) := do
  let some (.defnInfo d) ← cDecl? f `cStatics | return #[]
  let .lit (.strVal s) := d.value.consumeMData | return #[]
  return (s.splitOn ",").toArray.map fun e => (e.splitOn ":").headD e

/-- The type a pointer type `ty` points to (`CPtr`). -/
meta def ptrTarget? (ty : Expr) : Lean.Elab.Term.TermElabM (Option Expr) := do
  let ty ← Lean.Meta.whnfR (← instantiateMVars ty)
  if ty.getAppFn.isMVar then return none
  -- Heap arrays and scalars are never pointers; only applications and constants may be.
  unless ty.getAppFn.isConst do return none
  if ty.isAppOfArity ``Array 1 then return none
  let α ← Lean.Meta.mkFreshTypeMVar
  let cls := mkApp2 (mkConst ``CPtr) ty α
  match ← Lean.Meta.trySynthInstance cls with
  | .some _ => return some (← instantiateMVars α)
  | _ => return none

/-- The element type of a heap array type `ty` (`CHeapArray`). -/
meta def heapArrElem? (ty : Expr) : Lean.Elab.Term.TermElabM (Option Expr) := do
  let ty ← Lean.Meta.whnfR (← instantiateMVars ty)
  unless ty.getAppFn.isConst do return none
  let α ← Lean.Meta.mkFreshTypeMVar
  match ← Lean.Meta.trySynthInstance (mkApp2 (mkConst ``CHeapArray) ty α) with
  | .some _ => return some (← instantiateMVars α)
  | _ => return none

/-- The type of `f`'s explicit parameter `k`, if it does not depend on the others. -/
meta def paramType? (f : Syntax) (k : Nat) : Lean.Elab.Term.TermElabM (Option Expr) := do
  let some n ← (try some <$> Lean.Elab.realizeGlobalConstNoOverloadWithInfo f catch _ => pure none)
    | return none
  let some info := (← getEnv).find? n | return none
  let mut ty := info.type
  let mut j := 0
  repeat
    let .forallE _ d b bi := ty | return none
    if bi.isExplicit then
      if j == k then return if d.hasLooseBVars then none else some d
      j := j + 1
    ty := b
  return none

/-- The element type of `f`'s explicit parameter `k`, if it is an array: whatever storage the
caller has, `σ` with `[CArray σ α]`, for an `α` that does not depend on the other parameters. -/
meta def arrayParamElem? (f : Syntax) (k : Nat) : Lean.Elab.Term.TermElabM (Option Expr) := do
  let some n ← (try some <$> Lean.Elab.realizeGlobalConstNoOverloadWithInfo f catch _ => pure none)
    | return none
  let some info := (← getEnv).find? n | return none
  Lean.Meta.forallTelescope info.type fun xs _ => do
    let explicit ← xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
    let some x := explicit[k]? | return none
    let σ ← Lean.Meta.inferType x
    unless σ.isFVar && xs.contains σ do return none
    for i in xs do
      let t ← Lean.Meta.inferType i
      if t.isAppOfArity ``CArray 2 && t.appFn!.appArg! == σ then
        let α := t.appArg!
        unless α.hasAnyFVar (xs.contains <| .fvar ·) do return some α
    return none

/-- Whether a value of `ty` is one of C's numbers (`arithTy?`), `Bool`, a literal's `Nat`, or a C
struct: one that C does not pass where a pointer is expected. Other types, such as fixed arrays,
may be held by reference. -/
meta def isCValueTy (ty : Expr) : Lean.Elab.Term.TermElabM Bool := do
  let ty ← Lean.Meta.whnfR (← instantiateMVars ty)
  let env ← getEnv
  let value := match ty.getAppFn with
    | .const n _ => [``Bool, ``Nat, ``Int].contains n || env.contains (n ++ `cLayout)
    | _ => false
  return value || (← arithTy? ty).isSome

/-- The parameters of `f` that C declares as pointers or arrays, as `f.cPtrDecls` lists them,
declared before `f` so that its recursive calls see them. -/
meta def ptrDeclsOf (f : Syntax) : Lean.Elab.Term.TermElabM (Array Nat) := do
  let some (.defnInfo d) ← cDecl? f `cPtrDecls | return #[]
  let .lit (.strVal s) := d.value.consumeMData | return #[]
  return ((s.splitOn ",").filterMap String.toNat?).toArray

/-- The parameters of `f` that are pointers, as `f.cPtrParams` lists them, declared before `f`
so that its recursive calls see them. -/
meta def ptrParamsOf (f : Syntax) : Lean.Elab.Term.TermElabM (Array Nat) := do
  let some (.defnInfo d) ← cDecl? f `cPtrParams | return #[]
  let .lit (.strVal s) := d.value.consumeMData | return #[]
  return ((s.splitOn ",").filterMap String.toNat?).toArray

/-- Whether `t`, translated argument `k` of `f`, is `NULL` (`c_null%`) where `f` takes the value
the pointer points to, a number or a C struct, as a parameter C declares a pointer and `f` uses only
through `*p` or `p->x` does: there is no object to pass. A parameter of a pointer type holds `NULL`.
`pt?` is the parameter's type where `f`'s own is not known yet, in its recursive calls. -/
meta def isNullForValue (f : Syntax) (k : Nat) (t : Syntax) (pt? : Option Expr := none) :
    Lean.Elab.Term.TermElabM Bool := do
  unless (unparenTerm t).isOfKind ``cNull do return false
  unless (← ptrDeclsOf f).contains k && !(← ptrParamsOf f).contains k do return false
  let some pt := (← paramType? f k) <|> pt? | return false
  isCValueTy pt

/-- How an error names argument `k` of `f`: by its parameter's name, from `f`'s type, or else by
its position among the C arguments, after the model parameters and static variables. -/
meta def paramText (f : Syntax) : Lean.Elab.Term.TermElabM (Nat → String) := do
  let n ← modelParamsOf f
  let statics ← staticNamesOf f
  -- The parameters' names, from `f`'s type: its explicit binders are its parameters, in order.
  let rec explicit : Expr → Array Name
    | .forallE x _ b bi => (if bi.isExplicit then #[x.eraseMacroScopes] else #[]) ++ explicit b
    | _ => #[]
  let names ← try
      Lean.Elab.Term.withoutErrToSorry do
        let ty ← Lean.Meta.inferType (← Lean.Elab.Term.elabTerm f none)
        pure (explicit (← instantiateMVars ty))
    catch _ => pure #[]
  return fun k => match names[k]? with
    | some x => s!"its parameter `{x}`"
    | none => s!"its argument {k + 1 - n - statics.size}"

/-- The error for argument `k` of a call of `f`, which `f` writes through, where it is not a
reference, so the write cannot go back. -/
meta def refArgError (f : Syntax) (k : Nat) : Lean.Elab.Term.TermElabM String := do
  return s!"`{f.getId.eraseMacroScopes}` writes through {(← paramText f) k}, so the argument for \
    it must be an array or pointer variable, a member or element of one, or an address, `&x`, for \
    the write to go back to"

/-- The error for `NULL` as argument `k` of `f`, where `f` takes the value it points to
(`isNullForValue`). -/
meta def nullArgError (f : Syntax) (k : Nat) : Lean.Elab.Term.TermElabM String := do
  return s!"`{f.getId.eraseMacroScopes}` uses {(← paramText f) k} only for what it points to, so \
    the argument for it cannot be `NULL`"

/-- The error for `NULL` as argument `k` of `f`, where `f` takes a value that C declares as one, a
number or a C struct, not a pointer. -/
meta def nullValueError (f : Syntax) (k : Nat) : Lean.Elab.Term.TermElabM String := do
  return s!"`{f.getId.eraseMacroScopes}` takes {(← paramText f) k} as a value, not a pointer, so \
    the argument for it cannot be `NULL`"

/-- Why the call of `f`, which takes the parameters `refs` by reference, cannot be in an expression
where it is, `place` (see `c_call%`), with the arguments `args`. -/
meta def refCallError (f : Syntax) (refs : Array Nat) (place : String) (args : Array Syntax) :
    Lean.Elab.Term.TermElabM String := do
  let n ← modelParamsOf f
  let statics ← staticNamesOf f
  let param ← paramText f
  let isStatic (k : Nat) := n ≤ k && k < n + statics.size
  let what (k : Nat) := if isStatic k then s!"the static variable `{statics[k - n]!}`"
    else s!"through {param k}"
  let g := f.getId.eraseMacroScopes
  let writes := s!"`{g}` writes {" and ".intercalate (refs.toList.map what)}"
  -- `NULL` where `f` takes what it points to is wrong wherever the call is.
  if let some k ← refs.findM? fun k => do
      pure (!isStatic k) <&&> (args[k]?.elim (pure false) (isNullForValue f k ·)) then
    return ← nullArgError f k
  match placeError? place with
  | some why => return s!"{writes}, so a call of it {why}"
  | none =>
    -- Where calls are made first, a call passing no reference is one whose arguments are wrong
    -- (`notRefsCall`); the static variables the call passes are references. Any other call is in
    -- a position not placed: no argument is blamed.
    if place == "args" then
      if let some k := refs.find? (!isStatic ·) then return ← refArgError f k
    return s!"{writes}, so a call of it can only be a statement, an assignment's value, an \
      initializer or a `return`, or in an `if` or `while` condition, for the writes to go back"

/-- The headers whose structs the function `f` takes any provider of, as `f.cHeaders` records them,
in the order of its hidden parameters. -/
meta def headersOf (f : Syntax) : Lean.Elab.Term.TermElabM (Array CHeader) := do
  if (headerExt.getState (← getEnv)).isEmpty then return #[]
  let some (.defnInfo d) ← cDecl? f `cHeaders | return #[]
  let .lit (.strVal s) := d.value.consumeMData | return #[]
  let env ← getEnv
  return ((s.splitOn ",").filterMap fun n => header? env n.toName).toArray

/-- `f args`, with the caller's hidden parameters `vars` for `f`'s of the same names. -/
meta def callWith (f : Ident) (vars : Array Name) (args : Array Term) : Term :=
  let named := vars.map fun x => Syntax.node .none ``Lean.Parser.Term.namedArgument
    #[mkAtom "(", mkIdent x, mkAtom ":=", mkIdent x, mkAtom ")"]
  if named.isEmpty && args.isEmpty then f else
    ⟨Syntax.node .none ``Lean.Parser.Term.app #[f, mkNullNode (named ++ args.map (·.raw))]⟩

@[term_elab cCall] meta def elabCCall : Lean.Elab.Term.TermElab := fun stx expected? => do
  let refs ← refsOf stx[2]
  -- A call passing `NULL` for every pointer `f` writes through, where the parameter holds it, has
  -- nothing to write back, wherever it is.
  let nothingBack ← refs.allM fun k => do
    let some a := stx[3].getArgs[k]? | return false
    return (unparenTerm a).isOfKind ``cNull && !(← isNullForValue stx[2] k a)
  if !nothingBack then
    throwOnceAt stx[2] (← refCallError stx[2] refs (stx[1].isStrLit?.getD "") stx[3].getArgs)
  let f : Ident := ⟨stx[2]⟩
  let args ← stx[3].getArgs.mapIdxM fun k a => `(c_arg% $f $(Syntax.mkNumLit (toString k)) $(⟨a⟩))
  -- What `f` is about any of is the caller's own, where the caller is about any too.
  let lctx ← getLCtx
  let hs ← headersOf f
  let vars := hs.foldl (init := #[]) fun (acc : Array Name) h =>
    let x := headerVar h.root
    if acc.contains x || (lctx.findFromUserName? x).isNone then acc else acc.push x
  let call := callWith f vars args
  let call ← if refs.isEmpty then pure call else `(c_res% $f $call)
  if hs.isEmpty then return ← Lean.Elab.Term.elabTerm call expected?
  -- After an error in an argument, the class has nothing to go by, which would be one more.
  Lean.Elab.Term.withoutErrToSorry (Lean.Elab.Term.elabTerm call expected?)

/-- The heap arrays of wider scalars kept in a `ByteArray`: the element type, the array's name, the
element's width, the `ByteArray` read and write it uses, and how its value is that read's. -/
meta def typedArrays : List (Name × Name) :=
  [(``UInt16, `U16Array), (``Int16, `I16Array), (``UInt32, `U32Array), (``Int32, `I32Array),
   (``UInt64, `U64Array), (``Int64, `I64Array), (``Float32, `F32Array)]

/-- The type of a heap array of `α`s: one keeping them unboxed where there is one. -/
meta def heapArrTypeOf (α : Expr) : Lean.Meta.MetaM Expr := do
  let t ← Lean.Meta.whnfR (← instantiateMVars α)
  if t.isConstOf ``UInt8 then return mkConst ``ByteArray
  if t.isConstOf ``Int8 then return mkConst `CStyle.Int8Array
  if t.isConstOf ``Float then return mkConst ``FloatArray
  -- Wider scalars, where the compiler can read and write them in a `ByteArray` (`typedArrays`).
  for (elem, arr) in typedArrays do
    if t.isConstOf elem && (← getEnv).contains (`CStyle ++ arr) then return mkConst (`CStyle ++ arr)
  return mkApp (mkConst ``Array [0]) α

/-- `c_heaparr% (T)`: the type of a heap array of `T`s (`heapArrTypeOf`). -/
syntax (name := cHeapArr) "c_heaparr%" "(" term ")" : term

@[term_elab cHeapArr] meta def elabCHeapArr : Lean.Elab.Term.TermElab := fun stx _ => do
  heapArrTypeOf (← Lean.Elab.Term.elabType stx[2])

/-- Whether `ty` is a pointer to an incomplete struct, an opaque handle (`CHandle`). -/
meta def isHandle (ty : Expr) : Lean.Meta.MetaM Bool := do
  let ty ← Lean.Meta.whnfR (← instantiateMVars ty)
  unless ty.getAppFn.isConst do return false
  return (← Lean.Meta.trySynthInstance (mkApp (mkConst ``CHandle) ty)) matches .some _

/-- The type of a pointer to `α`: the struct's own `α.«*»`, or `Option α`. -/
meta def ptrTypeOf (α : Expr) : Lean.Meta.MetaM Expr := do
  if let .const n _ := (← Lean.Meta.whnfR (← instantiateMVars α)).getAppFn then
    if (← getEnv).contains (n ++ `«*») then return mkConst (n ++ `«*»)
  return mkApp (mkConst ``Option [0]) α

/-- `c_isnonnull% p`: whether the pointer `p` is not `NULL`; a heap array, whether it is not empty. -/
syntax (name := cIsNonNull) "c_isnonnull%" term:max : term

@[term_elab cNull] meta def elabCNull : Lean.Elab.Term.TermElab := fun _ expected? => do
  let some ty := expected? | Lean.Elab.Term.tryPostpone; Lean.Elab.Term.elabTerm (← `(CPtr.null)) none
  let ty ← Lean.Meta.whnfR (← instantiateMVars ty)
  if ty.getAppFn.isMVar then Lean.Elab.Term.tryPostpone
  if (← heapArrElem? ty).isSome then return ← Lean.Elab.Term.elabTerm (← `(CHeapArray.zeros 0)) expected?
  if ← isHandle ty then return ← Lean.Elab.Term.elabTerm (← `(CHandle.ofId 0)) expected?
  Lean.Elab.Term.elabTerm (← `(CPtr.null)) expected?

@[term_elab cIsNonNull] meta def elabCIsNonNull : Lean.Elab.Term.TermElab := fun stx expected? => do
  let e ← Lean.Elab.Term.elabTerm stx[1] none
  let ty ← Lean.Meta.whnfR (← instantiateMVars (← Lean.Meta.inferType e))
  if ty.getAppFn.isMVar then Lean.Elab.Term.tryPostpone
  if (← heapArrElem? ty).isSome then
    return ← Lean.Elab.Term.elabTerm (← `(CArray.size $(⟨stx[1]⟩) != 0)) expected?
  if ← isHandle ty then return ← Lean.Elab.Term.elabTerm (← `(CHandle.id $(⟨stx[1]⟩) != 0)) expected?
  Lean.Elab.Term.elabTerm (← `(CPtr.isSome $(⟨stx[1]⟩))) expected?

/-- `c_retty% (T) f g`: the type a `T *` function returns: `Array T` if one of the functions it
returns the result of, `f` or `g`, returns a heap array, otherwise `T *`. -/
syntax (name := cRetTy) "c_retty%" "(" term ")" ident* : term

@[term_elab cRetTy] meta def elabCRetTy : Lean.Elab.Term.TermElab := fun stx _ => do
  let α ← Lean.Elab.Term.elabType stx[2]
  for f in stx[4].getArgs do
    let some n ← (try some <$> Lean.Elab.realizeGlobalConstNoOverloadWithInfo f catch _ => pure none)
      | continue
    let some info := (← getEnv).find? n | continue
    let ty ← Lean.Meta.forallTelescopeReducing info.type fun _ r => do
      -- A function with references returns them after its result.
      let r ← Lean.Meta.whnfR r
      if r.isAppOfArity ``Prod 2 && !(← refsOf f).isEmpty then return r.appFn!.appArg! else return r
    if (← heapArrElem? ty).isSome then return ← heapArrTypeOf α
  ptrTypeOf α

/-- `c_ptrty% (T)`: the type of `T *` (`ptrTypeOf`). -/
syntax (name := cPtrTy) "c_ptrty%" "(" term ")" : term

@[term_elab cPtrTy] meta def elabCPtrTy : Lean.Elab.Term.TermElab := fun stx _ => do
  ptrTypeOf (← Lean.Elab.Term.elabType stx[2])

/-- The incomplete struct `ty` names, if it names one: a type with no values whose pointer is a
handle (`incompleteDecls`). -/
meta def incompleteType? (ty : Expr) : Lean.Meta.MetaM (Option Name) := do
  let .const n _ := (← Lean.Meta.whnfR (← instantiateMVars ty)).getAppFn | return none
  let env ← getEnv
  let some (.inductInfo i) := env.find? n | return none
  return if i.ctors.isEmpty && env.contains (n ++ `«*») then some n else none

/-- `c_complete% (T)`: the type `T`, which must not be an incomplete struct: a variable or an
allocation needs a value of it. -/
syntax (name := cComplete) "c_complete%" "(" term ")" : term

@[term_elab cComplete] meta def elabCComplete : Lean.Elab.Term.TermElab := fun stx _ => do
  let α ← Lean.Elab.Term.elabType stx[2]
  if let some n ← incompleteType? α then
    throwError "`{n}` is an incomplete struct, which has no values: only a pointer to it, a handle, can be declared"
  return α

/-- `c_valty% (T)`: the type of a `T *p` parameter used only through its object: `T`, or for an
incomplete `T`, whose pointer is a handle with no object, the handle `T *`. -/
syntax (name := cValTy) "c_valty%" "(" term ")" : term

@[term_elab cValTy] meta def elabCValTy : Lean.Elab.Term.TermElab := fun stx _ => do
  let α ← Lean.Elab.Term.elabType stx[2]
  let p ← ptrTypeOf α
  if ← isHandle p then return p
  return α

/-- The new value of a reference after a call, `new`, for where `old` was: into the object `old`
points to, when the callee took the value; the object's value, when it took a pointer. -/
meta def refValue (old : Term) (new : Term) (expected? : Option Expr) : Lean.Elab.Term.TermElabM Expr := do
  let oldE ← Lean.Elab.Term.elabTerm old none
  let newE ← Lean.Elab.Term.elabTerm new none
  let oldTy ← instantiateMVars (← Lean.Meta.inferType oldE)
  let newTy ← instantiateMVars (← Lean.Meta.inferType newE)
  -- The variable's type may not be known yet, inside an update's `fun old => ...`.
  if (← Lean.Meta.whnfR oldTy).getAppFn.isMVar || (← Lean.Meta.whnfR newTy).getAppFn.isMVar then
    Lean.Elab.Term.tryPostpone
  let (o, n) := ((← ptrTarget? oldTy).isSome, (← ptrTarget? newTy).isSome)
  if o && !n then
    return ← Lean.Elab.Term.elabTerm (← `(CPtr.modify $old (fun _ => $new))) expected?
  if n && !o then
    return ← Lean.Elab.Term.elabTerm (← `(CPtr.get $new)) expected?
  Lean.Elab.Term.elabTerm new expected?

/-- The term reading reference `k` of the call `r` of `f`, whose references are `refs`. -/
meta def refTerm (refs : Array Nat) (j : Nat) (r : Term) : Lean.Elab.Term.TermElabM Term := do
  let mut t ← `(($r).2)
  for _ in [0:j] do t ← `(($t).2)
  if j + 1 < refs.size then t ← `(($t).1)
  return t

@[term_elab cRefBack] meta def elabCRefBack : Lean.Elab.Term.TermElab := fun stx expected? => do
  let refs ← refsOf stx[1]
  let k := stx[2].isNatLit?.getD 0
  let some j := refs.idxOf? k | throwErrorAt stx[1] "argument {k + 1} of `{stx[1]}` is not a pointer"
  refValue ⟨stx[4]⟩ (← refTerm refs j ⟨stx[3]⟩) expected?

@[term_elab cIfTake] meta def elabCIfTake : Lean.Elab.Term.TermElab := fun stx expected? => do
  let k := stx[2].isNatLit?.getD 0
  let part ← Lean.Elab.Term.elabTerm stx[3] none
  let ty ← instantiateMVars (← Lean.Meta.inferType part)
  if (← Lean.Meta.whnfR ty).getAppFn.isMVar then Lean.Elab.Term.tryPostpone
  let env ← getEnv
  let isPtr := (← ptrTarget? ty).isSome
  let whnf ← Lean.Meta.whnfR ty
  let byRef := isPtr || (← heapArrElem? whnf).isSome ||
    match whnf.getAppFn with
    | .const n _ => isStructure env n && !env.contains (n ++ `cLayout)
    | _ => false
  -- Taken only when the callee takes it as it is: a pointer for a pointer. One that takes the
  -- value of a pointer is given a copy, which goes back into the object.
  let sameKind := isPtr == (← ptrParamsOf stx[1]).contains k
  let take := byRef && sameKind && (← refsOf stx[1]).contains k
  Lean.Elab.Term.elabTerm (if take then stx[5] else stx[4]) expected?

@[term_elab cIfRef] meta def elabCIfRef : Lean.Elab.Term.TermElab := fun stx expected? => do
  let k := stx[2].isNatLit?.getD 0
  Lean.Elab.Term.elabTerm (if (← refsOf stx[1]).contains k then stx[4] else stx[3]) expected?

/-- The text of the tokens of `s`, without whitespace. -/
meta partial def tokenText (s : Syntax) : String :=
  match s with
  | .ident _ _ n _ => n.toString
  | .atom _ v => v
  | .node _ _ args => args.foldl (· ++ tokenText ·) ""
  | .missing => ""

/-- Whether `a`, an argument of a call of `f`, is a static variable `f` uses, which the call passes
at `f`'s own position. -/
meta def isStaticArg (f a : Syntax) : Bool :=
  a.isOfKind ``eVar && a[0].getPos?.isSome && a[0].getPos? == f.getPos?

/-- `c_alias% f j k "how" (m*) a b`: `()`, for a call of `f` whose arguments `j` and `k`, `a` and
`b`, reach the same object, which is an error if `f` writes through either. `how` says how they
overlap: `static`, a static variable `f` uses and a pointer to it; `within`, one within the other;
`maybe`, elements whose indexes may be equal; `union`, different members of the object `u` reads,
which overlap if it is a union. Each of `m`, a member passed without `&`, reaches the
object only if `f` declares that parameter a pointer or an array: as any other value, it is
otherwise copied when the call is made, as C copies it. -/
syntax (name := cAlias) "c_alias%" ident num num str "(" num* ")" cexpr cexpr (term:max)? : term

/-- Whether the value `e` is a C union, or points to one: its type's layout (`T.cLayout`, whose
first line is `Layout.encode`'s `size align isUnion repr`) says so. -/
meta def isUnionValue (e : Syntax) : Lean.Elab.Term.TermElabM Bool := do
  let v ← Lean.Elab.Term.withSynthesize (Lean.Elab.Term.elabTerm e none)
  let ty ← instantiateMVars (← Lean.Meta.inferType v)
  let ty ← Lean.Meta.whnfR ((← ptrTarget? ty).getD ty)
  let some n := ty.getAppFn.constName? | return false
  let some (.defnInfo d) := (← getEnv).find? (n ++ `cLayout) | return false
  let .lit (.strVal s) := d.value.consumeMData | return false
  let fields := ((s.splitOn "\n").head?.getD "").splitOn " "
  return fields[2]? == some "true"

/-- The text of a piece of syntax as written in the source. -/
meta def sourceText : Lean.Elab.Term.TermElabM (Syntax → String) := do
  let source := (← getFileMap).source
  return fun a => match a.getPos?, a.getTailPos? with
    | some p, some e => p.extract source e
    | _, _ => tokenText a

@[term_elab cAlias] meta def elabCAlias : Lean.Elab.Term.TermElab := fun stx _ => do
  let refs ← refsOf stx[1]
  let decls ← ptrDeclsOf stx[1]
  let byValue := stx[6].getArgs.any fun m => !decls.contains (m.isNatLit?.getD 0)
  unless !byValue && [stx[2], stx[3]].any fun k => refs.contains (k.isNatLit?.getD 0) do
    return .const ``Unit.unit []
  let how := stx[4].isStrLit?.getD ""
  if how == "union" then
    -- Read for its type only, where nothing has been taken from it yet.
    let some u := stx[10].getOptional? | return .const ``Unit.unit []
    let saved ← saveState
    let isUnion ← try isUnionValue u catch _ => pure false
    saved.restore
    unless isUnion do return .const ``Unit.unit []
  -- The arguments as written, before static variables became parameters.
  let text ← sourceText
  let (f, a, b) := (stx[1].getId, text stx[8], text stx[9])
  let tail := "a write through one would not be seen through the other"
  let msg := match how with
    | "static" => s!"`{f}` uses the static variable `{tokenText stx[8]}`, so it cannot also be passed a pointer \
      to it where it writes either: the two would be separate, and {tail}"
    | "maybe" => s!"`{b}` and `{a}`, both passed to `{f}`, which writes through one of them, may \
      be the same element: their indexes may be equal, and {tail}. Copy the elements to locals, \
      pass those, and store them back"
    | "union" => s!"`{b}` and `{a}`, both passed to `{f}`, which writes through one of them, are \
      members of one union, which share its storage: {tail}"
    | _ =>
      let what := if a == b then s!"`{b}` is passed to `{f}` twice"
        else s!"`{b}` overlaps `{a}`, both passed to `{f}`"
      s!"{what}, which writes through one of them: arguments passed by pointer must not overlap, \
        since {tail}"
  throwErrorAt stx[9] msg

/-- `c_order% f j g k a b`: `()`, for calls of `f` and `g` in different arguments of one call,
whose arguments `j`, `a`, and `k`, `b`, reach the same object, which is an error if either call
writes through its argument: C leaves open which of the two calls is made first, and GCC and Clang
make them in different orders. -/
syntax (name := cOrder) "c_order%" ident num ident num cexpr cexpr : term

@[term_elab cOrder] meta def elabCOrder : Lean.Elab.Term.TermElab := fun stx _ => do
  let writes (f k : Syntax) := return (← refsOf f).contains (k.isNatLit?.getD 0)
  unless (← writes stx[1] stx[2]) || (← writes stx[3] stx[4]) do return .const ``Unit.unit []
  let text ← sourceText
  throwErrorAt stx[6] s!"`{text stx[5]}`, passed to `{stx[1].getId}`, and `{text stx[6]}`, passed \
    to `{stx[3].getId}`, in different arguments of one call, reach the same object, which one of the \
    calls writes through: C leaves open which argument is computed first, and GCC and Clang differ. \
    Make the calls in separate statements"

/-- `c_readorder% f k a r`: `()`, for a call of `f` passed `a` as its argument `k`, and `r`, which
another operand or argument reads and which overlaps what `a` reaches; an error if `f` writes
through `a`: C leaves open whether `r` is read before or after the call. `c_readorder% f k a r u`:
`r` and `a` are different members of the object `u`, which overlap only if it is a union. -/
syntax (name := cReadOrder) "c_readorder%" ident num cexpr cexpr (term:max)? : term

@[term_elab cReadOrder] meta def elabCReadOrder : Lean.Elab.Term.TermElab := fun stx _ => do
  unless (← refsOf stx[1]).contains (stx[2].isNatLit?.getD 0) do return .const ``Unit.unit []
  let union := stx[5].getOptional?.isSome
  if let some u := stx[5].getOptional? then
    -- Read for its type only, as for `c_alias%`.
    let saved ← saveState
    let isUnion ← try isUnionValue u catch _ => pure false
    saved.restore
    unless isUnion do return .const ``Unit.unit []
  let text ← sourceText
  let (f, a, r) := (stx[1].getId, stx[3], text stx[4])
  let what := if isStaticArg stx[1] a then s!"the static variable `{tokenText a}`"
    else if union then s!"through `{text a}`, in the same union"
    else s!"through `{text a}`"
  throwErrorAt stx[4] s!"`{r}` is read beside the call of `{f}`, which writes {what}: C leaves open \
    which comes first. Make the call, or the read, in a statement of its own"

@[term_elab cRes] meta def elabCRes : Lean.Elab.Term.TermElab := fun stx expected? => do
  let r : Term := ⟨stx[2]⟩
  if (← refsOf stx[1]).isEmpty then Lean.Elab.Term.elabTerm r expected?
  else Lean.Elab.Term.elabTerm (← `(($r).1)) expected?

@[term_elab cRef] meta def elabCRef : Lean.Elab.Term.TermElab := fun stx expected? => do
  let refs ← refsOf stx[1]
  let k := stx[2].isNatLit?.getD 0
  match refs.idxOf? k, stx[4].getOptional? with
  | some j, some x => refValue ⟨x⟩ (← refTerm refs j ⟨stx[3]⟩) expected?
  | some j, none => Lean.Elab.Term.elabTerm (← refTerm refs j ⟨stx[3]⟩) expected?
  | none, some x => Lean.Elab.Term.elabTerm x expected?
  | none, none => throwErrorAt stx[1] "argument {k + 1} of `{stx[1]}` is not a pointer"

/-- The root of the headers `hs`, which `f` is about any provider of, whose struct `f`'s parameter `k` is
or holds, if it is one, and whether it is the struct itself. -/
meta def structParam? (f : Syntax) (k : Nat) (hs : Array CHeader) :
    Lean.Elab.Term.TermElabM (Option (Name × Bool)) := do
  let some n ← (try some <$> Lean.Elab.realizeGlobalConstNoOverloadWithInfo f catch _ => pure none)
    | return none
  let some info := (← getEnv).find? n | return none
  Lean.Meta.forallTelescope info.type fun xs _ => do
    let explicit ← xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
    let some x := explicit[k]? | return none
    let t ← Lean.Meta.inferType x
    hs.findSomeM? fun h => do
      for i in xs do
        let .app (.const c _) a ← Lean.Meta.inferType i | continue
        if c == h.name && t.containsFVar a.fvarId! then return some (h.root, t == a)
      return none

/-- Checks that an argument of the type `ty` is one for a parameter of `f` that is the struct `root` of
`hs`: it has to be the caller's own provider, if the caller is about any too, and a provider otherwise.
Lean's errors would name the hidden parameter and the class. -/
meta def checkProvided (f : Syntax) (root : Name) (hs : Array CHeader) (ty : Expr) :
    Lean.Elab.Term.TermElabM Unit := do
  let ty ← instantiateMVars ((← ptrTarget? ty).getD ty)
  if ty.hasMVar then return
  if let some own := (← getLCtx).findFromUserName? (headerVar root) then
    unless ← Lean.Meta.isDefEq ty own.toExpr do
      -- Another header's struct is a hidden parameter too.
      let other? ← if ty.isFVar then pure (structOfVar? (← getEnv) (← ty.fvarId!.getUserName))
        else pure none
      let shown := (other?.map fun h => m!"{h.name}").getD m!"{ty}"
      throwError "this function is about any `{root}`, so what it passes to `{f.getId}` here has to be \
        its own `{root}`, not a `{shown}`"
  else
    for h in hs do
      if h.root == root then
        if (← Lean.Meta.trySynthInstance (mkApp (mkConst h.name) ty)) matches .none then
          throwError "`{f.getId}` is about any `{h.name}`, and `{ty}` does not provide that: it needs \
            `#provide {h.name} with {ty}`"

/-- `c_arg%`, with `check` for the argument where it is elaborated without the parameter's type, which it
is not of. -/
meta def elabArgWith (check : Expr → Lean.Elab.Term.TermElabM Unit) (stx : Syntax) (expected? : Option Expr) :
    Lean.Elab.Term.TermElabM Expr := do
  let e : Term := ⟨stx[3]⟩
  let k := stx[2].isNatLit?.getD 0
  -- A function's own recursive calls see its type only as expected.
  let pt? ← match ← paramType? stx[1] k with
    | some pt => pure (some pt)
    | none =>
      -- `NULL` for an array, whose storage is the caller's, is an empty heap array (`c_null%`).
      if (unparenTerm e).isOfKind ``cNull then
        match ← arrayParamElem? stx[1] k with
        | some α => pure (some (← heapArrTypeOf α))
        | none => pure expected?
      else pure expected?
  let some pt := pt? | Lean.Elab.Term.elabTerm e expected?
  let pt ← instantiateMVars pt
  if (← Lean.Meta.whnfR pt).getAppFn.isMVar then return ← Lean.Elab.Term.elabTerm e expected?
  -- `NULL` where `f` only reads through the pointer, as where it writes through it, or where it
  -- takes a value.
  if (unparenTerm e).isOfKind ``cNull then
    if ← isNullForValue stx[1] k e pt then throwError (← nullArgError stx[1] k)
    if !(← ptrDeclsOf stx[1]).contains k then
      if ← isCValueTy pt then throwError (← nullValueError stx[1] k)
  -- Most arguments are of the parameter's type, and literals need it.
  let saved ← saveState
  let err ← try
    -- Only the argument's own pending elaboration is settled: others wait for their types.
    return ← Lean.Elab.Term.withoutErrToSorry do
      Lean.Elab.Term.withSynthesize (Lean.Elab.Term.elabTermEnsuringType e pt)
  catch ex => saved.restore; pure ex
  let v ← Lean.Elab.Term.withSynthesize (Lean.Elab.Term.elabTerm e none)
  check v
  let ty ← instantiateMVars (← Lean.Meta.inferType v)
  let (p, a) := ((← ptrTarget? pt).isSome, (← ptrTarget? ty).isSome)
  if p && !a && !(← Lean.Meta.whnfR ty).getAppFn.isMVar then
    return ← Lean.Elab.Term.elabTermEnsuringType (← `(CPtr.new $e)) pt
  if a && !p then
    return ← Lean.Elab.Term.elabTermEnsuringType (← `(CPtr.get $e)) pt
  -- Neither a pointer for a value nor a value for a pointer: why it is not of the parameter's
  -- type, such as a conversion that changes values (`c_store%`), is the error, unless elaborating
  -- it alone reported one.
  try Lean.Elab.Term.ensureHasType expected? v
  catch ex => throw (if (← instantiateMVars v).hasSyntheticSorry then ex else err)

@[term_elab cArg] meta def elabCArg : Lean.Elab.Term.TermElab := fun stx expected? => do
  let hs ← headersOf stx[1]
  if hs.isEmpty then return ← elabArgWith (fun _ => pure ()) stx expected?
  let k := stx[2].isNatLit?.getD 0
  let some (root, isStruct) ← structParam? stx[1] k hs | elabArgWith (fun _ => pure ()) stx expected?
  let e := unparenTerm stx[3]
  if isStruct && e.isOfKind ``cNull then throwError (← nullArgError stx[1] k)
  if isStruct && e.isOfKind ``cIntLit then
    throwError "`{stx[1].getId.eraseMacroScopes}` takes a `{root}` here, not a number"
  let saved ← saveState
  -- The parameter's type stays unknown after an error, or Lean reports that it is no provider.
  let check (v : Expr) := do
    try checkProvided stx[1] root hs (← instantiateMVars (← Lean.Meta.inferType v))
    catch ex => saved.restore; throw ex
  -- Of the argument as it is elaborated anyway: once more at each level of nested calls is 2ⁿ times.
  let v ← elabArgWith check stx expected?
  check v
  return v

@[term_elab cValArg] meta def elabCValArg : Lean.Elab.Term.TermElab := fun stx expected? => do
  let f : Ident := ⟨stx[1]⟩
  let k := stx[2].isNatLit?.getD 0
  if (← refsOf f).contains k then
    if ← isNullForValue f k stx[3] then throwError (← nullArgError f k)
    -- Elaborated alone, a pointer or an array is of its own type.
    let saved ← saveState
    let ty? ← try
        Lean.Elab.Term.withoutErrToSorry do
          let v ← Lean.Elab.Term.withSynthesize (Lean.Elab.Term.elabTerm stx[3] none)
          pure (some (← Lean.Meta.whnfR (← instantiateMVars (← Lean.Meta.inferType v))))
      catch _ => pure none
    saved.restore
    if let some ty := ty? then
      if ← isCValueTy ty then throwError (← refArgError f k)
  Lean.Elab.Term.elabTerm (← `(c_arg% $f $(⟨stx[2]⟩) $(⟨stx[3]⟩))) expected?

@[term_elab cMemberArg] meta def elabCMemberArg : Lean.Elab.Term.TermElab := fun stx expected? => do
  let v ← Lean.Elab.Term.elabTerm stx[3] expected?
  let ty ← Lean.Meta.whnfR (← instantiateMVars (← Lean.Meta.inferType v))
  if ty.getAppFn.isMVar then Lean.Elab.Term.tryPostpone
  if (← refsOf stx[1]).contains (stx[2].isNatLit?.getD 0) && (← isCValueTy ty) then
    throwError (← refArgError stx[1] (stx[2].isNatLit?.getD 0))
  return v

@[term_elab cPtr] meta def elabCPtr : Lean.Elab.Term.TermElab := fun stx expected? => do
  let α ← Lean.Elab.Term.elabType stx[2]
  let pty ← ptrTypeOf α
  -- A pointer, or `NULL`, which needs the type; otherwise a heap array.
  let saved ← saveState
  try
    return ← Lean.Elab.Term.withoutErrToSorry do
      Lean.Elab.Term.withSynthesize (Lean.Elab.Term.elabTermEnsuringType stx[4] pty)
  catch _ => saved.restore
  let v ← Lean.Elab.Term.withSynthesize (Lean.Elab.Term.elabTerm stx[4] none)
  let ty ← Lean.Meta.whnfR (← instantiateMVars (← Lean.Meta.inferType v))
  if let some elem ← heapArrElem? ty then
    unless ← Lean.Meta.isDefEq elem α do
      throwErrorAt stx[4] "a `{α} *` cannot hold an array of `{elem}`"
    return v
  let v ← Lean.Elab.Term.ensureHasType pty v
  Lean.Elab.Term.ensureHasType expected? v

/-- Proves that a C function's recursive calls decrease, for a recursive function declared total
(CStyle.Termination). -/
syntax (name := cDecreasing) "c_decreasing" : tactic

/-- `cstyle_total% total partial`: the function `total`, a `def` whose recursion `c_decreasing`
proves ends, or if it cannot, `partial`, the same function as a `partial def`. -/
syntax (name := cTotal) "cstyle_total%" command command : command

/-- `cstyle_unboxed% structure ...`: the structure, marked `[unboxed_struct]` when the compiler has
that attribute, which keeps it as a value with C's layout. -/
syntax (name := cUnboxed) "cstyle_unboxed%" command : command

/-- `cstyle_fixed_array% (T) (n)`: declares the fixed array of `n : Nat` elements of `T` that local
arrays `T a[n]` use, when the compiler keeps such arrays as their elements' bytes
(`@[unboxed_array]`); otherwise nothing, and they are `Array`s. -/
syntax (name := cFixedArrayCmd) "cstyle_fixed_array%" term:max term:max : command
/-- `c_arrty% (T) (n)`: the type of a local array of `n` `T`s: the fixed array, or `Array T`. -/
syntax (name := cArrTy) "c_arrty%" term:max term:max : term
/-- `c_arrmk% (T) (n) xs`: the local array of `n` `T`s holding the `Array` `xs`. -/
syntax (name := cArrMk) "c_arrmk%" term:max term:max term:max : term

syntax cpathStep := ("." ident) <|> ("[" term "]") <|> "^"
syntax (name := cPath) "c_path%" term:max cpathStep* : term
syntax (name := cUpdate) "c_update%" term:max cpathStep* " with " term : term

/-! ## Translation -/

/-- A scalar type's Lean name, and its size in bits on the supported targets. -/
meta def scalarInfo : String → Option (Name × Option Nat)
  | "void" => some (``void, none)
  | "bool" => some (``Bool, some 8)
  | "uint8_t" => some (``uint8_t, some 8)
  | "uint16_t" => some (``uint16_t, some 16)
  | "uint32_t" => some (``uint32_t, some 32)
  | "uint64_t" => some (``uint64_t, some 64)
  | "int8_t" => some (``int8_t, some 8)
  | "int16_t" => some (``int16_t, some 16)
  | "int32_t" => some (``int32_t, some 32)
  | "int64_t" => some (``int64_t, some 64)
  | "size_t" => some (``size_t, some 64)
  | "ssize_t" => some (``ssize_t, some 64)
  | "uintptr_t" => some (``uintptr_t, some 64)
  | "float" => some (``float, some 32)
  | "double" => some (``double, some 64)
  -- C's integer types, by their size on the supported targets. `char` is signed, as on x86-64 and
  -- macOS (it is unsigned on Linux for ARM64).
  | "char" => some (``int8_t, some 8)
  | "short" => some (``int16_t, some 16)
  | "int" => some (``int32_t, some 32)
  | "long" => some (``int64_t, some 64)
  | "unsigned" => some (``uint32_t, some 32)
  | "signed" => some (``int32_t, some 32)
  | _ => none

/-- The fixed-width type of a C integer type spelled in words, e.g. `unsigned long` is
`uint64_t`. -/
meta def wordsType (words : List String) : Option String :=
  let unsigned := words.contains "unsigned"
  let base := words.filter fun w => w != "unsigned" && w != "signed"
  let bits := match base with
    | ["char"] => some 8
    | ["short"] | ["short", "int"] => some 16
    | [] | ["int"] => some 32
    | ["long"] | ["long", "int"] | ["long", "long"] | ["long", "long", "int"] => some 64
    | _ => none
  bits.map fun b => s!"{if unsigned then "u" else ""}int{b}_t"

/-- The C scalar type `t` names directly, e.g. `"uint32_t"`. -/
meta def scalarName? (t : TSyntax `ctype) : Option String :=
  if t.raw.isOfKind ``tyWords then
    let atoms := t.raw.getArgs.toList.flatMap fun a =>
      if a.isAtom then [a.getAtomVal] else a.getArgs.toList.flatMap fun b =>
        if b.isAtom then [b.getAtomVal] else b.getArgs.toList.map (·.getAtomVal)
    wordsType (atoms.filter (· != ""))
  else if t.raw.isOfKind ``tyName then
    match t.raw[0].getId with
    | .str .anonymous s => if (scalarInfo s).isSome then some s else none
    | _ => none
  else none

/-- The first token in `s`. -/
meta partial def firstAtom? (s : Syntax) : Option String :=
  if s.isAtom then some s.getAtomVal else s.getArgs.findSome? firstAtom?

/-- The keyword a type is spelled with, `struct`, `union` or `enum`, or `""` for none. -/
meta def typeKeyword (t : TSyntax `ctype) : String :=
  if t.raw.isOfKind ``tyStruct then (firstAtom? t.raw[0]).getD "struct"
  else if t.raw.isOfKind ``tyEnum then "enum"
  else ""

meta def transType (t : TSyntax `ctype) : MacroM Term := do
  if let some s := scalarName? t then
    if let some (n, _) := scalarInfo s then
      return mkCIdentFrom t n
  -- A typedef, struct or enum is a Lean type of that name, spelled as C allows.
  let x : Ident := ⟨t.raw[if t.raw.isOfKind ``tyName then 0 else 1]⟩
  `(c_type% $(Syntax.mkStrLit (typeKeyword t)) $x)

/-! ### Spelling types as C does

C names a struct, union or enum by its tag with the keyword, `struct Point`, and by a `typedef`
name without one. Each such name `X` records how C may spell it in `X.cSpelling`: `"struct"`,
`"union"`, `"enum"`, `"typedef"`, or a tag that is also the typedef name, `"struct,typedef"`. A
name without the record, such as `uint32_t` or a Lean type, is spelled bare. -/

/-- The declaration recording how C may spell the type `name`. -/
meta def spellingCmd [Monad m] [MonadQuotation m] (name : Ident) (spellings : List String) :
    m (TSyntax `command) :=
  `(command| @[expose] public def $(mkIdentFrom name (name.getId ++ `cSpelling)) : String :=
      $(Syntax.mkStrLit (",".intercalate spellings)))

/-- Checks that `kw n` (or bare `n`, for `kw = ""`) is how C spells the type `full` names. -/
meta def checkSpelling [Monad m] [MonadEnv m] [MonadError m] (ref : Syntax) (kw : String)
    (n full : Name) : m Unit := do
  let spellings := match (← getEnv).find? (full ++ `cSpelling) with
    | some (.defnInfo d) => match d.value.consumeMData with
      | .lit (.strVal s) => some (s.splitOn ",")
      | _ => none
    | _ => none
  match spellings, kw with
  | none, "" => pure ()
  | none, _ => throwErrorAt ref "`{n}` is not a {kw}; write `{n}`"
  | some ss, "" =>
    unless ss.contains "typedef" do
      let article := if ss.head! == "enum" then "an" else "a"
      throwErrorAt ref "write `{ss.head!} {n}`: `{n}` is {article} {ss.head!} tag, not a `typedef` name"
  | some ss, _ =>
    unless ss.contains kw do
      match ss.filter (· != "typedef") with
      | other :: _ =>
        let article := if other == "enum" then "an" else "a"
        throwErrorAt ref "`{n}` is {article} {other}: write `{other} {n}`"
      | [] => throwErrorAt ref "`{n}` is a `typedef` name: write `{n}` without `{kw}`"


@[term_elab cType] meta def elabCType : Lean.Elab.Term.TermElab := fun stx _ => do
  let some kw := stx[1].isStrLit? | Lean.Elab.throwUnsupportedSyntax
  let x := stx[2]
  if let some full ← (try some <$> Lean.Elab.realizeGlobalConstNoOverloadWithInfo x catch _ => pure none) then
    checkSpelling x kw x.getId full
    if let some h := header? (← getEnv) full then
      throwErrorAt x "`{h.name}` is the struct of a header, which each provider decides: only a \
        function can name it"
  Lean.Elab.Term.elabType x


/-- `c_init% (T) [a, b]`: the struct `T` with its members, in order, set to `a`, `b`. -/
syntax (name := cInit) "c_init%" "(" term ")" "[" term,* "]" : term

@[term_elab cPInit] meta def elabCPInit : Lean.Elab.Term.TermElab := fun stx expected? => do
  let ty ← Lean.Elab.Term.tryPostponeIfHasMVars expected? "a nested initializer needs its member's type"
  let vals : Array Term := stx[2].getSepArgs.map (⟨·⟩)
  Lean.Elab.Term.elabTerm (← `(c_init% ($(← Lean.Elab.Term.exprToSyntax ty)) [$vals,*])) expected?


/-- Whether `t` is `float` or `double`, which have no decidable equality. -/
meta def isFloatType (t : TSyntax `ctype) : Bool :=
  scalarName? t == some "float" || scalarName? t == some "double"

/-- The operator of a binary C expression. -/
meta def binaryOp? (e : TSyntax `cexpr) : Option String :=
  if e.raw.getNumArgs == 3 && e.raw[1].isAtom && !e.raw.isOfKind ``eMember && !e.raw.isOfKind ``eParen then
    some e.raw[1].getAtomVal
  else
    none

/-- Operators whose result is already a `Bool`. -/
meta def boolOps : List String := ["<", "<=", ">", ">=", "==", "!=", "&&", "||"]

meta def transBinary (op : String) (a b : Term) : MacroM Term :=
  return withOpFacts (← `(c_arith% $(Syntax.mkStrLit op) $a $b))

meta def modifyName (field : Ident) : Ident :=
  mkIdentFrom field (.mkSimple s!"modify_{field.getId}")

/-- `s` with each C name (`cname`) an identifier, a reserved word one of that name. The
translation works on identifiers. -/
meta partial def normalizeNames (s : Syntax) : Syntax :=
  if s.isOfKind ``cnameId then s[0]
  else if s.isOfKind ``cnameKw then
    let a := if s[0].isAtom then s[0] else s[0][0]
    mkIdentFrom s (.mkSimple a.getAtomVal)
  else match s with
    | .node info k args => .node info k (args.map normalizeNames)
    | _ => s

/-- The variable `x`, as `eVar` translates it: `s.a.b` is a path, read where it is. -/
meta def varTerm (x : Syntax) : MacroM Term :=
  if x.getId.components.length > 1 then `(c_path% $(⟨x⟩)) else pure ⟨x⟩

meta partial def unparen (e : Syntax) : Syntax := if e.isOfKind ``eParen then unparen e[1] else e

/-- The call `assert(...)`, if the statement `s` is one. -/
meta def assertCall? (s : Syntax) : Option Syntax := do
  guard (s.isOfKind ``sExpr)
  let e := unparen s[0]
  guard (e.isOfKind ``eCall && e[0].getId == `assert)
  return e

/-- The condition of `assert(c);`, the statement `s`. -/
meta def assertCond? (s : Syntax) : Option Syntax := do
  let [c] := (← assertCall? s)[2].getSepArgs.toList | none
  return c

/-- An `assert` in the body `b` that is not one of the statements it begins with. -/
meta partial def misplacedAssert? (b : Syntax) : Option Syntax :=
  let rest := b[1].getArgs.toList.dropWhile (assertCall? · |>.isSome)
  rest.findSome? go
where
  go (s : Syntax) : Option Syntax :=
    if s.isOfKind ``eCall && s[0].getId == `assert then some s else s.getArgs.findSome? go

/-- The variable a path of members, subscripts and dereferences starts from. -/
meta partial def pathRoot? (e : Syntax) : Option Name :=
  match e.getKind with
  | ``eVar => e[0].getId.components.head?
  | ``eArrow | ``eMember | ``eIndex => pathRoot? e[0]
  | ``eDeref | ``eParen => pathRoot? e[1]
  | _ => none

/-- `t`, the translation of the C expression `e`, as a value stored: `c_store% t` (see `c_store%`)
where `e` is a value that may need converting, a variable, a call, a member, an element, a cast or
a suffixed literal; `t` itself otherwise. A literal and an operator's result convert by
themselves, and a pointer or `NULL` does not convert. -/
meta partial def storedAs (e : Syntax) (t : Term) : MacroM Term :=
  let e := unparen e
  let kinds := [``eVar, ``eCall, ``ApiRule.eModelCall, ``eIndex, ``eMember, ``eArrow, ``eDeref,
    ``eCast, ``eSuffixed]
  -- `(x) - y`, a cast or a difference, is left to its translation.
  if !kinds.any e.isOfKind || (e.isOfKind ``eVar && e[0].getId == `NULL) ||
      t.raw.isOfKind ``cFirst then
    pure t
  -- `(x)` translates to `(x)`, and stores as `x` does. An error converting it is at the value.
  else if (unparenTerm t).isIdent then withRef e `(c_store% $(⟨unparenTerm t⟩):ident)
  else withRef e `(c_store% ($t))

/-- Whether `e` is `NULL`. -/
meta partial def isNull (e : Syntax) : Bool :=
  if e.isOfKind ``eParen then isNull e[1] else e.isOfKind ``eVar && e[0].getId == `NULL

/-- `sizeof(T)` or `sizeof(T *)`, which also parses as a call of a function named `sizeof`. -/
meta partial def sizeofType? (e : Syntax) : Option Syntax :=
  if e.isOfKind ``eParen then sizeofType? e[1]
  else if e.isOfKind choiceKind then e.getArgs.findSome? sizeofType?
  else if e.isOfKind ``eSizeof then some e else none

/-- `f<a>(x)`, a call passing model arguments, as the call `f(a, x)`: a function takes its model
parameters first. -/
meta def modelCallAsCall (e : Syntax) : Syntax :=
  let args := e[2].getSepArgs ++ e[5].getSepArgs
  Syntax.node .none ``eCall #[e[0], mkAtomFrom e[4] "(", mkNullNode (mkSepArray args (mkAtom ",")),
    mkAtomFrom e[6] ")"]

/-- The call `e`, where calls passing references are made first, marked as passing none: none of
its arguments is `&x`, an array or pointer variable or a member. If its callee writes through one,
that argument is what is wrong (`c_call% "args"`). The mark is an empty last part. -/
meta def notRefsCall (e : Syntax) : Syntax :=
  if e.getNumArgs == 4 then e.setArgs (e.getArgs.push (mkAtom "")) else e

/-- The argument `a` as the call uses it: without parentheses, also around the operand of `&`. -/
meta def callArg (a : Syntax) : Syntax :=
  let a := unparen a
  if a.isOfKind ``eAddr then a.setArg 1 (unparen a[1]) else a

mutual

/-- `{ .x = 1, .y = 2 }` of type `ty`: the default value, with the members given. -/
meta partial def designatedInit (ty : Term) (inits : Array Syntax) : MacroM Term := do
  let mut acc ← `((default : $ty))
  for init in inits do
    acc ← `($acc |>.$(modifyName ⟨init[1]⟩):ident (fun _ => $(← fieldInitValue init[3])))
  return acc

/-- The value of `.x = v` in a designated initializer; `v` may itself be `{ .y = w, ... }`, whose
type the member's gives. -/
meta partial def fieldInitValue (v : Syntax) : MacroM Term := do
  if v.isOfKind ``eBraceInit then
    let names : Array Ident := v[1].getSepArgs.map (⟨·[1]⟩)
    let vals ← v[1].getSepArgs.mapM fun i => fieldInitValue i[3]
    `(c_dinit% [$[$names := $vals],*])
  else storedAs v (← transExpr ⟨v⟩)

/-- The factors of a product `a * b * c`. -/
meta partial def productFactors (e : Syntax) : Array Syntax :=
  if binaryOp? ⟨e⟩ == some "*" then productFactors (unparen e[0]) ++ productFactors (unparen e[2])
  else #[e]

/-- `malloc(sizeof(T))`, a zeroed `T` on the heap; `malloc(sizeof(T) * n)` and `calloc(n,
sizeof(T))`, a heap array of `n` zeroed `T`s. Memory is freed when its last reference goes, so
there is no `free`. `none` for other calls. -/
meta partial def transAlloc? (call : Syntax) : MacroM (Option Term) := do
  let args := call[2].getSepArgs
  -- The type `sizeof` names: a pointer for `sizeof(T *)`.
  let elem (t : Syntax) : MacroM Term := do
    if t[3].getNumArgs > 1 then
      Macro.throwErrorAt t "a pointer to a pointer is supported only as a parameter"
    if t[3].getNumArgs > 0 then `(c_ptrty% ($(← transType ⟨t[2]⟩))) else transType ⟨t[2]⟩
  let one (t : Syntax) : MacroM Term := do
    let ty ← `(c_complete% ($(← elem t)))
    `((CPtr.new (default : $ty) : c_ptrty% ($ty)))
  let manyOf (t : Syntax) (count : Term) : MacroM Term := do
    let ty ← `(c_complete% ($(← elem t)))
    `((CHeapArray.zeros $count : c_heaparr% ($ty)))
  let many (t n : Syntax) : MacroM Term := do manyOf t (← `(CIndex.toNat $(← transExpr ⟨n⟩)))
  match call[0].getId.eraseMacroScopes with
  | `malloc =>
    let [a] := args.toList | Macro.throwErrorAt call "`malloc` takes one size"
    if let some t := sizeofType? a then return some (← one t)
    -- A product with one `sizeof(T)` factor: the others multiply to the count.
    let factors := productFactors (unparen a)
    if let some k := factors.findIdx? (sizeofType? · |>.isSome) then
      let rest := factors.eraseIdx! k
      if !rest.isEmpty && !(rest.any (sizeofType? · |>.isSome)) then
        let t := (sizeofType? factors[k]!).get!
        let counts ← rest.mapM fun f => do `(CIndex.toNat $(← transExpr ⟨f⟩))
        let count ← counts[1:].foldlM (fun acc c => `($acc * $c)) counts[0]!
        return some (← manyOf t count)
    Macro.throwErrorAt a "`malloc`'s size is `sizeof(T)` or `sizeof(T) * n`"
  | `calloc =>
    let [n, a] := args.toList | Macro.throwErrorAt call "`calloc` takes a count and a size"
    let some t := sizeofType? a | Macro.throwErrorAt a "`calloc`'s size is `sizeof(T)`"
    if (unparen n).isOfKind ``eNum && (unparen n)[0].isNatLit? == some 1 then return some (← one t)
    return some (← many t n)
  | `free => Macro.throwErrorAt call "there is no `free`: memory is freed when its last reference goes"
  | `realloc => Macro.throwErrorAt call "`realloc` is not supported"
  | _ => return none

meta partial def transExpr (e : TSyntax `cexpr) : MacroM Term := do
  let raw := e.raw
  if raw.isOfKind choiceKind then
    -- `(x) - y`: try the cast first.
    let alts ← raw.getArgs.mapM (transExpr ⟨·⟩)
    let casts := (raw.getArgs.zip alts).filter (·.1.isOfKind ``eCast) |>.map (·.2)
    let others := (raw.getArgs.zip alts).filter (!·.1.isOfKind ``eCast) |>.map (·.2)
    let some first := (casts ++ others)[0]? | Macro.throwUnsupported
    return ← (casts ++ others)[1:].foldlM (fun acc t => `(c_first% $acc $t)) first
  match raw.getKind with
  | ``eVar =>
    if raw[0].getId == `NULL then `(c_null%)
    -- `s.a.b` is one identifier; as a path it reads `b` where it is, not through a copy of `a`.
    else if raw[0].getId.components.length > 1 then `(c_path% $(⟨raw[0]⟩))
    else return ⟨raw[0]⟩
  | ``eNum => `(c_ilit% $(⟨raw[0]⟩):num)
  | ``eSci => `(c_flit% $(⟨raw[0]⟩))
  | ``eSuffixed =>
    let ty := match raw[1].getId.toString.toLower with
      | "u" => some ``uint32_t
      | "l" | "ll" => some ``int64_t
      | "ul" | "lu" | "ull" | "llu" => some ``uint64_t
      | "f" => some ``float
      | _ => none
    let some ty := ty | Macro.throwErrorAt raw[1] s!"unknown literal suffix `{raw[1].getId}`"
    let lit : Term ← if raw[0].isOfKind scientificLitKind then `(c_flit% $(⟨raw[0]⟩))
      else pure ⟨raw[0]⟩
    `(($lit : $(mkCIdentFrom raw[1] ty)))
  | ``eChar =>
    let v ← charLitValue raw[0]
    if v < 0 then `(c_ilit% - $(Syntax.mkNumLit (toString (-v))):num)
    else return ⟨(Syntax.mkNumLit (toString v)).raw⟩
  | ``eStr => `(c_str% $(⟨raw[0]⟩))
  | ``eParen => `(($(← transExpr ⟨raw[1]⟩)))
  | ``eCall =>
    let f : Ident := ⟨raw[0]⟩
    if let some t ← transAlloc? raw then return t
    -- An address is taken only by a call made first, which this one is not (see `c_addr%`).
    let args ← raw[2].getSepArgs.mapM fun a => do
      if (callArg a).isOfKind ``eAddr then withRef a `(c_addr% "") else storedAs a (← transExpr ⟨a⟩)
    `(c_call% $(Syntax.mkStrLit (if raw.getNumArgs > 4 then "args" else "")) $f $args*)
  | ``eModelCallClosed => Macro.throwErrorAt e needsApiOpen
  | ``ApiRule.eModelCall =>
    let n := Syntax.mkNumLit (toString raw[2].getSepArgs.size)
    `(c_modelcheck% $(⟨raw[0]⟩) $n ($(← transExpr ⟨modelCallAsCall raw⟩)))
  | ``eDeref =>
    let (base, steps) ← transPath e
    `(c_path% ($base) $steps*)
  | ``eSizeof =>
    if raw[3].getNumArgs > 0 then `((8 : size_t))
    else `(((sizeOf $(← transType ⟨raw[2]⟩)).toUSize : size_t))
  | ``eAddr => Macro.throwErrorAt e "`&` is supported only on the argument of a call"
  | ``eIndex | ``eMember | ``eArrow =>
    let (base, steps) ← transPath e
    `(c_path% ($base) $steps*)
  | ``eBraceInit => fieldInitValue raw
  | ``eBraceList =>
    let vals ← raw[1].getSepArgs.mapM fun a => do storedAs a (← transExpr ⟨a⟩)
    `(c_pinit% [$vals,*])
  | ``eCompound => designatedInit (← transType ⟨raw[1]⟩) raw[4].getSepArgs
  | ``eCast =>
    let operand := raw[3]
    -- `(T){ .x = 1 }` also parses as a cast of `{ .x = 1 }`: a compound literal either way.
    if operand.isOfKind ``eBraceInit then
      return ← designatedInit (← transType ⟨raw[1]⟩) operand[1].getSepArgs
    -- A literal has no type of its own until it is used, so casting it just gives it the type,
    -- with or without parentheses: `(uint8_t)(-100)` is `(uint8_t)-100`.
    let lit := unparen operand
    -- A floating literal only takes a floating type; `(int)2.5` converts, to 2.
    let floatTy := scalarName? ⟨raw[1]⟩ == some "double" || scalarName? ⟨raw[1]⟩ == some "float"
    let literal := lit.isOfKind ``eNum || lit.isOfKind ``eChar ||
      (lit.isOfKind ``eNeg && lit[1].isOfKind ``eNum) ||
      floatTy && (lit.isOfKind ``eSci || lit.isOfKind ``eNeg && lit[1].isOfKind ``eSci)
    if literal && (raw[1].isOfKind ``tyWords || (scalarName? ⟨raw[1]⟩).isSome) then
      return ← `(($(← transExpr ⟨lit⟩) : $(← transType ⟨raw[1]⟩)))
    let cast ← `((CCast.cast $(← transExpr ⟨raw[3]⟩) : $(← transType ⟨raw[1]⟩)))
    -- `(x) - y` parses as a cast of `-y` to `x`, which is right only if `x` names a type.
    let t := raw[1]
    if t.isOfKind ``tyName && (scalarName? ⟨t⟩).isNone && raw[3].isOfKind ``eNeg then
      let lhs ← varTerm t[0]
      let difference ← transBinary "-" lhs (← transExpr ⟨raw[3][1]⟩)
      `(c_first% $cast $difference)
    else
      return cast
  | ``ePtrCast =>
    let ty ← `(c_ptrty% ($(← transType ⟨raw[2]⟩)))
    if isNull raw[5] then return ← `((c_null% : $ty))
    `((CCast.cast $(← transExpr ⟨raw[5]⟩) : $ty))
  | ``eNeg =>
    if raw[1].isOfKind ``eNum then `(c_ilit% - $(⟨raw[1][0]⟩):num)
    else withOpFacts <$> withRef raw `(c_arith% "-" $(← transExpr ⟨raw[1]⟩))
  | ``eNot => `(!$(← transCond ⟨raw[1]⟩))
  | ``eCompl => withOpFacts <$> withRef raw `(c_arith% "~" $(← transExpr ⟨raw[1]⟩))
  | ``eCond =>
    let (c, a, b) := (← transCond ⟨raw[0]⟩, ← transExpr ⟨raw[2]⟩, ← transExpr ⟨raw[4]⟩)
    let (a, b) : Term × Term := (⟨placeCalls "arm" a⟩, ⟨placeCalls "arm" b⟩)
    withOpFacts <$> withRef raw `(c_cond% ($c) $a $b)
  | _ =>
    if let some op := binaryOp? e then
      let (a, b) := (⟨raw[0]⟩, ⟨raw[2]⟩)
      -- A pointer compares only with `NULL`.
      if op == "==" || op == "!=" then
        let other? := if isNull a.raw then some b else if isNull b.raw then some a else none
        if let some x := other? then
          return ← if op == "==" then `(!c_isnonnull% $(← transExpr x))
            else `(c_isnonnull% $(← transExpr x))
      if op == "&&" || op == "||" then
        let (a, b) := (← transCond a, ← transCond b)
        return ← if op == "&&" then `($a && $b) else `($a || $b)
      -- `(x) - y * z` parses as `((x)(-y)) * z`; as a subtraction it is `x - (y * z)`.
      let l := a.raw
      if (op == "*" || op == "/" || op == "%") && l.isOfKind ``eCast && l[1].isOfKind ``tyName &&
          (scalarName? ⟨l[1]⟩).isNone && l[3].isOfKind ``eNeg then
        let cast ← `((CCast.cast $(← transExpr ⟨l[3]⟩) : $(← transType ⟨l[1]⟩)))
        let x ← varTerm l[1][0]
        let asCast ← transBinary op cast (← transExpr b)
        let asDifference ← transBinary "-" x (← transBinary op (← transExpr ⟨l[3][1]⟩) (← transExpr b))
        return ← `(c_first% $asCast $asDifference)
      -- `f<m>(x)` where the API pattern is not open is C's comparisons `(f < m) > (x)`, an error
      -- about `f` when it has model parameters, which comes before any other in them.
      let lt? (x : Syntax) := x.getNumArgs == 3 && x[1].isAtom && x[1].getAtomVal == "<" &&
        x[0].isOfKind ``eVar && x[0][0].isIdent
      let f? := if op == "<" && lt? raw then some a.raw[0]
        else if op == ">" && lt? a.raw then some a.raw[0][0] else none
      if let some f := f? then
        let f : Ident := ⟨f⟩
        let (a, b) ← try pure (← transExpr a, ← transExpr b) catch
          | .error ref msg =>
            return ← `(c_notmodel% $f $(Syntax.mkStrLit msg (SourceInfo.fromRef ref)):str)
          | ex => throw ex
        return ← `(c_notmodel% $f ($(← withRef raw <| transBinary op a b)))
      -- Errors about the operands' types point at the operator's expression.
      withRef raw <| transBinary op (← transExpr a) (← transExpr b)
    else
      Macro.throwErrorAt e "unsupported C expression"

/-- A chain of member accesses and subscripts: the expression it starts from, and the steps. -/
meta partial def transPath (e : TSyntax `cexpr) :
    MacroM (Term × Array (TSyntax ``cpathStep)) := do
  let raw := e.raw
  -- `p->u.a` is the member `u.a`, one identifier: the member `u`, then its `a`. Each part keeps
  -- its own source position.
  let members (m : Syntax) : MacroM (Array (TSyntax ``cpathStep)) :=
    let parts := if !m.isIdent || m.getId.hasMacroScopes then [m] else m.identComponents
    parts.toArray.mapM fun f => `(cpathStep| . $(⟨f⟩):ident)
  match raw.getKind with
  | ``eMember =>
    let (base, steps) ← transPath ⟨raw[0]⟩
    return (base, steps ++ (← members raw[2]))
  -- `^` has the position of its expression, for errors about it.
  | ``eArrow =>
    let (base, steps) ← transPath ⟨raw[0]⟩
    return (base, steps ++ #[← withRef raw `(cpathStep| ^)] ++ (← members raw[2]))
  | ``eDeref =>
    let (base, steps) ← transPath ⟨raw[1]⟩
    return (base, steps.push (← withRef raw `(cpathStep| ^)))
  | ``eParen => transPath ⟨raw[1]⟩
  | ``eIndex =>
    let (base, steps) ← transPath ⟨raw[0]⟩
    let i ← transExpr ⟨raw[2]⟩
    -- A literal index is the `Nat` it would default to at the end of the function, given now:
    -- left open, its `OfNat` instance is retried at each later statement.
    let i ← if (unparen raw[2]).isOfKind ``eNum then `(($i : Nat)) else pure i
    -- Arithmetic has C's type, with no expected type to convert to. Given `CIndex.toNat`'s
    -- open one, it would wait until the end of the function to find that out.
    let rec unparenTerm (t : Syntax) : Syntax :=
      if t.isOfKind ``Lean.Parser.Term.paren then unparenTerm t[1] else t
    let i ← if [``cArith, ``cCond].any (unparenTerm i).isOfKind then `(($i :)) else pure i
    return (base, steps.push (← `(cpathStep| [CIndex.toNat $i])))
  -- A variable, possibly `s.a.b`, which `c_path%` and assignment split into its members.
  | ``eVar => if raw[0].getId == `NULL then return (← `(c_null%), #[]) else return (⟨raw[0]⟩, #[])
  | _ => return (← transExpr e, #[])

/-- `e` as a `Bool`: comparisons and logical operators already are; anything else is true when
nonzero, as in C. -/
meta partial def transCond (e : TSyntax `cexpr) : MacroM Term := do
  if e.raw.isOfKind ``eParen then transCond ⟨e.raw[1]⟩
  else if e.raw.isOfKind ``eNot then transExpr e
  else
    if (binaryOp? e).any (boolOps.contains ·) then transExpr e
    else `(CCond.isTrue $(← transExpr e))

end

-- Registered after the translation code: once `c!(` is a token, quotations in this file would
-- start trying it too.
namespace LeanRule
/-- A C expression as a Lean term, e.g. `c!(add(1, 2))`, where `CStyle.Ext.Lean` is open. -/
scoped syntax (name := cExpr) (priority := high) "c!(" cexpr ")" : term
end LeanRule
namespace Ext.Lean
attribute [scoped term_parser high] LeanRule.cExpr
end Ext.Lean
/-- `c!(e)` where `CStyle.Ext.Lean` is not open. C never has `c!(`: `!` only starts an operand. -/
syntax (name := cExprClosed) "c!(" cexpr ")" : term

@[macro LeanRule.cExpr] meta def expandCExpr : Macro := fun stx =>
  return placeCalls "lean" (← transExpr ⟨normalizeNames stx[1]⟩)

@[macro cExprClosed] meta def expandCExprClosed : Macro := fun stx =>
  Macro.throwErrorAt stx[0] "`c!(...)` is Lean interop, which needs `open CStyle.Ext.Lean`"

/-- `v := g v` for the variable at the root of the lvalue `lv`, where `g` rewrites the part of `v`
that `lv` names (see `c_update%`). -/
meta def transUpdateParts (lv : TSyntax `cexpr) (g : Term → MacroM Term) :
    MacroM (Ident × Term) := do
  let (base, steps) ← transPath lv
  unless base.raw.isIdent do Macro.throwErrorAt lv "expression is not assignable"
  let root : Ident := ⟨base.raw⟩
  -- `p.x.y` is one identifier token: the variable `p`, then members. Each part keeps its own source
  -- position, so the unused-variable linter counts the read of `p` as a use.
  -- A hygienic name is one variable; splitting it would erase its macro scopes.
  let parts := if root.getId.hasMacroScopes then [root.raw] else root.raw.identComponents
  let (root, steps) ← match parts with
    | [_] => pure (root, steps)
    | r :: fields =>
      let fieldSteps ← fields.toArray.mapM fun f => `(cpathStep| . $(⟨f⟩):ident)
      pure (⟨r⟩, fieldSteps ++ steps)
    | [] => Macro.throwUnsupported
  if steps.isEmpty then
    return (root, ← g root)
  let old ← `(old)
  return (root, ← `(c_update% $root $steps* with (fun $(⟨old⟩):ident => $(← g old))))

meta def transUpdate (lv : TSyntax `cexpr) (g : Term → MacroM Term) :
    MacroM (TSyntax `doElem) := do
  let (root, t) ← transUpdateParts lv g
  `(doElem| $root:ident := $t)

meta def isPlainVar (lv : TSyntax `cexpr) : Bool :=
  lv.raw.isOfKind ``eVar && lv.raw[0].getId.isAtomic

/-- `a op= b` as `a op b`. -/
meta def compoundOp (op : String) (a b : Term) : MacroM Term :=
  transBinary (op.dropEnd 1).toString a b

/-- An assignment `lv = g(lv)`. The right-hand side is computed first, so reading the array or
struct being assigned does not keep a second reference to it while it is updated. -/
meta def transAssignTerm (lv : TSyntax `cexpr) (rhs : Term) (g : Term → Term → MacroM Term) :
    MacroM (Array (TSyntax `doElem)) := do
  -- A constant reads nothing. Bound first, it would take the type of where it is used, the
  -- member's, before `g` computes with it, where C computes with its own.
  -- A stored identifier other than the root of `lv` reads nothing the update changes.
  let other := rhs.raw.isOfKind ``cStore && rhs.raw[1].isIdent &&
    pathRoot? lv.raw != some rhs.raw[1].getId
  if isPlainVar lv || isConstTerm rhs || other then
    return #[← transUpdate lv (g · rhs)]
  let v ← `(rhs)
  -- Bound with its own type, and converted where it is stored.
  if rhs.raw.isOfKind ``cStore then
    let stored ← withRef rhs `(c_store% $(⟨v⟩):ident)
    return #[← `(doElem| let $(⟨v⟩):ident := $(⟨rhs.raw[1]⟩)), ← transUpdate lv (g · stored)]
  return #[← `(doElem| let $(⟨v⟩):ident := $rhs), ← transUpdate lv (g · v)]

/-- What statement translation knows about the function it is in. -/
structure Ctx where
  /-- Pointer and array parameters written through: returned with the result. -/
  refs : Array Ident := #[]
  /-- Array and pointer variables, and pointer parameters: passing one to a call passes it by
  reference. -/
  arrays : Array Name := #[]
  /-- `const` pointer parameters, which nothing writes through. -/
  views : Array Name := #[]
  /-- Local arrays of pointers, `T *xs[N]`: passing an element passes the pointer. -/
  ptrArrays : Array Name := #[]
  /-- The functions called that are about any provider of a header this function is about too, each
  with the hidden parameters both take (`headerVar`). -/
  headerCalls : Array (Name × Array Name) := #[]

/-- The length of an array `T x[] = "..."`: the string's bytes and a zero. -/
meta def stringArrayLength? (init : Option Syntax) : Option Nat := do
  let i ← init
  guard (i.isOfKind ``eStr)
  return (← (strLitBytes i[0]).toOption).length + 1

/-- A step of the path to the object an argument reaches. -/
inductive PathStep where
  /-- The member `m`. -/
  | member (m : String)
  /-- The element at `x + n`, or at `n` for no `x`. -/
  | index (x : Option Name) (n : Int)
  /-- An element at an index of any other form. -/
  | other

meta instance : BEq PathStep where
  beq
    | .member m, .member m' => m == m'
    | .index x n, .index x' n' => x == x' && n == n'
    | .other, .other => true
    | _, _ => false

/-- The index `e` as a `PathStep`: a literal, or a plain variable plus or minus one. -/
meta def indexStep (e : Syntax) : PathStep :=
  let lit (e : Syntax) : Option Int :=
    let e := unparen e
    if e.isOfKind ``eNum then e[0].isNatLit?.map Int.ofNat else none
  let var (e : Syntax) : Option Name :=
    let e := unparen e
    if e.isOfKind ``eVar && e[0].getId.isAtomic then some e[0].getId else none
  let e := unparen e
  if let some n := lit e then .index none n
  else if let some x := var e then .index (some x) 0
  else match binaryOp? ⟨e⟩ with
    | some "+" =>
      match var e[0], lit e[2], lit e[0], var e[2] with
      | some x, some n, _, _ | _, _, some n, some x => .index (some x) n
      | _, _, _, _ => .other
    | some "-" =>
      match var e[0], lit e[2] with
      | some x, some n => .index (some x) (-n)
      | _, _ => .other
    | _ => .other

/-- Whether the steps `s` and `t` reach different parts of an object. Elements at a variable plus
two literals are different unless the literals differ by a multiple of the index type's range,
2^32 at the least: `int` arithmetic, which narrower types are promoted to, does not wrap. -/
meta def PathStep.apart : PathStep → PathStep → Bool
  | .member m, .member m' => m != m'
  | .index x n, .index x' n' => x == x' && n != n' && (n - n').natAbs < 2 ^ 32
  | _, _ => false

/-- The object an argument passed by reference reaches: its variable, and the members and elements
on the way. -/
meta partial def argPath? (e : Syntax) : Option (Name × Array PathStep) :=
  let e := unparen e
  match e.getKind with
  | ``eVar =>
    let x := e[0].getId
    -- A hygienic name is one variable; `p.x.y` is the variable `p`, then members.
    if x.hasMacroScopes then some (x, #[]) else
    match x.components with
    | root :: ms => some (root, ms.toArray.map (.member ·.toString))
    | [] => none
  -- `p->u.a` is the member `u.a`, one identifier: the member `u`, then its `a`.
  | ``eMember | ``eArrow => (argPath? e[0]).map fun (x, s) =>
    let m := e[2]
    let ms := if m.isIdent && !m.getId.hasMacroScopes then m.getId.components.map (·.toString)
      else [tokenText m]
    (x, s ++ ms.toArray.map .member)
  | ``eIndex => (argPath? e[0]).map fun (x, s) => (x, s.push (indexStep e[2]))
  | ``eDeref | ``eAddr => argPath? e[1]
  | _ => none

/-- Whether the objects at the paths `a` and `b` may overlap: one within the other, unless they
part at a step. -/
meta def pathsOverlap (a b : Name × Array PathStep) : Bool :=
  a.1 == b.1 && (a.2.zip b.2).all fun (s, t) => !s.apart t

/-- The number of steps the paths `a` and `b` share before they part at different members, if
that is where they first part: the members of a union overlap. -/
meta def membersApartAt? (a b : Name × Array PathStep) : Option Nat := do
  guard (a.1 == b.1)
  let i ← (a.2.zip b.2).findIdx? fun (s, t) => s.apart t
  let some (.member _) := a.2[i]? | none
  return i

/-- The part of the argument `e` whose path has `n` steps, `e` itself or the object of one of its
members or elements: `s.u` of `s.u.a`. -/
meta partial def pathPrefix? (e : Syntax) (n : Nat) : Option Syntax := do
  let e := unparen e
  let (_, steps) ← argPath? e
  if steps.size == n then return e
  let joined (m : Syntax) (k : Nat) :=
    mkIdentFrom m ((m.getId.components.take k).foldl (· ++ ·) .anonymous)
  match e.getKind with
  | ``eMember | ``eArrow =>
    let (_, inner) ← argPath? e[0]
    -- Within a member named by one identifier, `p->u.a`: `p->u`.
    if inner.size < n then return e.setArg 2 (joined e[2] (n - inner.size))
    pathPrefix? e[0] n
  | ``eIndex => pathPrefix? e[0] n
  | ``eDeref | ``eAddr => pathPrefix? e[1] n
  | ``eVar => return Syntax.node .none ``eVar #[joined e[0] (n + 1)]
  | _ => none

/-- Whether the paths `a` and `b`, which may overlap, surely do: one is within the other. -/
meta def pathsWithin (a b : Name × Array PathStep) : Bool :=
  (a.2.zip b.2).all fun (s, t) => s == t && s != .other

/-- The checks, before a call of `f` with the arguments `args`, that `f` writes through no two that
reach the same object: each is passed as its own value, so a write through one would not be seen
through the other. `byRef` says which arguments may be passed by reference, and `member` which of
them are members passed without `&`, which are only where `f` takes a pointer or an array. A
static variable `f` uses is an argument too (`staticArgs`), at `f`'s own position. -/
meta def aliasChecks (f : Ident) (args : Array Syntax) (byRef member : Syntax → Bool) :
    MacroM (Array (TSyntax `doElem)) := do
  let paths := args.zipIdx.filterMap fun (a, k) =>
    if byRef a then (argPath? a).map (a, k, ·) else none
  let isStatic := isStaticArg f
  let mut checks := #[]
  for h : i in [0:paths.size] do
    for h' : j in [i + 1:paths.size] do
      let (a, k, p) := paths[i]
      let (b, l, q) := paths[j]
      -- Different members are apart unless they are of a union, which only its type tells.
      let union? := if pathsOverlap p q then none else (membersApartAt? p q).bind (pathPrefix? b ·)
      unless pathsOverlap p q || union?.isSome do continue
      let how := if union?.isSome then "union" else if isStatic a then "static"
        else if pathsWithin p q then "within" else "maybe"
      let u ← union?.mapM fun u => transExpr ⟨u⟩
      let members := #[(a, k), (b, l)].filterMap fun (x, n) =>
        if member x then some (Syntax.mkNumLit (toString n)) else none
      let num (n : Nat) := Syntax.mkNumLit (toString n)
      let check := Syntax.node .none ``cAlias #[mkAtom "c_alias%", f, num k, num l,
        Syntax.mkStrLit how, mkAtom "(", mkNullNode members, mkAtom ")", a, b,
        mkNullNode (u.map (·.raw)).toArray]
      checks := checks.push (← `(doElem| let _ : Unit := $(⟨check⟩)))
  return checks

/-- Whether the argument `e` reads one of the variables `roots`. -/
meta partial def readsAny (roots : Array Name) (e : Syntax) : Bool :=
  if e.isOfKind ``eVar then (argPath? e).any (roots.contains ·.1)
  else e.getArgs.any (readsAny roots)

/-- Arguments passed by reference, each with the function it is passed to and its position. -/
abbrev CallRefs := Array (Ident × Nat × Syntax)

/-- Whether the argument `a` is a member, or an element of an array of pointers, which may be a
pointer or an array the callee writes through. -/
meta def isMemberArg (ctx : Ctx) (a : Syntax) : Bool :=
  let a := unparen a
  -- `s.v` is one identifier, the variable `s` and then its member `v`.
  ((a.isOfKind ``eArrow || a.isOfKind ``eMember ||
      (a.isOfKind ``eVar && !a[0].getId.isAtomic && !a[0].getId.hasMacroScopes)) &&
    !(pathRoot? a).any ctx.views.contains) ||
  (a.isOfKind ``eIndex && (pathRoot? a).any ctx.ptrArrays.contains)

/-- The arguments passed by reference in the call `e` itself, and the static variables the function
uses, at its own position. -/
meta def ownRefs (ctx : Ctx) (e : Syntax) : CallRefs :=
  if !e.isOfKind ``eCall then #[] else
  e[2].getSepArgs.zipIdx.filterMap fun (a, k) =>
    let a := unparen a
    if a.isOfKind ``eAddr || (a.isOfKind ``eVar && ctx.arrays.contains a[0].getId) ||
        isMemberArg ctx a then
      some (⟨e[0]⟩, k, a)
    else none

/-- The arguments passed by reference in the calls in `e`. -/
meta partial def callRefs (ctx : Ctx) (e : Syntax) : CallRefs :=
  e.getArgs.foldl (· ++ callRefs ctx ·) #[] ++ ownRefs ctx e

/-- The checks that no two calls in different arguments of one call are passed the same object
where either writes through it: C leaves open the order the arguments are computed in, and GCC and
Clang differ on it. `refs` has each argument's arguments passed by reference. Static variables are
not checked here. -/
meta def orderChecks (refs : Array CallRefs) : MacroM (Array (TSyntax `doElem)) := do
  let mut checks := #[]
  for h : i in [0:refs.size] do
    for h' : j in [i + 1:refs.size] do
      for (f, k, a) in refs[i] do
        if isStaticArg f a then continue
        for (g, l, b) in refs[j] do
          if isStaticArg g b then continue
          let (some p, some q) := (argPath? a, argPath? b) | continue
          unless pathsOverlap p q do continue
          let num (n : Nat) := Syntax.mkNumLit (toString n)
          let check := Syntax.node .none ``cOrder #[mkAtom "c_order%", f, num k, g, num l, a, b]
          checks := checks.push (← `(doElem| let _ : Unit := $(⟨check⟩)))
  return checks

/-- The objects an expression reads: variables, and members and elements of them, each as written. -/
abbrev Reads := Array Syntax

/-- Whether `e` is an array or pointer variable on its own: where it points, not what it points to,
which a call it is passed to reaches by reference. -/
meta def isBareRef (ctx : Ctx) (e : Syntax) : Bool :=
  e.isOfKind ``eVar && ctx.arrays.contains e[0].getId

mutual

/-- The objects `e` reads, outside its calls' arguments passed by reference: an lvalue, and what
its indexes read. `&x` and an array or pointer variable on its own read none of their object. -/
meta partial def readsOf (ctx : Ctx) (e : Syntax) : Reads :=
  let e := unparen e
  if e.isOfKind ``eAddr then pathReads ctx e[1]
  else if (argPath? e).isSome then (if isBareRef ctx e then #[] else #[e]) ++ pathReads ctx e
  else e.getArgs.foldl (· ++ readsOf ctx ·) #[]

/-- What the indexes on the path of the lvalue `e` read: `i` of `a[i].x`. -/
meta partial def pathReads (ctx : Ctx) (e : Syntax) : Reads :=
  match e.getKind with
  | ``eIndex => pathReads ctx e[0] ++ readsOf ctx e[2]
  | ``eMember | ``eArrow => pathReads ctx e[0]
  | ``eDeref | ``eAddr | ``eParen => pathReads ctx e[1]
  | _ => #[]

end

/-- The pointers the lvalue `e` is reached through: `p` of `p->x` and of `*p`. -/
meta partial def pathPointers (e : Syntax) : Reads :=
  let e := unparen e
  match e.getKind with
  | ``eIndex | ``eMember => pathPointers e[0]
  | ``eArrow => (pathPointers e[0]).push (unparen e[0])
  | ``eDeref => (pathPointers e[1]).push (unparen e[1])
  | _ => #[]

/-- The check that the call of `f`, passed `a` as its argument `k`, does not write what `r` reads,
in another operand: C leaves open whether `r` is read before or after the call. If `ptr`, `r` is a
pointer an assignment's target is reached through, which only `&r` itself, or `&` of what `r` is
within, changes: a write through it does not. -/
meta def readCheck? (r : Syntax) (f : Ident) (k : Nat) (a : Syntax) (ptr := false) :
    MacroM (Option (TSyntax `doElem)) := do
  let (some p, some q) := (argPath? r, argPath? a) | return none
  if ptr && !(a.isOfKind ``eAddr && q.2.size ≤ p.2.size) then return none
  -- The member passed itself, a pointer or an array's address, which a write through it leaves.
  if !a.isOfKind ``eAddr && p.2.size == q.2.size &&
      (pathPointers r).size == (pathPointers a).size && pathsOverlap p q then return none
  -- Different members are apart unless they are of a union, which only its type tells.
  let union? := if pathsOverlap p q || ptr then none else (membersApartAt? p q).bind (pathPrefix? r ·)
  unless pathsOverlap p q || union?.isSome do return none
  let u ← union?.mapM fun u => transExpr ⟨u⟩
  let check := Syntax.node .none ``cReadOrder #[mkAtom "c_readorder%", f,
    Syntax.mkNumLit (toString k), a, r, mkNullNode (u.map (·.raw)).toArray]
  return some (← `(doElem| let _ : Unit := $(⟨check⟩)))

/-- The checks that no call in one operand writes what another reads, for operands that read
`reads` and pass `refs` by reference: C leaves open which comes first. -/
meta def readChecks (reads : Array Reads) (refs : Array CallRefs) :
    MacroM (Array (TSyntax `doElem)) := do
  let mut checks := #[]
  for h : j in [0:refs.size] do
    for (f, k, a) in refs[j] do
      for h' : i in [0:reads.size] do
        if i == j then continue
        for r in reads[i] do
          if let some c ← readCheck? r f k a then checks := checks.push c
  return checks

/-- The C library functions that only read the arrays passed to them (`CStyle.Runtime`). Passing
an array on to any other call counts as writing it, since a call site cannot see the callee's
declaration; counting these would return a read-only array parameter with every result. -/
meta def readOnlyCalls : List Name := [`strlen, `strnlen, `memcmp, `strncmp]

mutual

/-- A call passing `&lvalue`s or arrays: the call, then the arguments written back, its value, the
arguments passed by reference in it, and what its arguments read. `none` for other expressions. -/
meta partial def hoistCallRefs? (ctx : Ctx) (e : Syntax) :
    MacroM (Option (Array (TSyntax `doElem) × Term × CallRefs × Reads)) := do
  let e := unparen e
  unless e.isOfKind ``eCall do return none
  let f : Ident := ⟨e[0]⟩
  let args := e[2].getSepArgs.map callArg
  let isRef (a : Syntax) := a.isOfKind ``eAddr || (a.isOfKind ``eVar && ctx.arrays.contains a[0].getId)
  let isMember := isMemberArg ctx
  -- An array parameter takes a string literal by reference too, with nothing to write back.
  unless args.any (fun a => isRef a || isMember a || a.isOfKind ``eStr) do return none
  -- The C library's functions only read the arrays they are passed: writing one back would need a
  -- `const` array parameter to be mutable.
  if readOnlyCalls.contains f.getId.eraseMacroScopes && !args.any (·.isOfKind ``eStr) then
    return none
  if (← transAlloc? e).isSome then return none
  let r ← `(r)
  let takes (a : Syntax) := a.isOfKind ``eAddr || isMember a
  let roots := args.filterMap fun a => if takes a then (argPath? a).map (·.1) else none
  -- A part of a variable the callee writes through is taken out of it for the call, leaving zero,
  -- so that the callee holds its only reference and writes it in place, as C writes it where it
  -- is; it is put back after. C computes every argument before the call, so an argument reading a
  -- variable that is taken from is computed before anything is, after the calls in the arguments,
  -- which may write the variable.
  let mut calls := #[]
  let mut refs := #[]
  let mut seen := #[]
  let mut reads := #[]
  let mut pre := #[]
  let mut vals := #[]
  let mut taken := #[]
  for (a, k) in args.zipIdx do
    let kLit := Syntax.mkNumLit (toString k)
    if takes a then
      let lv : TSyntax `cexpr := if a.isOfKind ``eAddr then ⟨a[1]⟩ else ⟨unparen a⟩
      let part ← withFreshMacroScope `(part)
      let v ← transExpr lv
      let v ← if a.isOfKind ``eAddr then pure v else withRef a `(c_memberarg% $f $kLit $v)
      reads := reads.push (← `(doElem| let $(⟨part⟩):ident := $v))
      let (root, cleared) ← transUpdateParts lv (fun _ => `(default))
      pre := pre.push (← `(doElem| $root:ident := c_iftake% $f $kLit $part $root $cleared))
      vals := vals.push (← `(c_arg% $f $kLit $part))
      taken := taken.push (k, lv)
      refs := refs.push (callRefs ctx lv)
      seen := seen.push (readsOf ctx a)
    else
      let (p, a', r, rd) ← hoistNested ctx a
      calls := calls ++ p
      refs := refs.push r
      seen := seen.push rd
      let v ← transExpr ⟨a'⟩
      let v ← if isRef a then pure v else storedAs a v
      -- An array or pointer variable is written back; another value cannot be, so it must not be
      -- one `f` writes through (`c_valarg%`).
      let v ← if isRef a then `(c_arg% $f $kLit $v) else withRef a `(c_valarg% $f $kLit $v)
      if !isRef a && readsAny roots a' then
        let arg ← withFreshMacroScope `(arg)
        reads := reads.push (← `(doElem| let $(⟨arg⟩):ident := $v))
        vals := vals.push arg
      else
        vals := vals.push v
  pre := (← orderChecks refs) ++ (← readChecks seen refs) ++ calls ++ reads ++ pre
  let hidden := ((ctx.headerCalls.find? (·.1 == f.getId)).map (·.2)).getD #[]
  let call := callWith f hidden vals
  pre := pre ++ (← aliasChecks f args (fun a => a.isOfKind ``eAddr || isMember a || isRef a)
    fun a => isMember a && !a.isOfKind ``eAddr)
  let mut items := pre.push (← `(doElem| let $(⟨r⟩):ident := $call))
  for (k, lv) in taken do
    let kLit := Syntax.mkNumLit (toString k)
    let (root, t) ← transUpdateParts lv (fun old => `(c_refback% $f $kLit $r $old))
    items := items.push (← `(doElem| $root:ident := c_ifref% $f $kLit $root $t))
  for (a, k) in args.zipIdx do
    let kLit := Syntax.mkNumLit (toString k)
    if a.isOfKind ``eAddr || isMember a then continue
    else if isRef a then
      let x : Ident := ⟨a[0]⟩
      items := items.push (← `(doElem| $x:ident := c_ref% $f $kLit $r $x))
  return some (items, ← `(c_res% $f $r), refs.foldl (· ++ ·) #[] ++ ownRefs ctx e,
    seen.foldl (· ++ ·) #[])

/-- `e` with the calls passing references that it always evaluates bound first: those not on the
right of `&&` or `||` or in a branch of `?:`, whose evaluation depends on what comes before. Also
the arguments passed by reference in `e`'s calls, and what `e` reads (see `readsOf`). -/
meta partial def hoistNested (ctx : Ctx) (e : Syntax) :
    MacroM (Array (TSyntax `doElem) × Syntax × CallRefs × Reads) := do
  if e.isOfKind ``eCall then
    if let some (items, v, refs, reads) ← hoistCallRefs? ctx e then
      let x ← withFreshMacroScope `(__call)
      return (items.push (← `(doElem| let $(⟨x⟩):ident := $v)), Syntax.node .none ``eVar #[x], refs,
        reads)
  if e.isOfKind choiceKind || e.isOfKind ``eCond then
    -- `?:` evaluates one branch; a choice is reparsed by its own translation.
    if e.isOfKind ``eCond then
      let (pre, c, refs, reads) ← hoistNested ctx e[0]
      return (pre, e.setArg 0 c, refs ++ callRefs ctx e[2] ++ callRefs ctx e[4],
        reads ++ readsOf ctx e[2] ++ readsOf ctx e[4])
    return (#[], e, callRefs ctx e, readsOf ctx e)
  if let some op := binaryOp? ⟨e⟩ then
    if op == "&&" || op == "||" then
      -- The left side is computed first, so its calls and the right side's are in order.
      let (pre, a, refsA, readsA) ← hoistNested ctx e[0]
      let (preB, b, refsB, readsB) ← hoistNested ctx e[2]
      -- Nothing is made first on the right, but its calls may be marked (`notRefsCall`).
      if preB.isEmpty then
        return (pre, (e.setArg 0 a).setArg 2 b, refsA ++ refsB, readsA ++ readsB)
      -- The right side runs only when the left does not decide, so its calls do too.
      let r ← withFreshMacroScope `(cond)
      let ca ← transCond ⟨a⟩
      let cb ← transCond ⟨b⟩
      let assign ← `(doElem| $(⟨r⟩):ident := $cb)
      let items := preB.push assign
      let body ← `(Lean.Parser.Term.doSeq| $[$items:doElem]*)
      let test ← if op == "&&" then `($(⟨r⟩)) else `(!$(⟨r⟩))
      return (pre ++ #[← `(doElem| let mut $(⟨r⟩):ident : Bool := $ca),
        ← `(doElem| if $test then $body)], Syntax.node .none ``eVar #[r], refsA ++ refsB,
        readsA ++ readsB)
  if (argPath? e).isSome then
    let (pre, e, refs, reads) ← hoistPath ctx e
    let u := unparen e
    return (pre, e, refs, (if u.isOfKind ``eAddr || isBareRef ctx u then #[] else #[u]) ++ reads)
  -- Calls in operands are made left to right, as GCC and Clang make them, so only a call's
  -- arguments, whose order they differ on, are checked against each other. A read beside a call
  -- that writes it is checked in both.
  if e.isOfKind ``eCall then
    let (pre, args, refs, reads) ← hoistParts ctx e[2].getArgs
    return ((← orderChecks refs) ++ (← readChecks reads refs) ++ pre,
      notRefsCall (e.setArg 2 (e[2].setArgs args)),
      refs.foldl (· ++ ·) #[] ++ ownRefs ctx e, reads.foldl (· ++ ·) #[])
  let (pre, args, refs, reads) ← hoistParts ctx e.getArgs
  return ((← readChecks reads refs) ++ pre, e.setArgs args, refs.foldl (· ++ ·) #[],
    reads.foldl (· ++ ·) #[])

/-- `hoistNested` of the lvalue `e`: the calls in its indexes bound first. What its indexes read,
not `e` itself, which is read after them. -/
meta partial def hoistPath (ctx : Ctx) (e : Syntax) :
    MacroM (Array (TSyntax `doElem) × Syntax × CallRefs × Reads) := do
  match e.getKind with
  | ``eIndex =>
    let (preA, a, refsA, readsA) ← hoistPath ctx e[0]
    let (preI, i, refsI, readsI) ← hoistNested ctx e[2]
    return ((← readChecks #[readsA, readsI] #[refsA, refsI]) ++ preA ++ preI,
      (e.setArg 0 a).setArg 2 i, refsA ++ refsI, readsA ++ readsI)
  | ``eMember | ``eArrow =>
    let (pre, a, refs, reads) ← hoistPath ctx e[0]
    return (pre, e.setArg 0 a, refs, reads)
  | ``eDeref | ``eAddr | ``eParen =>
    let (pre, a, refs, reads) ← hoistPath ctx e[1]
    return (pre, e.setArg 1 a, refs, reads)
  | _ => return (#[], e, #[], #[])

/-- `hoistNested` of each of `parts`, left to right. -/
meta partial def hoistParts (ctx : Ctx) (parts : Array Syntax) :
    MacroM (Array (TSyntax `doElem) × Array Syntax × Array CallRefs × Array Reads) := do
  let mut pre := #[]
  let mut args := #[]
  let mut refs := #[]
  let mut reads := #[]
  for a in parts do
    let (p, a', r, rd) ← hoistNested ctx a
    pre := pre ++ p
    args := args.push a'
    refs := refs.push r
    reads := reads.push rd
  return (pre, args, refs, reads)

end

/-- A call passing `&lvalue`s or arrays: the call, then the arguments written back, and its value.
`none` for other expressions. -/
meta def hoistCall? (ctx : Ctx) (e : Syntax) :
    MacroM (Option (Array (TSyntax `doElem) × Term)) := do
  return (← hoistCallRefs? ctx e).map fun (items, v, _) => (items, v)

/-- `e`, with any call passing references hoisted before it, and the arguments passed by reference
in its calls. -/
meta def transValueRefs (ctx : Ctx) (e : Syntax) :
    MacroM (Array (TSyntax `doElem) × Term × CallRefs) := do
  match ← hoistCallRefs? ctx e with
  | some (items, v, refs, _) => return (items, v, refs)
  | none =>
    let (pre, e, refs, _) ← hoistNested ctx e
    return (pre, ← transExpr ⟨e⟩, refs)

/-- `e`, with any call passing references hoisted before it. -/
meta def transValue (ctx : Ctx) (e : Syntax) : MacroM (Array (TSyntax `doElem) × Term) := do
  let (pre, v, _) ← transValueRefs ctx e
  return (pre, v)

/-- The error for `x++` or `++x`, `s`. -/
meta def incrError (s : Syntax) : MacroM α :=
  let lv := (if s.isOfKind ``postIncr then s[0] else s[1]).reprint.getD "x" |>.trimAscii.toString
  Macro.throwErrorAt s s!"`++` is not supported: write `{lv} += 1`"

/-- The innermost lvalue in `s`, `x`, `p->n`, `a[i]`, ..., whose last token ends at `pos`. -/
meta partial def lvalueEndingAt? (s : Syntax) (pos : String.Pos.Raw) : Option Syntax :=
  s.getArgs.findSome? (lvalueEndingAt? · pos) <|>
    if [``eVar, ``eIndex, ``eMember, ``eArrow, ``eParen, ``eDeref].contains s.getKind &&
        s.getTailPos? == some pos then some s
    else none

/-- Rejects `x++` and `++x` in `s`, part of `body`, a function's body, and a comment there that
reads as a decrement: `--x;`, which C would run and Lean skips, or `x--` and then `;`, `)` or `,`,
where the rest still parses, as `{ x--; }` does as a brace initializer. -/
meta partial def checkNoIncDec (body : Syntax) (s : Syntax := body) : MacroM Unit := do
  if s.isOfKind ``postIncr || s.isOfKind ``preIncr then incrError s
  match s with
  | .atom (.original _ _ ws _) _ | .ident (.original _ _ ws _) .. =>
    let cs := ws.toString.toList
    if let some (i, n, lv) := decrComment? cs then
      let start := (cs.take i).foldl (fun p c => p + c) ws.startPos
      let ref := Syntax.atom (.synthetic start ((cs.extract i (i + n)).foldl (· + ·) start)) ""
      Macro.throwErrorAt ref (decrMessage lv)
    if let '-' :: '-' :: r := cs then
      if endsDecr r then
        let ref := Syntax.atom (.synthetic ws.startPos (ws.startPos + '-' + '-')) ""
        let lv := (lvalueEndingAt? body ws.startPos).bind (·.unsetTrailing.reprint) |>.getD "x"
        Macro.throwErrorAt ref (decrMessage lv.trimAscii.toString)
  | _ => s.getArgs.forM (checkNoIncDec body ·)

/-- The assignment `lv = rhs`, or the compound assignment `lv op= rhs` if `compound`. -/
meta def transAssign (ctx : Ctx) (lv rhs : TSyntax `cexpr) (g : Term → Term → MacroM Term)
    (compound := false) : MacroM (Array (TSyntax `doElem)) := do
  let (pre, v, refs) ← transValueRefs ctx rhs
  -- The target is written after the right side is computed, but what reaches it, its indexes and
  -- pointers, and in a compound assignment the target itself, are read in an order C leaves open.
  let reads := if compound then readsOf ctx lv else pathReads ctx (unparen lv)
  let mut checks ← readChecks #[reads, #[]] #[#[], refs]
  for p in pathPointers lv do
    for (f, k, a) in refs do
      if let some c ← readCheck? p f k a (ptr := true) then checks := checks.push c
  -- The calls left in the value are where calls are made first; those in the target are not.
  let v : Term := ⟨placeCalls "made" (← storedAs rhs v)⟩
  return checks ++ pre ++ (← transAssignTerm lv v g).map (⟨placeCalls "target" ·⟩)

meta def transSimple (ctx : Ctx) (s : TSyntax `csimple) : MacroM (Array (TSyntax `doElem)) := do
  let raw := s.raw
  match raw.getKind with
  | ``assign => transAssign ctx ⟨raw[0]⟩ ⟨raw[2]⟩ fun _ v => pure v
  | ``compoundAssign =>
    let op := if raw[1].isAtom then raw[1].getAtomVal else raw[1][0].getAtomVal
    transAssign ctx ⟨raw[0]⟩ ⟨raw[2]⟩ (compoundOp op) (compound := true)
  | ``postIncr | ``preIncr => incrError raw
  | _ => Macro.throwErrorAt s "unsupported C statement"

meta def mkSeq (items : Array (TSyntax `doElem)) : MacroM (TSyntax ``Parser.Term.doSeq) :=
  if items.isEmpty then `(Lean.Parser.Term.doSeq| pure ()) else `(Lean.Parser.Term.doSeq| $[$items:doElem]*)

/-- `opt` is an optional syntax node; its first element, if present. -/
meta def optional? (opt : Syntax) : Option Syntax :=
  if opt.getNumArgs == 0 then none else some opt[0]

/-- `T *`: a pointer to one `T` on the heap. -/
meta def ptrType (t : TSyntax `ctype) : MacroM Term := do `(c_ptrty% ($(← transType t)))

meta def transDeclarators (ctx : Ctx) (d : Syntax) : MacroM (Array (TSyntax `doElem)) := do
  let isConst := (optional? d[0]).isSome
  let ty ← transType ⟨d[1]⟩
  let mut out := #[]
  for decl in d[2].getSepArgs do
    let x : Ident := ⟨decl[1]⟩
    let isPtr := (optional? decl[0]).isSome
    let init := (if decl[3].getNumArgs == 2 then some decl[3][1] else none).map (·[0])
    if isPtr then
      -- `T *x`: a pointer to one `T`, or a heap array if initialized with one. A `const` pointer
      -- points to `const` data: the variable itself may change.
      if decl[2].getNumArgs > 0 then
        -- `T *xs[N]`: an array of `N` pointers, `NULL` until set.
        let arr := decl[2].getArgs
        let some n := (if arr.size == 3 then optional? arr[1]! else none)
          | Macro.throwErrorAt decl "an array of pointers needs a length"
        if init.isSome then Macro.throwErrorAt decl "an array of pointers starts `NULL`; set its elements"
        let n : Term := ⟨placeCalls "length" (← transExpr ⟨n⟩)⟩
        out := out.push (← `(doElem| let mut $x:ident : Array (c_ptrty% ($ty)) :=
          Array.replicate (CIndex.toNat $n) c_null%))
        continue
      let value ← match init with
        | some i =>
          if i.getNumArgs == 3 && i[0].isToken "{" then
            Macro.throwErrorAt i "a pointer is initialized with an allocation, `NULL` or another pointer"
          let (pre, v) ← transValue ctx i
          out := out ++ pre
          `(c_ptr% ($ty) $v)
        | none => `((c_null% : c_ptrty% ($ty)))
      out := out.push (← `(doElem| let mut $x:ident := $value))
      continue
    let ty ← `(c_complete% ($ty))
    -- `[N]` or `[]`: the size is the second of three arguments.
    let arr := decl[2].getArgs
    let size ← (if arr.size == 3 then optional? arr[1]! else none).mapM fun n => do
      pure (⟨placeCalls "length" (← transExpr ⟨n⟩)⟩ : Term)
    let mut brace := init.filter fun i => i.getNumArgs == 3 && i[0].isToken "{"
    -- The calls in a brace initializer's values are made first, left to right.
    if let some b := brace then
      let (pre, b, _, _) ← hoistNested ctx b
      out := out ++ pre
      brace := some b
    let designated := brace.filter fun b => b[1].getSepArgs.any (·.isOfKind ``cfieldInit)
    let elems ← if designated.isSome then pure none
      else brace.mapM fun b => b[1].getSepArgs.mapM fun a => do storedAs a (← transExpr ⟨a⟩)
    let (declTy, value) ← match arr.isEmpty, init, elems, size with
      | false, _, some es, some n =>
        pure (← `(c_arrty% ($ty) (CIndex.toNat $n)),
          ← `(c_arrmk% ($ty) (CIndex.toNat $n) (arrayInit (CIndex.toNat $n) #[$es,*])))
      | false, _, some es, none => pure (← `(Array $ty), ← `(#[$es,*]))
      | false, none, _, some n =>
        pure (← `(c_arrty% ($ty) (CIndex.toNat $n)),
          ← `(c_arrmk% ($ty) (CIndex.toNat $n) (Array.replicate (CIndex.toNat $n) default)))
      | false, some i, none, size =>
        -- An array initialized from another, such as a string literal: `char s[8] = "abc";`
        -- pads it with zeros to the declared size.
        if designated.isSome then Macro.throwErrorAt decl "an array's initializer lists its elements"
        let (pre, v) ← transValue ctx i
        out := out ++ pre
        -- A string's array is fixed, as a list's is: its length is the declared one or the
        -- string's.
        let len? : Option Term ← match size, stringArrayLength? (some i) with
          | some n, some _ => pure (some (← `(CIndex.toNat $n)))
          | none, some k => pure (some ⟨Syntax.mkNumLit (toString k)⟩)
          | _, none => pure none
        if let some len := len? then
          pure (← `(c_arrty% ($ty) $len), ← `(c_arrmk% ($ty) $len (arrayInit $len ($v : Array $ty))))
        else
          let v ← match size with
            | some n => `(arrayInit (CIndex.toNat $n) ($v : Array $ty))
            | none => `(($v : Array $ty))
          pure (← `(Array $ty), v)
      | false, _, _, _ =>
        if designated.isSome then Macro.throwErrorAt decl "an array's initializer lists its elements"
        else Macro.throwErrorAt decl "an array needs a size or a `{...}` initializer"
      | true, _, some es, _ => pure (ty, ← `(c_init% ($ty) [$es,*]))
      | true, some i, none, _ =>
        if let some b := designated then pure (ty, ← designatedInit ty b[1].getSepArgs)
        else
          let (pre, v) ← transValue ctx i
          out := out ++ pre
          pure (ty, ← storedAs i v)
      | true, none, _, _ => pure (ty, ← `(default))
    out := out.push <| ← if isConst then `(doElem| let $x:ident : $declTy := $value)
      else `(doElem| let mut $x:ident : $declTy := $value)
  return out

/-- Whether `s` contains `kind` outside nested statements of the kinds in `stop`. -/
meta partial def containsKind (kind : SyntaxNodeKind) (stop : List SyntaxNodeKind) (s : Syntax) :
    Bool :=
  s.isOfKind kind ||
    (!stop.any s.isOfKind && s.getArgs.any (containsKind kind stop))

meta def loopKinds : List SyntaxNodeKind := [``sWhile, ``sDoWhile, ``sFor]

/-- Whether control never continues past `s`: it ends in `return` or `continue` on every path. -/
meta partial def leavesSwitch (s : Syntax) : Bool :=
  match s.getKind with
  | ``sReturn | ``sContinue => true
  | ``sBlock => s[0][1].getArgs.back?.any leavesSwitch
  | ``sIf => (optional? s[5]).isSome && leavesSwitch s[4] && leavesSwitch s[5][1]
  | _ => false

/-- `(a, (b, (c, ...)))`. -/
meta def mkPair (ts : Array Term) : MacroM Term := do
  let some last := ts.back? | `(())
  ts.pop.foldrM (fun t acc => `(($t, $acc))) last

/-- `A × (B × ...)`. -/
meta def mkProd (ts : Array Term) : MacroM Term := do
  let some last := ts.back? | `(Unit)
  ts.pop.foldrM (fun t acc => `($t × $acc)) last

/-- `return v`, with the references the function returns. -/
meta def returnWith (ctx : Ctx) (v : Term) : MacroM (TSyntax `doElem) := do
  if ctx.refs.isEmpty then `(doElem| return $v)
  else `(doElem| return ($v, $(← mkPair (ctx.refs.map (⟨·.raw⟩)))))

/-- Variables assigned as a whole somewhere in `s`: `x = ...`, `x += ...`. -/
meta partial def assignedPlain (s : Syntax) : Array Name :=
  let here :=
    if (s.isOfKind ``assign || s.isOfKind ``compoundAssign) &&
        s[0].isOfKind ``eVar && s[0][0].getId.isAtomic then #[s[0][0].getId]
    else #[]
  s.getArgs.foldl (fun acc a => acc ++ assignedPlain a) here

/-- Variables assigned anywhere in `s`, including through `&` and as arguments of calls, which
may write them back. -/
meta partial def assignedVars (s : Syntax) : Array Name :=
  let here :=
    if s.isOfKind ``assign || s.isOfKind ``compoundAssign then rootVar s[0]
    else if s.isOfKind ``eAddr then rootVar s[1]
    else if s.isOfKind ``eCall && !readOnlyCalls.contains s[0].getId.eraseMacroScopes then
      s[2].getSepArgs.foldl (fun acc a =>
        let a := unparen a
        if a.isOfKind ``eVar then acc ++ rootVar a else acc) #[]
    else #[]
  s.getArgs.foldl (fun acc a => acc ++ assignedVars a) here
where
  rootVar (lv : Syntax) : Array Name :=
    if lv.isIdent then #[lv.getId.components.head!]
    else if lv.getNumArgs > 0 then rootVar lv[if lv.isOfKind ``eDeref || lv.isOfKind ``eParen then 1 else 0]
    else #[]

/--
The lower bound `c ≤ v` a `for` loop keeps for its variable `v`: `v` starts at the literal `c` (in
the initializer, declared or assigned), steps by one (`v += 1`, which the condition
`v < n` keeps from wrapping), and the body never assigns it. Its body then tests the bound, which
always holds, so that an array access may prove an index like `v - 1` in bounds.
-/
meta def forLowerBound? (init : Option Syntax) (cond : Option Syntax) (steps : Array Syntax)
    (body : Syntax) : Option (Ident × Syntax) := do
  let init ← init
  let (v, lit) ← if init[0].isOfKind ``cvardecl then
      let decls := init[0][2].getSepArgs
      let [d] := decls.toList | none
      guard (d[2].getNumArgs == 0)
      let some e := (if d[3].getNumArgs == 2 then some d[3][1][0] else none) | none
      pure ((⟨d[1]⟩ : Ident), e)
    else
      let [a] := init[0].getSepArgs.toList | none
      guard (a.isOfKind ``assign && a[0].isOfKind ``eVar)
      pure (⟨a[0][0]⟩, a[2])
  guard (lit.isOfKind ``eNum)
  let [st] := steps.toList | none
  -- The operator is a node holding the token, being one of several.
  guard (st.isOfKind ``compoundAssign && st[1][0].isToken "+=" && st[0].isOfKind ``eVar &&
    st[2].isOfKind ``eNum && st[2][0].isNatLit? == some 1 && st[0][0].getId == v.getId)
  -- `v < n` keeps the step from wrapping around.
  let c ← cond
  guard (binaryOp? ⟨c⟩ == some "<" && c[0].isOfKind ``eVar && c[0][0].getId == v.getId)
  guard (!(assignedVars body).contains v.getId)
  return (v, lit[0])

mutual

meta partial def transStmts (ctx : Ctx) (ss : Array Syntax) : MacroM (Array (TSyntax `doElem)) :=
  ss.foldlM (init := #[]) fun acc s => do return acc ++ (← transStmt ctx ⟨s⟩)

/-- The statements of a loop or branch body. -/
meta partial def transBodyItems (ctx : Ctx) (s : Syntax) : MacroM (Array (TSyntax `doElem)) :=
  if s.isOfKind ``sBlock then transStmts ctx s[0][1].getArgs else transStmts ctx #[s]

meta partial def transBody (ctx : Ctx) (s : Syntax) : MacroM (TSyntax ``Parser.Term.doSeq) := do
  mkSeq (← transBodyItems ctx s)

meta partial def transStmt (ctx : Ctx) (s : TSyntax `cstmt) : MacroM (Array (TSyntax `doElem)) := do
  let raw := s.raw
  -- `T *p = ...;` also parses as an assignment to `T * p`, which cannot be assigned to.
  if raw.isOfKind choiceKind then
    if let some d := raw.getArgs.find? (·.isOfKind ``sDecl) then
      return ← transStmt ctx ⟨d⟩
  match raw.getKind with
  | ``sBlock =>
    let items ← transStmts ctx raw[0][1].getArgs
    -- A nested `do` keeps the block's declarations local to it, as in C.
    if items.isEmpty then return #[] else return #[← `(doElem| do $[$items:doElem]*)]
  | ``sDecl => transDeclarators ctx raw[0]
  | ``sSimple => transSimple ctx ⟨raw[0]⟩
  | ``sReturn =>
    match optional? raw[1] with
    | some e =>
      let (pre, v) ← transValue ctx e
      return pre.push (← returnWith ctx (← storedAs e v))
    | none => return #[← returnWith ctx (← `(()))]
  | ``sExpr =>
    -- A precondition, which the core does not check, as C with `NDEBUG` does not; the printer
    -- assumes it, and checks that each call meets it (see docs/printing-c.md).
    if let some c := assertCond? raw then
      return #[← `(doElem| let _ := $(← transCond ⟨c⟩))]
    match ← hoistCall? ctx raw[0] with
    | some (items, _) => return items
    | none =>
      -- A call without references has no effect; it is still elaborated, to check it. The calls in
      -- it, or in another expression, `c && f(&x);`, are made first, as in a `return`.
      let (pre, e, _, _) ← hoistNested ctx raw[0]
      return pre.push (← `(doElem| let _ := $(← transExpr ⟨e⟩)))
  | ``sBreak => return #[← `(doElem| break)]
  | ``sContinue => return #[← `(doElem| continue)]
  -- Each condition is a hypothesis `h` where it holds, from which an array access may prove its
  -- index in bounds (`c_bounds`) and skip the check.
  | ``sIf =>
    let (pre, cond, _, _) ← hoistNested ctx raw[2]
    let c ← transCond ⟨cond⟩
    let t ← transBody ctx raw[4]
    match optional? raw[5] with
    | some _ => return pre.push (← `(doElem| if h : $c then $t else $(← transBody ctx raw[5][1])))
    | none => return pre.push (← `(doElem| if h : $c then $t))
  | ``sWhile =>
    let (pre, cond, _, _) ← hoistNested ctx raw[2]
    let c ← transCond ⟨cond⟩
    let body ← transBody ctx raw[4]
    unless pre.isEmpty do
      -- A condition calling functions that write back runs them at the top of each iteration.
      let exit ← `(doElem| if !$c then break)
      let rest ← `(doElem| if h : $c then $body)
      let loop ← mkSeq (pre ++ #[exit, rest])
      return #[← `(doElem| while true do $loop)]
    -- The loop stays `while c`, whose exit loop proofs rely on; the body tests `c` again for
    -- the hypothesis, which the C compiler sees is already known.
    return #[← `(doElem| while $c do if h : $c then $body)]
  | ``sDoWhile =>
    let body ← transBodyItems ctx raw[1]
    -- A condition calling functions that write back runs them each time it is checked.
    let (pre, cond, _, _) ← hoistNested ctx raw[4]
    let c ← transCond ⟨cond⟩
    let exit ← `(doElem| if !$c then break)
    if containsKind ``sContinue loopKinds raw[1] then
      -- `continue` jumps to the condition, so the condition is checked at the top of each
      -- iteration after the first. Each loop's flag has its own name: Lean rejects a `let mut`
      -- that shadows another, as a nested loop's would.
      let first : Ident ← withFreshMacroScope `(first)
      let check ← if pre.isEmpty then `(doElem| if !$first && !$c then break)
        else `(doElem| if !$first then $(← mkSeq (pre.push exit)))
      let clear ← `(doElem| $first:ident := false)
      let loop ← mkSeq (#[check, clear] ++ body)
      return #[← `(doElem| do
        let mut $first:ident := true
        while true do $loop)]
    let loop ← mkSeq (body ++ pre.push exit)
    return #[← `(doElem| while true do $loop)]
  | ``sFor =>
    let init ← match optional? raw[2] with
      | some i =>
        let i := i[0]
        if i.isOfKind ``cvardecl then transDeclarators ctx i
        else i.getSepArgs.foldlM (fun acc s => (acc ++ ·) <$> transSimple ctx ⟨s⟩) #[]
      | none => pure #[]
    -- A condition calling functions that write back runs them before each test of it.
    let (pre, c) ← match optional? raw[4] with
      | some c => do
        let (pre, cond, _, _) ← hoistNested ctx c
        pure (pre, ← transCond ⟨cond⟩)
      | none => pure (#[], ← `(true))
    let steps ← raw[6].getSepArgs.foldlM (fun acc s => (acc ++ ·) <$> transSimple ctx ⟨s⟩) #[]
    let body ← transBodyItems ctx raw[8]
    let loop ← if containsKind ``sContinue loopKinds raw[8] then
        -- `continue` must still run the step, so the step runs at the top of each iteration
        -- after the first. The flag has its own name, as in a `do`-`while`.
        let first : Ident ← withFreshMacroScope `(first)
        let step ← `(doElem| if $first then $first:ident := false else $(← mkSeq steps))
        let exit ← `(doElem| if !$c then break)
        let decl ← `(doElem| let mut $first:ident := true)
        let loop ← `(doElem| while true do $(← mkSeq (#[step] ++ pre ++ #[exit] ++ body)))
        pure #[decl, loop]
      else
        let seq ← mkSeq (body ++ steps)
        let seq ← match forLowerBound? (optional? raw[2]) (optional? raw[4]) raw[6].getSepArgs raw[8] with
          | some (v, lit) =>
            -- Always true (`forLowerBound?`); a hypothesis for the body's array accesses.
            let lo : Term := ⟨lit⟩
            `(Lean.Parser.Term.doSeq| if h : decide ($lo ≤ $v) then $seq else break)
          | none => pure seq
        if pre.isEmpty then pure #[← `(doElem| while $c do if h : $c then $seq)]
        else
          let exit ← `(doElem| if !$c then break)
          let rest ← `(doElem| if h : $c then $seq)
          pure #[← `(doElem| while true do $(← mkSeq (pre ++ #[exit, rest])))]
    -- A nested `do` scopes the loop variable to the loop, as in C.
    let items := init ++ loop
    return #[← `(doElem| do $[$items:doElem]*)]
  | ``sSwitch => transSwitch ctx ⟨raw[2]⟩ raw[5].getArgs
  | _ => Macro.throwErrorAt s "unsupported C statement"

/-- A `switch` whose cases each end in `break`, `return` or `continue`, or share a body by
listing several labels before it (`case 1: case 2: ...`). Other fallthrough is rejected. -/
meta partial def transSwitch (ctx : Ctx) (e : TSyntax `cexpr) (cases : Array Syntax) :
    MacroM (Array (TSyntax `doElem)) := do
  let scrutinee ← `(scrutinee)
  let mut labels : Array Term := #[]
  let mut isDefault := false
  let mut arms : Array (Term × TSyntax ``Parser.Term.doSeq) := #[]
  let mut defaultArm : Option (TSyntax ``Parser.Term.doSeq) := none
  let mut idx := 0
  for c in cases do
    idx := idx + 1
    -- `case <expr>` has two parts, `default` one, possibly inside a group node.
    let label := if c[0].getNumArgs == 1 then c[0][0] else c[0]
    if label.getNumArgs == 2 then labels := labels.push ⟨placeCalls "case" (← transExpr ⟨label[1]⟩)⟩
    else isDefault := true
    let stmts := c[2].getArgs.map (·[0])
    if stmts.isEmpty then continue
    let last := stmts.back!
    let stmts ← if last.isOfKind ``sBreak then pure stmts.pop
      else if leavesSwitch last || idx == cases.size then
        pure stmts
      else
        Macro.throwErrorAt c "falling through to the next case is not supported; end the case with `break`"
    for st in stmts do
      if containsKind ``sBreak (``sSwitch :: loopKinds) st then
        Macro.throwErrorAt st "`break` inside a case is supported only as its last statement"
    let seq ← mkSeq (← transStmts ctx stmts)
    if isDefault then
      defaultArm := some seq
    else
      let tests ← labels.mapM fun l => `(c_case% $scrutinee $l)
      let cond ← tests[1:].foldlM (fun acc t => `($acc || $t)) tests[0]!
      arms := arms.push (cond, seq)
    labels := #[]
    isDefault := false
  let mut chain : Option (TSyntax `doElem) := none
  for (cond, seq) in arms.reverse do
    chain := some <| ← match chain, defaultArm with
      | some rest, _ => `(doElem| if $cond then $seq else $(← mkSeq #[rest]))
      | none, some d => `(doElem| if $cond then $seq else $d)
      | none, none => `(doElem| if $cond then $seq)
  -- The calls in the value that write back are made before it, even where no case tests it.
  let (pre, e, _, _) ← hoistNested ctx e
  let bind ← `(doElem| let $(⟨scrutinee⟩):ident := $(← transExpr ⟨e⟩))
  match chain, defaultArm with
  | some c, _ => return pre ++ #[bind, c]
  | none, some d => return pre.push (← `(doElem| do $d))
  | none, none => return pre

end

/-! ## Declarations -/

/-- The element types and lengths of the local arrays in `s` that `transDeclarators` makes fixed:
those with a length and no initializer or a list of elements, and those a string initializes. -/
meta partial def fixedArrayDecls (s : Syntax) : MacroM (Array (Term × Term)) := do
  let mut here := #[]
  if s.isOfKind ``cvardecl then
    for decl in s[2].getSepArgs do
      let arr := decl[2].getArgs
      let init := (if decl[3].getNumArgs == 2 then some decl[3][1] else none).map (·[0])
      let listOrNone := init.all fun i => i.getNumArgs == 3 && i[0].isToken "{" &&
        !i[1].getSepArgs.any (·.isOfKind ``cfieldInit)
      if arr.size == 3 && (optional? decl[0]).isNone then
        if let some n := optional? arr[1]! then
          if listOrNone || (stringArrayLength? init).isSome then
            let n : Term := ⟨placeCalls "length" (← transExpr ⟨n⟩)⟩
            here := here.push (← transType ⟨s[1]⟩, ← `(CIndex.toNat $n))
        else if let some k := stringArrayLength? init then
          here := here.push (← transType ⟨s[1]⟩, Syntax.mkNumLit (toString k))
  return (← s.getArgs.mapM fixedArrayDecls).foldl (· ++ ·) here

/-- Arrays of pointers declared anywhere in `s`, `T *xs[N]`. -/
meta partial def pointerArrays (s : Syntax) : Array Name :=
  let here := if s.isOfKind ``cdeclarator && s[2].getNumArgs > 0 && s[0].getNumArgs > 0 then
    #[s[1].getId] else #[]
  s.getArgs.foldl (fun acc a => acc ++ pointerArrays a) here

/-- Array and pointer variables declared anywhere in `s`. -/
meta partial def arrayLocals (s : Syntax) : Array Name :=
  let here := if s.isOfKind ``cdeclarator && (s[2].getNumArgs > 0 || s[0].getNumArgs > 0) then
    #[s[1].getId] else #[]
  s.getArgs.foldl (fun acc a => acc ++ arrayLocals a) here

/-- Whether `s` uses the pointer `x` as a value: anything but `x->m`, `*x`, `x[i]` and passing it
on to a call, such as comparing it with `NULL`, assigning it or returning it. -/
meta partial def usesPointerValue (x : Name) (s : Syntax) : Bool :=
  let isX (e : Syntax) := (unparen e).isOfKind ``eVar && (unparen e)[0].getId == x
  match s.getKind with
  | ``eArrow => !isX s[0] && usesPointerValue x s[0]
  | ``eDeref => !isX s[1] && usesPointerValue x s[1]
  | ``eIndex => (!isX s[0] && usesPointerValue x s[0]) || usesPointerValue x s[2]
  -- Passed on to a call, it is passed as it was taken: the call converts it if the callee takes a
  -- pointer (`c_arg%`).
  | ``eCall => s[2].getSepArgs.any fun a => !isX a && usesPointerValue x a
  | ``eVar => s[0].getId == x
  | _ => s.getArgs.any (usesPointerValue x)

/-- Variables written through: the roots of assigned paths such as `x->m` or `x[i]`, of `&`
operands, and of arguments of calls, which may write them back. -/
meta partial def writtenThrough (s : Syntax) : Array Name :=
  let here :=
    if s.isOfKind ``assign || s.isOfKind ``compoundAssign then
      if isPlainVar ⟨s[0]⟩ then #[] else assignedVars.rootVar s[0]
    else if s.isOfKind ``eAddr then assignedVars.rootVar s[1]
    else if s.isOfKind ``eCall && !readOnlyCalls.contains s[0].getId.eraseMacroScopes then
      s[2].getSepArgs.foldl (fun acc a =>
        let a := unparen a
        if a.isOfKind ``eVar then acc ++ assignedVars.rootVar a else acc) #[]
    else #[]
  s.getArgs.foldl (fun acc a => acc ++ writtenThrough a) here

/-- The variables at the root of members passed to calls, `f(x->next)`: a pointer, which the
callee may write through. -/
meta partial def memberArgRoots (s : Syntax) : Array Name :=
  let here := if s.isOfKind ``eCall && !readOnlyCalls.contains s[0].getId.eraseMacroScopes then
      s[2].getSepArgs.foldl (fun acc a =>
        let a := unparen a
        if a.isOfKind ``eArrow || a.isOfKind ``eMember then acc ++ assignedVars.rootVar a else acc) #[]
    else #[]
  s.getArgs.foldl (fun acc a => acc ++ memberArgRoots a) here

/-- Variables `s` evidently keeps: returned, or assigned as a whole to a variable or member. -/
meta partial def keptVars (s : Syntax) : Array Name :=
  let plain (e : Syntax) : Array Name :=
    let e := unparen e
    if e.isOfKind ``eVar && e[0].getId.isAtomic then #[e[0].getId] else #[]
  let here :=
    if s.isOfKind ``sReturn then (optional? s[1]).map plain |>.getD #[]
    else if s.isOfKind ``assign then plain s[2]
    else #[]
  s.getArgs.foldl (fun acc a => acc ++ keptVars a) here

/-- Whether `e` allocates a heap array: `malloc(sizeof(T) * n)`, or `calloc(n, sizeof(T))` for
`n` other than `1`. -/
meta def isArrayAlloc (e : Syntax) : Bool :=
  let e := unparen e
  e.isOfKind ``eCall && match e[0].getId.eraseMacroScopes, e[2].getSepArgs.toList with
    | `malloc, [a] => binaryOp? ⟨unparen a⟩ == some "*"
    | `calloc, [n, _] => !((unparen n).isOfKind ``eNum && (unparen n)[0].isNatLit? == some 1)
    | _, _ => false

/-- The pointer variables declared in `s` with a heap array, `T *xs = calloc(n, sizeof(T))`. -/
meta partial def arrayPointers (s : Syntax) : Array Name :=
  let here := if s.isOfKind ``cdeclarator && s[0].getNumArgs > 0 && s[2].getNumArgs == 0 &&
      s[3].getNumArgs == 2 && isArrayAlloc s[3][1][0] then #[s[1].getId] else #[]
  s.getArgs.foldl (fun acc a => acc ++ arrayPointers a) here

/-- Whether `s` returns a heap array: an allocation of one, or a variable holding one. -/
meta partial def returnsArray (arrays : Array Name) (s : Syntax) : Bool :=
  (s.isOfKind ``sReturn && (optional? s[1]).any fun e =>
    isArrayAlloc e || ((unparen e).isOfKind ``eVar && arrays.contains (unparen e)[0].getId)) ||
  s.getArgs.any (returnsArray arrays)

/-- The functions whose results `s` may return: called in a `return`, or initializing a pointer
variable that a `return` gives. -/
meta partial def returnedCalls (s : Syntax) : Array Ident := Id.run do
  let returned := returnedVars s
  let mut out := #[]
  for (x, e) in pointerInits s do
    if returned.contains x then if let some f := callee? e then out := out.push f
  return out ++ returnCalls s
where
  callee? (e : Syntax) : Option Ident :=
    let e := unparen e
    if e.isOfKind ``eCall then some ⟨e[0]⟩ else none
  returnCalls (s : Syntax) : Array Ident :=
    let here := if s.isOfKind ``sReturn then ((optional? s[1]).bind callee?).toArray else #[]
    s.getArgs.foldl (fun acc a => acc ++ returnCalls a) here
  returnedVars (s : Syntax) : Array Name :=
    let here := if s.isOfKind ``sReturn then (optional? s[1]).bind (fun e =>
        let e := unparen e
        if e.isOfKind ``eVar then some e[0].getId else none) |>.toArray else #[]
    s.getArgs.foldl (fun acc a => acc ++ returnedVars a) here
  pointerInits (s : Syntax) : Array (Name × Syntax) :=
    let here := if s.isOfKind ``cdeclarator && s[0].getNumArgs > 0 && s[3].getNumArgs == 2 then
      #[(s[1].getId, s[3][1][0])] else #[]
    s.getArgs.foldl (fun acc a => acc ++ pointerInits a) here

/-- Whether `s` subscripts the variable `x`, `x[i]`. -/
meta partial def subscripts (x : Name) (s : Syntax) : Bool :=
  (s.isOfKind ``eIndex && (unparen s[0]).isOfKind ``eVar && (unparen s[0])[0].getId == x) ||
  s.getArgs.any (subscripts x)

/-- What `renameShadowed` knows at a point in a function's body. -/
structure RenameState where
  /-- The names locals in scope are renamed to. -/
  map : Std.HashMap Name Name := {}
  /-- Every name declared so far in the function, in any scope. -/
  seen : Std.HashSet Name := {}
  /-- Every identifier in the function, which new names avoid. -/
  taken : Std.HashSet Name := {}

/-- The identifiers in `s`. -/
meta partial def identsIn (s : Syntax) : Array Name :=
  if s.isIdent then #[s.getId] else s.getArgs.foldl (fun acc a => acc ++ identsIn a) #[]

/--
`body` with each local declared again under a name already used in the function, as `i` in two
loops, renamed within its scope. Lean's `do` notation does not let a mutable variable be declared
twice in one function, even in sibling blocks, where C does.
-/
meta partial def renameShadowed (params : Array Name) (body : Syntax) : Syntax :=
  let taken := (identsIn body ++ params).foldl (·.insert ·) {}
  (go body).run' { seen := params.foldl (·.insert ·) {}, taken }
where
  go (s : Syntax) : StateM RenameState Syntax := do
    match s.getKind with
    | ``sBlock | ``sFor | ``sSwitch =>
      -- A block's declarations, a `for`'s variable and a `switch`'s, which is one block, are
      -- their own.
      let saved := (← get).map
      let s ← s.setArgs <$> s.getArgs.mapM go
      modify fun st => { st with map := saved }
      return s
    | ``cdeclarator =>
      let s := s.setArg 3 (← go s[3])
      let x := s[1].getId
      let st ← get
      let mut y := x
      if st.seen.contains x then
        let mut k := 1
        while st.taken.contains (.mkSimple s!"{x}_{k}") do k := k + 1
        y := .mkSimple s!"{x}_{k}"
      modify fun st => { st with map := st.map.insert x y, seen := st.seen.insert x,
                                 taken := st.taken.insert y }
      return if y == x then s else s.setArg 1 (mkIdentFrom s[1] y)
    | ``eVar =>
      let n := s[0].getId
      match n.components with
      | root :: rest =>
        match (← get).map.get? root with
        | some y => if y == root then return s else
          return s.setArg 0 (mkIdentFrom s[0] (rest.foldl (· ++ ·) y))
        | none => return s
      | [] => return s
    | ``eArrow | ``eMember => return s.setArg 0 (← go s[0])
    | ``eCall => return s.setArg 2 (← go s[2])
    | ``cfieldInit => return s.setArg 3 (← go s[3])
    | _ => return s.setArgs (← s.getArgs.mapM go)

/-- `s` without the arguments of its calls. -/
meta partial def withoutCallArgs (s : Syntax) : Syntax :=
  if s.isOfKind ``eCall then s.setArg 2 Syntax.missing
  else s.setArgs (s.getArgs.map withoutCallArgs)

/-- Whether `s` calls the function `f`. -/
meta partial def callsItself (f : Name) (s : Syntax) : Bool :=
  (s.isOfKind ``eCall && s[0].getId == f) || s.getArgs.any (callsItself f)

/-- The out-parameters among `params`: `T **p`, a reference to the caller's `T *`. -/
meta def outParams (params : Array Syntax) : Array Name :=
  params.filterMap fun p => if p[2].getNumArgs == 2 then (optional? p[3]).map (·.getId) else none

/-- `s` with each out-parameter `p` read as the caller's pointer it refers to: `*p` is that
pointer, and `p` passed on to a call is passed as `&` of it. Any other use of `p` itself is an
error: what it refers to is never `NULL`, and cannot be kept. -/
meta partial def outParamBody (outs : Array Name) (s : Syntax) : MacroM Syntax := do
  let isOut (e : Syntax) := (unparen e).isOfKind ``eVar && outs.contains (unparen e)[0].getId
  match s.getKind with
  | ``eDeref => if isOut s[1] then return unparen s[1] else return s.setArg 1 (← outParamBody outs s[1])
  | ``eCall =>
    let args ← s[2].getArgs.mapM fun a => do
      if isOut a then return Syntax.node .none ``eAddr #[mkAtomFrom a "&", unparen a]
      else outParamBody outs a
    return s.setArg 2 (s[2].setArgs args)
  | ``eVar =>
    let x := s[0].getId
    if outs.contains x then
      Macro.throwErrorAt s s!"`{x}` refers to the caller's pointer, which is never `NULL` and \
        cannot be kept: use `*{x}`, or pass `{x}` on to a call"
    return s
  | _ => return s.setArgs (← s.getArgs.mapM (outParamBody outs))

/-- The headers a function is about any provider of: each with its hidden parameter's name, and the
calls to pass them to (see `Ctx.headerCalls`). -/
structure HeaderUse where
  headers : Array CHeader := #[]
  calls : Array (Name × Array Name) := #[]

/-- The hidden parameters for `headers`: the type of each root, then what makes it a provider of its
headers. -/
meta def headerBinders (headers : Array CHeader) :
    MacroM (Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  let mut out := #[]
  let mut roots : Array Name := #[]
  for h in headers do
    if roots.contains h.root then continue
    roots := roots.push h.root
    let x := mkIdent (headerVar h.root)
    out := out.push (← `(Lean.Parser.Term.bracketedBinderF| {$x : Type}))
    for g in headers do
      if g.root == h.root then
        out := out.push (← `(Lean.Parser.Term.bracketedBinderF| [$(mkCIdent g.name) $x]))
  return out

/-- The declarations of the function `d`. `handles` are its parameters `T *p` that are handles
(`CHandle`), which nothing can be written through: they are never references. `use` are the headers
it is about any provider of, whose structs' names in `d` are already their hidden parameters. -/
meta def transFun (d : Syntax) (handles : Array Name := #[]) (use : HeaderUse := {}) :
    MacroM (Array (TSyntax `command)) := do
  let paramNames := d[6].getSepArgs.filterMap fun p => (optional? p[3]).map (·.getId)
  let d := d.setArg 8 (renameShadowed paramNames d[8])
  -- An out-parameter `T **p` is the caller's `T *`, which the function may assign through `*p`:
  -- from here on it is that pointer, `p`, handed back as a reference.
  let outs := outParams d[6].getSepArgs
  let d := d.setArg 8 (← outParamBody outs d[8])
  let isStatic := (optional? d[0]).isSome
  let isInline := (optional? d[1]).isSome
  let name : Ident := ⟨d[4]⟩
  let params := d[6].getSepArgs
  let body := d[8][1].getArgs
  if let some a := misplacedAssert? d[8] then
    Macro.throwErrorAt a "`assert` states a precondition: only the statements a function begins \
      with can be one"
  for s in body do
    if let some a := assertCall? s then
      let some c := assertCond? s | Macro.throwErrorAt a "`assert` takes one condition"
      if containsKind ``eCall [] c then
        Macro.throwErrorAt c "a precondition cannot call a function"
  let views := params.filterMap fun p =>
    if (optional? p[0]).isSome && (optional? p[2]).isSome then (optional? p[3]).map (·.getId) else none
  -- A member of a pointer passed to a call may be written through, which writes the pointer.
  let viaMembers := (memberArgRoots d[8]).filter (!views.contains ·)
  let assigned := assignedVars d[8] ++ viaMembers
  let through := writtenThrough d[8] ++ viaMembers
  let mut binders ← headerBinders use.headers
  let mut rebinds : Array (TSyntax `doElem) := #[]
  let mut refs : Array Ident := #[]
  let mut refTypes : Array Term := #[]
  let mut refIdx : Array Nat := #[]
  let mut ptrIdx : Array Nat := #[]
  let mut declIdx : Array Nat := #[]
  let mut arrays := arrayLocals d[8]
  for (p, k) in params.zipIdx do
    let isConst := (optional? p[0]).isSome
    let t : TSyntax `ctype := ⟨p[1]⟩
    let isPtr := (optional? p[2]).isSome
    match optional? p[3] with
    | some _ =>
      let x : Ident := ⟨p[3][0]⟩
      let isOut := outs.contains x.getId
      if isOut && p[3][1].getNumArgs > 0 then
        Macro.throwErrorAt p "an array of pointers as a parameter is not supported"
      -- `T *const *p`: the caller's pointer cannot be assigned.
      if isOut && (optional? p[2][0][1]).isSome && (assignedPlain d[8]).contains x.getId then
        Macro.throwErrorAt p[3] s!"`*{x.getId}` is `const`: it cannot be assigned"
      -- `T *p` subscripted, `p[i]`, is an array, as `T p[]` is.
      let isArray := !isOut && (p[3][1].getNumArgs > 0 || (isPtr && subscripts x.getId d[8]))
      -- A pointer used only through `x->m`, `*x` and `x[i]` takes the value; one used as a
      -- pointer, compared with `NULL`, assigned or passed on, is one.
      let pointer := isOut || (isPtr && !isArray && usesPointerValue x.getId d[8])
      if pointer then ptrIdx := ptrIdx.push k
      if isPtr || isArray || isOut then declIdx := declIdx.push k
      let mut ty ← if pointer then ptrType t
        else if isPtr && !isArray then `(c_valty% ($(← transType t))) else transType t
      -- An array is whatever storage the caller has (`CArray`), so a fixed array is passed as it is.
      if isArray then
        let σ := mkIdentFrom x (.mkSimple s!"__{x.getId.toString}_storage")
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| {$σ : Type}))
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| [CArray $σ $ty]))
        ty := σ
      binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($x : $ty)))
      if isPtr || isArray then arrays := arrays.push x.getId
      if assigned.contains x.getId then
        rebinds := rebinds.push (← `(doElem| let mut $x:ident := $x))
      -- A pointer the function also assigns, as `reverse(list)` walks its list, or returns or
      -- stores, is the function's own: the move check counts it as kept, so the caller has no
      -- object to see the writes in.
      let owned := pointer && ((assignedPlain d[8]).contains x.getId || (keptVars d[8]).contains x.getId)
      -- A `const` pointer or array is never written back: passing it on to a call passes it on
      -- `const`, as C requires; writing through it here is an error.
      if isConst && (writtenThrough (withoutCallArgs d[8])).contains x.getId then
        Macro.throwErrorAt p[3] s!"`{x.getId}` points to `const` data: it cannot be written through"
      -- An out-parameter the function assigns or writes through goes back to the caller, even
      -- `const T **p`, whose `*p` the function may point at other `const` data.
      if isOut && (assigned.contains x.getId || through.contains x.getId) ||
          (isPtr || isArray) && through.contains x.getId && !owned && !isConst && !isOut &&
            !handles.contains x.getId then
        refs := refs.push x
        refTypes := refTypes.push ty
        refIdx := refIdx.push k
    | none =>
      unless scalarName? t == some "void" && params.size == 1 && !isPtr do
        Macro.throwErrorAt p "parameter needs a name"
  let ctx : Ctx := { refs, arrays, views, ptrArrays := pointerArrays d[8],
                     headerCalls := use.calls }
  -- `T *f(...)` returning a heap array returns `Array T`: one it allocates, or, decided when
  -- elaborating, one a function it calls returns.
  let retTy ← if (optional? d[3]).isSome then
      let elem ← transType ⟨d[2]⟩
      if returnsArray (arrayPointers d[8]) d[8] then `(c_heaparr% ($elem))
      else
        let calls := (returnedCalls d[8]).filter (·.getId != name.getId)
        if calls.isEmpty then ptrType ⟨d[2]⟩ else `(c_retty% ($elem) $calls*)
    else transType ⟨d[2]⟩
  let mut items := rebinds ++ (← transStmts ctx body)
  -- A `void` function returning references returns them when control reaches its end.
  if !refs.isEmpty && scalarName? ⟨d[2]⟩ == some "void" && (optional? d[3]).isNone &&
      !(body.back?.any (·.isOfKind ``sReturn)) then
    items := items.push (← returnWith ctx (← `(())))
  let retTy ← if refs.isEmpty then pure retTy else `($retTy × $(← mkProd refTypes))
  let seq ← mkSeq items
  let bodyTerm ← `(Id.run do $seq)
  -- A function calling itself is a `def` if its recursion provably ends (`c_decreasing`, as a walk
  -- down a list does), otherwise `partial`.
  let cmd ← match isStatic, isInline, callsItself name.getId d[8] with
    | true, _, true => do
      let total ← `(command| @[expose] private def $name $binders* : $retTy := $bodyTerm
        decreasing_by all_goals c_decreasing)
      let part ← `(command| @[expose] private partial def $name $binders* : $retTy := $bodyTerm)
      pure ⟨Syntax.node .none ``cTotal #[Syntax.atom .none "cstyle_total%", total, part]⟩
    | false, _, true => do
      let total ← `(command| @[expose] public def $name $binders* : $retTy := $bodyTerm
        decreasing_by all_goals c_decreasing)
      let part ← `(command| @[expose] public partial def $name $binders* : $retTy := $bodyTerm)
      pure ⟨Syntax.node .none ``cTotal #[Syntax.atom .none "cstyle_total%", total, part]⟩
    | true, true, _ => `(command| @[expose, inline] private def $name $binders* : $retTy := $bodyTerm)
    | true, false, _ => `(command| @[expose] private def $name $binders* : $retTy := $bodyTerm)
    | false, true, _ => `(command| @[expose, inline] public def $name $binders* : $retTy := $bodyTerm)
    | false, false, _ => `(command| @[expose] public def $name $binders* : $retTy := $bodyTerm)
  -- The fixed arrays the body's local arrays are, declared first.
  let fixed ← (← fixedArrayDecls d[8]).mapM fun (t, n) =>
    `(command| cstyle_fixed_array% ($t) ($n))
  -- Then the move check, which needs the function and those it calls declared.
  let moves : TSyntax `command := ⟨Syntax.node .none `CStyle.cMoves #[Syntax.atom .none "cstyle_moves%", d]⟩
  -- The references go first, for recursive calls.
  let refsName := mkIdentFrom name (name.getId ++ `cRefs)
  let refsLit := Syntax.mkStrLit (",".intercalate (refIdx.toList.map toString))
  let refsCmd ← if isStatic then `(command| private def $refsName : String := $refsLit)
    else `(command| @[expose] public def $refsName : String := $refsLit)
  let ptrsName := mkIdentFrom name (name.getId ++ `cPtrParams)
  let ptrsLit := Syntax.mkStrLit (",".intercalate (ptrIdx.toList.map toString))
  let ptrsCmd ← if isStatic then `(command| private def $ptrsName : String := $ptrsLit)
    else `(command| @[expose] public def $ptrsName : String := $ptrsLit)
  let declsName := mkIdentFrom name (name.getId ++ `cPtrDecls)
  let declsLit := Syntax.mkStrLit (",".intercalate (declIdx.toList.map toString))
  let declsCmd ← if isStatic then `(command| private def $declsName : String := $declsLit)
    else `(command| @[expose] public def $declsName : String := $declsLit)
  let headersName := mkIdentFrom name (name.getId ++ `cHeaders)
  let headersLit := Syntax.mkStrLit (",".intercalate (use.headers.toList.map (·.name.toString)))
  let headersCmd ← if isStatic then `(command| private def $headersName : String := $headersLit)
    else `(command| @[expose] public def $headersName : String := $headersLit)
  return fixed ++ (if use.headers.isEmpty then #[] else #[headersCmd]) ++ (if refs.isEmpty then #[] else #[refsCmd]) ++
    (if declIdx.isEmpty then #[] else #[declsCmd]) ++
    (if ptrIdx.isEmpty then #[] else #[ptrsCmd]) ++ #[cmd, moves]

/-- A struct field: its type, name, array size and bit width. -/
structure Field where
  ref : Syntax
  type : TSyntax `ctype
  /-- `T *x`. -/
  pointer : Bool := false
  name : Option Ident
  /-- `[N]`, or `[]` (`some none`). -/
  size : Option (Option (TSyntax `cexpr))
  width : Option NumLit

/-- A member `type name : width;`, for declarations that make up their own members. -/
meta def mkField (ref : Syntax) (type : TSyntax `ctype) (name : Ident) (width : Option NumLit := none) :
    Field :=
  { ref, type, name := some name, size := none, width }

meta def parseField (f : Syntax) : Field :=
  { ref := f, type := ⟨f[0]⟩, pointer := (optional? f[1]).isSome, name := (optional? f[2]).map (⟨·⟩),
    size := (optional? f[3]).map fun _ => (optional? f[3][1]).map (⟨·⟩),
    width := (optional? f[4]).map fun _ => ⟨f[4][1]⟩ }

/-- `T.«*»`, the type of a pointer to the struct `T`: `NULL` or an object holding the struct's
members, one allocation as C's is (an `Option T` would be two, the option's and the struct's). -/
meta def ptrDecls (_name ptr : Ident) (members : Array (Ident × Term)) :
    MacroM (Array (TSyntax `command)) := do
  let binders ← members.mapM fun (x, ty) => `(Lean.Parser.Term.bracketedBinderF| ($x : $ty))
  let sub (s : Name) : Ident := mkIdentFrom ptr (ptr.getId ++ s)
  -- The constructors' names are the pointer type's own, not hygienic ones. The instance is named
  -- as `incompleteDecls`'s are: Lean's name for it would end in `«*»` and clash between modules.
  return #[
    ← `(command| public inductive $ptr where
          | $(mkIdent `null):ident
          | $(mkIdent `mk):ident $binders* deriving Repr, BEq),
    ← `(command| public instance $(sub `instInhabited):ident : Inhabited $ptr := ⟨$(sub `null)⟩)]

/-- The pointer operations of `T.«*»` (`CPtr`), once `T` is declared. -/
meta def ptrOps (name ptr : Ident) (members : Array (Ident × Term)) :
    MacroM (Array (TSyntax `command)) := do
  let xs : Array Ident := members.map (·.1)
  let sub (s : Name) : Ident := mkIdentFrom ptr (ptr.getId ++ s)
  let s : Ident := mkIdent `s
  let fieldsOf ← xs.mapM fun x => `($s |>.$x:ident)
  let (null, mk) := (sub `null, sub `mk)
  return #[
    ← `(command| @[expose, inline, simp] public def $(sub `isSome) (p : $ptr) : Bool :=
          match p with | $null:ident => false | $mk:ident .. => true),
    ← `(command| @[expose, inline, simp] public def $(sub `get) (p : $ptr) : $name :=
          match p with | $null:ident => default | $mk:ident $xs* => ⟨$xs,*⟩),
    ← `(command| @[expose, inline] public def $(sub `modify) (p : $ptr) (g : $name → $name) : $ptr :=
          match p with
          | $null:ident => $null
          | $mk:ident $xs* => let $s:ident := g ⟨$xs,*⟩; $mk $fieldsOf*),
    ← `(command| @[expose, inline] public def $(sub `new) ($s : $name) : $ptr := $mk $fieldsOf*),
    ← `(command| public instance $(sub `instCPtr):ident : CPtr $ptr $name :=
          ⟨$null, $(sub `isSome), $(sub `get), $(sub `modify), $(sub `new)⟩)]

/-- Whether a struct or union declaration is packed, from its `__attribute__((...))` lists:
`honored` at the positions where GCC and Clang apply `packed` to the type, after `struct` and after
the closing brace, and `ignored` at those where they ignore it with a warning, before `struct` and
after a typedef's name. Packing silently, or ignoring silently, would differ from one of them or
from what was meant, so an attribute in an ignored position is an error, as is any attribute other
than `packed`. -/
meta def packedAttr (honored ignored : Array Syntax) : MacroM Bool := do
  let specs (lists : Array Syntax) := lists.flatMap fun l => l.getArgs.flatMap (·[3].getSepArgs)
  for s in specs honored ++ specs ignored do
    let n := s[0].getId.eraseMacroScopes
    unless n == `packed || n == `__packed__ do
      Macro.throwErrorAt s s!"`__attribute__(({n}))` is not supported: the only attribute is `packed`"
    if s[1].getNumArgs != 0 then Macro.throwErrorAt s[1] "`packed` takes no arguments"
  if let some s := (specs ignored)[0]? then
    Macro.throwErrorAt s "GCC and Clang ignore `packed` here; write it after `struct` or `union`, or \
      after the closing brace"
  return !(specs honored).isEmpty

/-- Whether a struct with these members owns heap memory: a pointer, or a heap array `T xs[]`. -/
meta def ownsHeap (fields : Array Field) : Bool :=
  fields.any fun f => f.pointer || f.size.any (·.isNone)

/-- A `lean struct` is a Lean `structure` rather than C memory: members may be growable arrays
(`T xs[]`) or other `lean struct`s, reading a member shares it instead of copying it, and an
assignment updates a member in place when nothing else refers to the struct. Members are zero
(`default`) unless set; `modify_<member>` functions let assignments update them. -/
meta def transStruct (name : Ident) (fields : Array Field) (selfNames : List Name := [])
    (unboxed := false) : MacroM (Array (TSyntax `command)) := do
  let mut binders := #[]
  let mut modifies := #[]
  let mut members : Array (Ident × Term) := #[]
  let mut anyFloat := false
  let ptr := mkIdentFrom name (name.getId ++ `«*»)
  for f in fields do
    let some x := f.name | Macro.throwErrorAt f.ref "a member needs a name"
    if let some w := f.width then
      Macro.throwErrorAt w "bit fields need C's layout: declare the struct without `lean`"
    -- Lean derives no `DecidableEq` for a structure with floats or pointers; `BEq` it does.
    anyFloat := anyFloat || isFloatType f.type || f.pointer
    -- A pointer to the struct itself names its pointer type, declared first.
    let ref := f.type.raw[if f.type.raw.isOfKind ``tyName then 0 else 1]
    let isSelf := f.pointer && ref.isIdent && (name.getId :: selfNames).contains ref.getId
    let ty ← if isSelf then pure (ptr : Term)
      else if f.pointer then ptrType f.type else transType f.type
    let (ty, dflt) ← match f.size with
      | some (some n) =>
        let n : Term := ⟨placeCalls "length" (← transExpr n)⟩
        pure (← `(Array $ty), ← `(Array.replicate (CIndex.toNat $n) default))
      | some none => pure (← `(c_heaparr% ($ty)), ← `(CHeapArray.zeros 0))
      | none => pure (ty, ← `(default))
    members := members.push (x, ty)
    binders := binders.push (← `(Lean.Parser.Command.structSimpleBinder| $x:ident : $ty := $dflt))
    let modify := mkIdentFrom x (name.getId ++ (modifyName x).getId)
    modifies := modifies.push (← `(command|
      @[expose, inline] public def $modify (s : $name) (f : $ty → $ty) : $name := { s with $x:ident := f s.$x }))
  let decl ← if anyFloat then
      `(command| public structure $name where $[$binders]* deriving Inhabited, Repr, BEq)
    else
      `(command| public structure $name where $[$binders]* deriving Inhabited, Repr, DecidableEq)
  -- A C struct holding pointers is a value with C's layout where the compiler keeps structs so.
  let decl ← if unboxed then `(command| cstyle_unboxed% $decl) else pure decl
  return (← ptrDecls name ptr members) ++ #[decl] ++ modifies ++ (← ptrOps name ptr members)

/-- `lean union T { A { ... }; B; };`: an inductive type with one constructor per variant,
`T.ofA`, whose members are the `lean struct` `T.A.Payload`. `s.A` is the payload when `s` is an
`A` and zero otherwise, `s.modify_A f` is an `A` with payload `f s.A` (so writing `s.A.x` makes
`s` an `A`, as writing a C union's member makes it the active one), and `s.tag` is the variant's
index. -/
meta def transTagged (name : Ident) (variants : Array Syntax) : MacroM (Array (TSyntax `command)) := do
  if variants.isEmpty then Macro.throwErrorAt name "a `lean union` needs a variant"
  let sub (s : String) : Ident := mkIdentFrom name (name.getId ++ s.toName)
  let qual (c : Ident) : Ident := mkIdentFrom c (name.getId ++ c.getId)
  let mut cmds := #[]
  let mut ctors := #[]
  let mut anyFloat := false
  -- Each variant: its name, constructor, and payload type if it has members.
  let mut vs : Array (Ident × Ident × Option Ident) := #[]
  for v in variants do
    let x : Ident := ⟨v[0]⟩
    let ctor := mkIdentFrom x (.mkSimple s!"of{x.getId}")
    match optional? v[1] with
    | some _ =>
      let fields := v[1][1].getArgs.map parseField
      anyFloat := anyFloat || fields.any (isFloatType ·.type)
      let payload := sub s!"{x.getId}.Payload"
      cmds := cmds ++ (← transStruct payload fields)
      ctors := ctors.push (← `(Lean.Parser.Command.ctor| | $ctor:ident (payload : $payload)))
      vs := vs.push (x, ctor, some payload)
    | none =>
      ctors := ctors.push (← `(Lean.Parser.Command.ctor| | $ctor:ident))
      vs := vs.push (x, ctor, none)
  cmds := cmds.push <| ← if anyFloat then
      `(command| public inductive $name where $ctors:ctor* deriving Repr, BEq)
    else `(command| public inductive $name where $ctors:ctor* deriving Repr, DecidableEq)
  let (_, c0, p0) := vs[0]!
  let first ← match p0 with
    | some _ => `($(qual c0):ident default)
    | none => `($(qual c0):ident)
  cmds := cmds.push (← `(command| public instance : Inhabited $name := ⟨$first⟩))
  let pat (ctor : Ident) (p : Option Ident) : MacroM Term := match p with
    | some _ => `(.$ctor:ident _)
    | none => `(.$ctor:ident)
  -- The tag, and the variants' names for `switch`.
  let tagAlts ← vs.mapIdxM fun k (_, c, p) => do
    `(Lean.Parser.Term.matchAltExpr| | $(← pat c p) => $(Syntax.mkNumLit (toString k)))
  cmds := cmds ++ #[
    ← `(command| @[expose] public def $(sub "tag") (s : $name) : uint8_t := match s with $tagAlts:matchAlt*),
    ← `(command| @[expose] public def $(sub "cVariants") : String :=
        $(Syntax.mkStrLit (",".intercalate (vs.map (·.1.getId.toString)).toList)))]
  -- `∀ payload, P payload` for a variant with members, `P` alone for one without.
  let forVariant (c : Ident) (p : Option Ident) (prop : Term → MacroM Term) : MacroM (Term × Term) := do
    match p with
    | some pt => return (← `(∀ payload : $pt, $(← prop (← `($(qual c):ident payload)))), ← `(fun _ => rfl))
    | none => return (← prop (← `($(qual c):ident)), ← `(rfl))
  for ((_, c, p), k) in vs.zipIdx do
    let (ty, pf) ← forVariant c p fun v => `(($v).tag = $(Syntax.mkNumLit (toString k)))
    cmds := cmds.push (← `(command| @[simp] public theorem $(sub s!"tag_{c.getId}") : $ty := $pf))
  -- Each payload: reading, writing, and what reading gives for each variant. The lemmas mention
  -- every getter, so they follow all of them.
  let mut lemmas := #[]
  for (x, c, p) in vs do
    let some pt := p | continue
    let get := sub x.getId.toString
    let alts ← if vs.size == 1 then
        pure #[← `(Lean.Parser.Term.matchAltExpr| | .$c:ident payload => payload)]
      else pure #[← `(Lean.Parser.Term.matchAltExpr| | .$c:ident payload => payload),
        ← `(Lean.Parser.Term.matchAltExpr| | _ => default)]
    cmds := cmds ++ #[
      ← `(command| @[expose] public def $get (s : $name) : $pt := match s with $alts:matchAlt*),
      ← `(command| @[expose, inline] public def $(sub s!"modify_{x.getId}") (s : $name) (f : $pt → $pt) :
          $name := .$c:ident (f ($get s)))]
    for (_, c', p') in vs do
      let rhs ← if c'.getId == c.getId then `(payload) else `((default : $pt))
      let (ty, pf) ← forVariant c' p' fun v => `($get $v = $rhs)
      lemmas := lemmas.push (← `(command| @[simp] public theorem $(sub s!"{x.getId}_{c'.getId}") : $ty := $pf))
    -- Writing a payload: the variant it makes `s`, and what each payload then reads.
    let modify := sub s!"modify_{x.getId}"
    let k := Syntax.mkNumLit (toString ((vs.findIdx? (·.2.1.getId == c.getId)).getD 0))
    lemmas := lemmas.push (← `(command| @[simp] public theorem $(sub s!"tag_modify_{x.getId}") (s : $name)
        (f : $pt → $pt) : ($modify s f).tag = $k := rfl))
    for (y, c', p') in vs do
      let some pt' := p' | continue
      let rhs ← if c'.getId == c.getId then `(f ($get s)) else `((default : $pt'))
      lemmas := lemmas.push (← `(command| @[simp] public theorem $(sub s!"{y.getId}_modify_{x.getId}") (s : $name)
          (f : $pt → $pt) : $(sub y.getId.toString) ($modify s f) = $rhs := rfl))
  cmds := cmds ++ lemmas
  return cmds

/-- `{ .a = 1, .b = 2 }`, listing a struct's named members. -/
meta def structRepr (name : Ident) (fields : Array Ident) : MacroM (TSyntax `command) := do
  let parts ← fields.mapM fun x =>
    `(Std.Format.text $(Syntax.mkStrLit s!".{x.getId} = ") ++ repr (s |>.$x:ident))
  let body ← parts[1:].foldlM (fun acc p => `($acc ++ Std.Format.text ", " ++ $p))
    (parts[0]?.getD (← `(Std.Format.nil)))
  `(command| public instance : Repr $name := ⟨fun s _ => Std.Format.text "{ " ++ $body ++ Std.Format.text " }"⟩)

declare_syntax_cat cstyleEnumItem
syntax ident " := " term : cstyleEnumItem

/-- `cstyle_enum% E [A := a, B := b]`: the enum `E` with the enumerators `A` and `B`, whose
values are the `int` constants `a` and `b`. As in GCC and Clang, `E` is an `unsigned int`
(`uint32_t`) when no enumerator is negative, and an `int32_t` otherwise. Each enumerator is a
constant of type `E`, so an enum and its own enumerators need no casts; in arithmetic it is an
`int`, as in C, and stored alone to another type, `int32_t n = A;`, it converts as a literal does
(`c_store%`). `A.cEnumerator` records its value, and `E.cEnum` marks `E` an enum. -/
syntax (name := cEnumCmd) "cstyle_enum%" ident "[" cstyleEnumItem,* "]" : command

/-- An `enum`, with each enumerator a constant (see `cstyle_enum%`). -/
meta def transEnum (name : Ident) (items : Array Syntax) :
    MacroM (Array (TSyntax `command)) := do
  let mut values : Array (TSyntax `cstyleEnumItem) := #[]
  let mut next ← `(0)
  for item in items do
    let x : Ident := ⟨item[0]⟩
    let value ← match optional? item[1] with
      | some _ => do pure ⟨placeCalls "const" (← transExpr ⟨item[1][1]⟩)⟩
      | none => pure next
    values := values.push (← `(cstyleEnumItem| $x:ident := $value))
    next ← `($x + 1)
  return #[← `(command| cstyle_enum% $name [$values,*])]

/-- `typedef struct Tag {...} Name;`: `struct Tag` names the same type as `Name`. -/
meta def tagAlias (tag : Syntax) (name : Ident) (kw : String) :
    MacroM (Array (TSyntax `command)) := do
  match optional? tag with
  | some t =>
    if t.getId == name.getId then return #[← spellingCmd name [kw, "typedef"]]
    return #[← `(command| public abbrev $(⟨t⟩):ident := $name),
      ← spellingCmd ⟨t⟩ [kw], ← spellingCmd name ["typedef"]]
  | none => return #[← spellingCmd name ["typedef"]]

/-- `struct T;`: the incomplete struct `T`, which has no values, and `T.«*»`, a pointer to it: an
opaque handle, an identity with `NULL` as 0 (`CHandle`). -/
meta def incompleteDecls (name : Ident) : MacroM (Array (TSyntax `command)) := do
  let ptr := mkIdentFrom name (name.getId ++ `«*»)
  -- The member's and constructor's names are the handle type's own, not hygienic ones.
  let (id, mk) := (mkIdent `id, mkIdent `mk)
  let sub (s : Name) : Ident := mkIdentFrom ptr (ptr.getId ++ s)
  -- The instances are named: Lean's names for them end in the type's last component, `«*»`,
  -- which every handle type shares, and would clash between modules.
  return #[
    ← `(command| public inductive $name:ident : Type),
    ← `(command| public structure $ptr where $mk:ident :: $id:ident : uintptr_t),
    ← `(command| public instance $(sub `instInhabited):ident : Inhabited $ptr := ⟨⟨0⟩⟩),
    ← `(command| public instance $(sub `instDecidableEq):ident : DecidableEq $ptr := fun a b =>
          if h : a.$id:ident = b.$id:ident then isTrue (by cases a; cases b; cases h; rfl)
          else isFalse (fun e => h (e ▸ rfl))),
    ← `(command| public instance $(sub `instHashable):ident : Hashable $ptr := ⟨fun h => hash h.$id:ident⟩),
    ← `(command| public instance $(sub `instRepr):ident : Repr $ptr :=
          ⟨fun h _ => Std.Format.text "⟨" ++ repr h.$id:ident ++ Std.Format.text "⟩"⟩),
    ← `(command| public instance $(sub `instCHandle):ident : CHandle $ptr := ⟨$(sub `id), $(sub `mk)⟩)]

/-- `cstyle_typedef_tag% kw Tag Name`: `typedef struct Tag Name;`. `Name` is another name for
`struct Tag` if it is declared, and otherwise names the incomplete struct `Tag` (`incompleteDecls`). -/
syntax (name := cTypedefTag) "cstyle_typedef_tag%" str ident ident : command

/-- Rejects `T **` where it has no meaning: a pointer to a pointer is a parameter, a reference to
the caller's pointer (`outParamBody`), and nothing else. -/
meta partial def checkPointerDepth (s : Syntax) : MacroM Unit := do
  let deep :=
    (s.isOfKind ``cdeclarator && s[0].getNumArgs > 1) || (s.isOfKind ``cfield && s[1].getNumArgs > 1) ||
    ((s.isOfKind ``dFun || s.isOfKind ``dProto) && s[3].getNumArgs > 1)
  if deep then
    Macro.throwErrorAt (if s.isOfKind ``cfield || s.isOfKind ``cdeclarator then s else s[4])
      "a pointer to a pointer is supported only as a parameter"
  if s.isOfKind ``cparam && s[2].getNumArgs > 2 then
    Macro.throwErrorAt s "a parameter points to at most a pointer: `T **p`"
  s.getArgs.forM checkPointerDepth

/-! ### Model parameters

`nh_status claim<nh_host *host>(nh_device *dev)` declares a function whose spec runs over `host`, a
model of the state its C API keeps out of view. The model parameters exist in specs and proofs
only: the function is a Lean function taking them first, `claim host dev`, and its C prototype,
`nh_status claim(nh_device *dev);`, leaves them out. A call passes them the same way,
`claim<host>(dev)`. -/

/-- The C text of `s`, its tokens separated by spaces. -/
meta partial def cTokens (s : Syntax) : List String :=
  if s.isAtom then (if s.getAtomVal.isEmpty then [] else [s.getAtomVal])
  else if s.isIdent then [s.getId.eraseMacroScopes.toString (escape := false)]
  else s.getArgs.toList.flatMap cTokens

/-- A variable as `pointerUseError?` knows it: the number of `*`s in its type, and whether it is an
array. -/
abbrev PtrDecl := Nat × Bool

/-- The number of `*`s in the type of `e`, if `e` is a variable or reached from one through `*`
and subscripts. An array counts as one more. -/
meta partial def ptrDepth? (vars : Std.HashMap Name PtrDecl) (e : Syntax) : Option Nat :=
  let e := unparen e
  match e.getKind with
  | ``eVar => (vars.get? e[0].getId).map fun (n, isArray) => if isArray then n + 1 else n
  | ``eDeref => (ptrDepth? vars e[1]).map (· - 1)
  | ``eIndex => (ptrDepth? vars e[0]).map (· - 1)
  | _ => none

/-- The first use in the function `d` of `*`, `->` or `.` that C rejects for the type of what it
is used on: `*x` or `x->m` where `x` is not a pointer, `x.m` where it is one. The core would read
`*x` as `x` and `x.m` as `x->m`: a pointer parameter used only through it takes the value (see
`transFun`), and a static variable is taken through a pointer (see `withStatics`), so the types
there cannot tell. `statics` are the module's static variables. -/
meta partial def pointerUseError? (d : Syntax) (statics : Array (Name × PtrDecl)) :
    Option (Syntax × String) :=
  let params := d[6].getSepArgs.filterMap fun p =>
    (optional? p[3]).map fun x => (x.getId, (p[2].getNumArgs, p[3][1].getNumArgs != 0))
  let vars := (statics ++ params).foldl (fun m (x, v) => m.insert x v) {}
  match (go d[8]).run' vars with
  | .error e => some e
  | .ok () => none
where
  text (s : Syntax) : String := String.join (cTokens s)
  /-- `s` as the operand of `.` or `->`. -/
  operand (s : Syntax) : String := if s.isOfKind ``eVar then text s else s!"({text s})"
  check (vars : Std.HashMap Name PtrDecl) (s : Syntax) : Option String :=
    let isArray (b : Syntax) := b.isOfKind ``eVar && (vars.get? b[0].getId).any (·.2)
    match s.getKind with
    | ``eDeref =>
      let b := unparen s[1]
      if isArray b then some s!"`{text b}` is an array: its first element is `{text b}[0]`"
      else if ptrDepth? vars b == some 0 then
        some s!"`{text b}` is not a pointer: it cannot be dereferenced"
      else none
    | ``eArrow =>
      let (b, m) := (unparen s[0], text s[2])
      if isArray b then
        some s!"`{text b}` is an array: the member of its first element is `{text b}[0].{m}`"
      else match ptrDepth? vars b with
        | some 0 => some s!"`{text b}` is not a pointer: its member is `{operand b}.{m}`"
        | some (_ + 2) =>
          some s!"`{text b}` points to a pointer: the member is `(*{operand b})->{m}`"
        | _ => none
    | ``eMember =>
      let b := unparen s[0]
      if !isArray b && (ptrDepth? vars b).any (· > 0) then
        some s!"`{text b}` is a pointer: the member it points to is `{operand b}->{text s[2]}`"
      else none
    -- `p.x.y` is one identifier.
    | ``eVar =>
      match s[0].getId.components with
      | root :: fields@(_ :: _) =>
        if (vars.get? root).any fun (n, isArray) => n > 0 && !isArray then
          let rest := ".".intercalate (fields.map (·.toString (escape := false)))
          some s!"`{root}` is a pointer: the member it points to is `{root}->{rest}`"
        else none
      | _ => none
    | _ => none
  go (s : Syntax) : StateT (Std.HashMap Name PtrDecl) (Except (Syntax × String)) Unit := do
    match s.getKind with
    | ``sBlock | ``sFor | ``sSwitch =>
      -- A block's declarations, a `for`'s variable and a `switch`'s, which is one block, are
      -- their own.
      let saved ← get
      s.getArgs.forM go
      set saved
    | ``cdeclarator =>
      go s[2]
      go s[3]
      modify (·.insert s[1].getId (s[0].getNumArgs, s[2].getNumArgs != 0))
    | _ =>
      -- The operands first, so that the innermost mistake is the one reported.
      s.getArgs.forM go
      if let some msg := check (← get) s then throw (s, msg)

/-- The type `t` as C writes it in a declaration C code reads, a typedef's or a prototype's: `char`
as `int8_t`, which is unsigned in the kernel and on ARM64 Linux, and signed in the core. -/
meta def cTypeText (t : Syntax) : String :=
  if scalarName? ⟨t⟩ == some "char" then "int8_t" else " ".intercalate (cTokens t)

/-- A parameter as C writes it, `const nh_core **out`. -/
meta def cParamText (p : Syntax) : String :=
  let quals := if (optional? p[0]).isSome then "const " else ""
  let stars := String.join (p[2].getArgs.toList.map fun st =>
    if (optional? st[1]).isSome then "*const " else "*")
  let name := if p[3].getNumArgs == 0 then ""
    else " ".intercalate (cTokens p[3]) |>.replace " [ ]" "[]"
  let decl := stars ++ name
  s!"{quals}{cTypeText p[1]}{if decl.isEmpty then "" else " " ++ decl}"

/-- The C prototype of a function, without its model parameters: what C code calls. -/
meta def abiSignature (ret : Syntax) (stars : Nat) (name : Syntax) (params : Array Syntax) : String :=
  let ps := if params.isEmpty then "void" else ", ".intercalate (params.toList.map cParamText)
  s!"{cTypeText ret} {"".pushn '*' stars}{name.getId.eraseMacroScopes.toString (escape := false)}({ps});"

/-! ### Header declarations

The header generated for a module's exports (`c_header%`, in CStyle.Header) declares the types
they use. Each type C can declare records its C declaration in `T.cTypeDecl`, and the types that
declaration needs declared first in `T.cTypeUses`, their full names separated by commas. -/

/-- The type `t` names, for a header to declare first: none for a scalar but `ssize_t`, which a
header includes `<sys/types.h>` for. -/
meta def typeRefs (t : Syntax) : Array Syntax :=
  match scalarName? ⟨t⟩ with
  | some "ssize_t" => #[mkIdentFrom t ``ssize_t]
  | some _ => #[]
  | none => #[t[if t.isOfKind ``tyName then 0 else 1]]

/-- An enum's enumerators as C writes them, `{ A, B = 1 << 2 }`. -/
meta def cEnumBody (items : Array Syntax) : String :=
  "{ " ++ ", ".intercalate (items.toList.map fun i => " ".intercalate (cTokens i)) ++ " }"

/-- `cstyle_ctype% T "decl" [U, V]`: `decl` is the C declaration of the type `T`, which needs `U`
and `V` declared first (`T.cTypeDecl`, `T.cTypeUses`). -/
syntax (name := cTypeDeclCmd) "cstyle_ctype%" ident str "[" ident,* "]" : command

meta def cTypeDeclOf (name : Ident) (decl : String) (uses : Array Syntax := #[]) :
    MacroM (TSyntax `command) :=
  `(command| cstyle_ctype% $name $(Syntax.mkStrLit decl) [$((uses.map (⟨·⟩) : Array Ident)),*])

/-- `cstyle_model% f n kind sig [T, U]`: records that the function `f` has `n` model parameters
(`f.cModelParams`), and for `kind` `export` or `extern` its C prototype `sig` (`f.cExport`,
`f.cExtern`). An export also records the types its prototype names, `T` and `U`
(`f.cExportUses`), and how many exports the module declares before it (`f.cExportOrder`). A
function's definition and its prototype both record them; the second checks that they agree. -/
syntax (name := cModelDecl) "cstyle_model%" ident num str str "[" ident,* "]" : command
/-- `cstyle_model_check% f n`: a call of `f` passes `n` model arguments, as many as it has model
parameters. -/
syntax (name := cModelCheck) "cstyle_model_check%" ident num : command

/-- `s` with each call passing model arguments, `f<a>(x)`, the call `f(a, x)`, and the calls in it,
each with the number of model arguments it passes, to be checked against the callee once it is
declared. Calls of `self`, which has `selfModel` model parameters, are checked here. -/
meta partial def modelCalls (self : Name) (selfModel : Nat) (s : Syntax) :
    StateT (Array (Syntax × Nat)) MacroM Syntax := do
  if s.isOfKind ``eCall || s.isOfKind ``ApiRule.eModelCall then
    let (n, call) := if s.isOfKind ``ApiRule.eModelCall then (s[2].getSepArgs.size, modelCallAsCall s) else (0, s)
    if s[0].getId == self then
      if let some msg := modelArgsError? self selfModel n then Macro.throwErrorAt s[0] msg
    else modify (·.push (s[0], n))
    return call.setArg 2 (← modelCalls self selfModel call[2])
  match s with
  | .node info k args => return .node info k (← args.mapM (modelCalls self selfModel))
  | _ => return s

/-- The types a C prototype names: its result's and its parameters'. -/
meta def signatureRefs (ret : Syntax) (params : Array Syntax) : Array Syntax :=
  typeRefs ret ++ params.flatMap (typeRefs ·[1])

/-- `void`, the parameter list of a function without parameters. -/
meta def isVoidParam (p : Syntax) : Bool :=
  (optional? p[3]).isNone && p[2].getNumArgs == 0 && scalarName? ⟨p[1]⟩ == some "void"

/-- A function declaration as the `dFun` or `dProto` it amounts to, its model parameters first;
how many model parameters it has; `export`, `extern`, `static` or `""`; its C prototype; and the
types the prototype names. -/
meta def asFunction? (raw : Syntax) :
    MacroM (Option (Syntax × Nat × String × String × Array Syntax)) := do
  let kw (s : Syntax) := if (optional? s).isSome then "static" else ""
  match raw.getKind with
  | ``dFun | ``dProto =>
    return some (raw, 0, kw raw[0], abiSignature raw[2] raw[3].getNumArgs raw[4] raw[6].getSepArgs,
      signatureRefs raw[2] raw[6].getSepArgs)
  | ``dExtern =>
    -- C's `extern` on a function changes nothing: it is the function without it.
    let fn := Syntax.node .none (if raw[7].isOfKind ``cblock then ``dFun else ``dProto)
      (#[mkNullNode, mkNullNode] ++ raw.getArgs.extract 1 8)
    return some (fn, 0, "", abiSignature raw[1] raw[2].getNumArgs raw[3] raw[5].getSepArgs,
      signatureRefs raw[1] raw[5].getSepArgs)
  | ``ApiRule.dModel | ``ApiRule.dLinked =>
    -- `dLinked` starts with one keyword, where `dModel` has two optional ones.
    let linked := raw.isOfKind ``ApiRule.dLinked
    let (mods, kind) := if linked then
        (#[mkNullNode, mkNullNode], (firstAtom? raw[0]).getD "")
      else (#[raw[0], raw[1]], kw raw[0])
    let model := if linked then (optional? raw[4]).map (·[1].getSepArgs) |>.getD #[]
      else raw[5][1].getSepArgs
    let ps := raw[if linked then 6 else 7]
    let body := raw[if linked then 8 else 9]
    let (ret, stars, name) := if linked then (raw[1], raw[2], raw[3]) else (raw[2], raw[3], raw[4])
    let sig := abiSignature ret stars.getNumArgs name ps.getSepArgs
    -- `f<M *m>(void)` takes the model alone.
    let cps := if model.isEmpty then ps.getSepArgs else ps.getSepArgs.filter (!isVoidParam ·)
    let all := mkNullNode (mkSepArray (model ++ cps) (mkAtom ","))
    let k := if body.isOfKind ``cblock then ``dFun else ``dProto
    let fn := Syntax.node .none k (mods ++ #[ret, stars, name, mkAtom "(", all, mkAtom ")", body])
    return some (fn, model.size, kind, sig, signatureRefs ret ps.getSepArgs)
  | _ => return none

/-! ### Static variables

`static uint32_t next_id = 1;` is a variable of the module, which its functions read and write
between calls. Lean has no global mutable state, so a function using one takes it as a parameter
after its model parameters, hidden from C, and hands its new value back with the result, as it
does a pointer parameter it writes through. Its calls of functions that use static variables pass
them on, so only the module's own functions can call those: C code reaches the variables through
the module's exports. The variable's initial value is the Lean definition of its name, `private`
as the variable is. -/

/-- A static variable, as the functions using it take it. -/
structure StaticVar where
  name : Name
  /-- `T x[N]`, taken as `T x[]`. -/
  isArray : Bool
  /-- `T *x`, taken as the out-parameter `T **x`. Anything else, `T x`, is taken as `T *x`. -/
  isPointer : Bool
  /-- `const T *x`: what it points to is `const`. -/
  isConst : Bool
  type : Syntax

/-- The static variables a function uses, as `staticsOf` finds them. -/
structure Hidden where
  /-- Their parameters, which come after the model parameters. -/
  params : Array Syntax := #[]
  /-- Those used through their parameter, `*x`: all but arrays. -/
  derefs : Array Name := #[]
  /-- Each function it calls that uses static variables: its number of model parameters, and the
  static variables, which the call passes after the model arguments. -/
  calls : Array (Name × Nat × Array Name) := #[]
  /-- `f.cStatics`: each static variable it uses, `x:w` if it may write it, `x:r` if not. -/
  record : String := ""

/-- The parameter taking the static variable `v`, `const` if the function only reads it. -/
meta def staticParam (ref : Syntax) (v : StaticVar) (readOnly : Bool) : Syntax :=
  let star := Syntax.node .none ``cstar #[mkAtom "*", mkNullNode]
  let stars := if v.isArray then #[] else if v.isPointer then #[star, star] else #[star]
  let isConst := v.isConst || (readOnly && !v.isPointer)
  let brackets := if v.isArray then #[mkAtom "[", mkAtom "]"] else #[]
  Syntax.node .none ``cparam #[mkNullNode (if isConst then #[mkAtom "const"] else #[]), v.type,
    mkNullNode stars, mkNullNode #[mkIdentFrom ref v.name, mkNullNode brackets]]

/-- `s` with each use of a static variable among `derefs` made through its parameter: `x` is
`*x`, `x.m` is `(*x).m`, and `&x` is the parameter itself. -/
meta partial def staticUses (derefs : Array Name) (s : Syntax) : Syntax :=
  let isStatic (e : Syntax) := e.isOfKind ``eVar && e[0].getId.isAtomic && derefs.contains e[0].getId
  match s.getKind with
  -- `&x` keeps its position, for errors about the argument.
  | ``eAddr => if isStatic (unparen s[1]) then
      Syntax.node .none ``eVar #[mkIdentFrom s (unparen s[1])[0].getId]
    else s.setArg 1 (staticUses derefs s[1])
  | ``eVar =>
    match s[0].identComponents with
    | root :: fields =>
      if !derefs.contains root.getId then s else
      let deref := Syntax.node .none ``eDeref #[mkAtomFrom root "*", Syntax.node .none ``eVar #[root]]
      if fields.isEmpty then deref else
      fields.foldl (fun e f => Syntax.node .none ``eMember #[e, mkAtomFrom f ".", f])
        (Syntax.node .none ``eParen #[mkAtomFrom root "(", deref, mkAtomFrom root ")"])
    | [] => s
  | _ => s.setArgs (s.getArgs.map (staticUses derefs))

/-- `s` with each call of a function in `calls` passing it the static variables it uses, after
its model arguments. -/
meta partial def staticArgs (calls : Array (Name × Nat × Array Name)) (s : Syntax) : Syntax :=
  let s := s.setArgs (s.getArgs.map (staticArgs calls))
  if !s.isOfKind ``eCall then s else
  match calls.find? (·.1 == s[0].getId) with
  | some (_, m, xs) =>
    let args := s[2].getSepArgs
    let vars := xs.map fun x => Syntax.node .none ``eVar #[mkIdentFrom s[0] x]
    s.setArg 2 (mkNullNode (mkSepArray (args.extract 0 m ++ vars ++ args.extract m) (mkAtom ",")))
  | none => s

/-- The function `d` with the parameters of the static variables it uses after its `n` model
parameters, and its body using them (see `staticUses`, `staticArgs`). Its model calls must already
be calls. -/
meta def withStatics (d : Syntax) (n : Nat) (hidden : Hidden) : Syntax :=
  let ps := d[6].getSepArgs
  -- `f(void)` has no parameters.
  let isVoid (p : Syntax) := (optional? p[3]).isNone && p[2].getNumArgs == 0 &&
    scalarName? ⟨p[1]⟩ == some "void"
  let ps := if ps.size == n + 1 && isVoid ps[n]! then ps.pop else ps
  let ps := ps.extract 0 n ++ hidden.params ++ ps.extract n
  (d.setArg 6 (mkNullNode (mkSepArray ps (mkAtom ","))))
    |>.setArg 8 (staticArgs hidden.calls (staticUses hidden.derefs d[8]))

/-- `cstyle_defn% f`: the declarations of the function `f` (`transFun`), within `cstyle_fun%`. -/
syntax (name := cDefn) "cstyle_defn%" cdecl : command

/-- The parameters `T *p` of the function `d` that are handles (`CHandle`). -/
meta def handleParams (d : Syntax) : Lean.Elab.Command.CommandElabM (Array Name) :=
  Lean.Elab.Command.liftTermElabM do
    let mut out := #[]
    for p in d[6].getSepArgs do
      unless (optional? p[3]).isSome && p[2].getNumArgs == 1 && p[3][1].getNumArgs == 0 do continue
      -- A type that does not elaborate is not a handle: the function's own elaboration reports it.
      let saved ← saveState
      let handle ← try
          Lean.Elab.Term.withoutErrToSorry do
            let ty ← Lean.Elab.Term.elabType (← Lean.Elab.liftMacroM (ptrType ⟨p[1]⟩))
            Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
            isHandle ty
        catch _ => saved.restore; pure false
      if handle then out := out.push p[3][0].getId
    return out

/-- A function, or its prototype, with `n` model parameters, first among its parameters (see
`asFunction?`). -/
meta def transFunction (d : Syntax) (n : Nat) (kind sig : String) (uses : Array Syntax) :
    MacroM (Array (TSyntax `command)) := do
  let name : Ident := ⟨d[4]⟩
  let uses : Array Ident := if kind == "export" then uses.map (⟨·⟩) else #[]
  let model ← `(command| cstyle_model% $name $(Syntax.mkNumLit (toString n))
    $(Syntax.mkStrLit kind) $(Syntax.mkStrLit sig) [$uses,*])
  let model := if n > 0 || kind == "export" || kind == "extern" then #[model] else #[]
  -- An `extern`'s model parameters, or the hidden ones of an implementation calling one, as C
  -- text, for the implementations calling it, which take them too (`CStyle.Implements`).
  let modelName := mkIdentFrom name (name.getId ++ `cModel)
  let modelText := ", ".intercalate ((d[6].getSepArgs.extract 0 n).toList.map cParamText)
  let modelCmd ← `(command| @[expose] public def $modelName : String := $(Syntax.mkStrLit modelText))
  let model := if (kind == "extern" || kind == "implements") && n > 0 && d.isOfKind ``dFun then
      model.push modelCmd
    else model
  if d.isOfKind ``dProto then
    if kind == "extern" then
      Macro.throwErrorAt d[4] "an `extern` function's body is its model: it needs one"
    return #[⟨Syntax.node .none `CStyle.cProto #[Syntax.atom .none "cstyle_proto%", d[4]]⟩] ++ model
  checkNoIncDec d[8]
  let (body, calls) ← (modelCalls name.getId n d[8]).run #[]
  -- Which parameters are handles only the environment knows: `cstyle_fun%` declares it.
  let cmds : Array (TSyntax `command) :=
    #[⟨Syntax.node .none `CStyle.cDefn #[Syntax.atom .none "cstyle_defn%", d.setArg 8 body]⟩]
  -- Each callee once, by its name and the number of model arguments passed.
  let mut checks : Array (TSyntax `command) := #[]
  let mut seen : Array (Name × Nat) := #[]
  for (f, k) in calls do
    if seen.contains (f.getId, k) then continue
    seen := seen.push (f.getId, k)
    checks := checks.push (← `(command| cstyle_model_check% $(⟨f⟩) $(Syntax.mkNumLit (toString k))))
  -- A function without model parameters calling the platform is an implementation's helper,
  -- which only the environment tells: `cstyle_fun%` hands it on as it was.
  let helper := if n == 0 && (kind == "" || kind == "static") then
      #[Syntax.node .none `CStyle.cHelper #[Syntax.atom .none "cstyle_helper%", d, Syntax.mkStrLit sig]]
    else #[]
  -- Through `cstyle_fun%`, which holds a function back while the functions it may call
  -- recursively are not all defined.
  return #[⟨Syntax.node .none `CStyle.cFun #[Syntax.atom .none "cstyle_fun%", d[4],
    Syntax.node .none nullKind (helper ++ (checks ++ model ++ cmds).map (·.raw))]⟩]

meta def transDecl (d : TSyntax `cdecl) : MacroM (Array (TSyntax `command)) := do
  let raw := normalizeNames d.raw
  if let some (fn, n, kind, sig, uses) ← asFunction? raw then
    checkPointerDepth fn
    if kind == "implements" then
      if let some m := optional? raw[4] then
        Macro.throwErrorAt m "an implementation has no model parameters: it runs on the real \
          platform, keeping its own state in static variables"
      unless fn.isOfKind ``dFun do
        Macro.throwErrorAt raw[3] "an implementation needs a body"
      -- Through `cstyle_implements%` (`CStyle.Implements`), which checks it against its export.
      return #[⟨Syntax.node .none `CStyle.cImplements #[Syntax.atom .none "cstyle_implements%", fn,
        Syntax.mkStrLit sig]⟩]
    return ← transFunction fn n kind sig uses
  checkPointerDepth raw
  match raw.getKind with
  | ``dApiClosed | ``dApiClosedLinked | ``dApiClosedExtern =>
    Macro.throwErrorAt raw "model parameters, `export` and `implements` are the API pattern's, \
      which needs `open CStyle.Ext.Api`"
  | ``dRefinesClosed =>
    Macro.throwErrorAt raw[0] "`refines` is the API pattern's, which needs `open CStyle.Ext.Api`"
  | ``dExternVar =>
    Macro.throwErrorAt raw "`extern` variables are not supported: a module's variables are its own, \
      `static`"
  | ``dLeanClosed =>
    Macro.throwErrorAt raw[1] "`lean struct` and `lean union` are Lean interop, which needs \
      `open CStyle.Ext.Lean`"
  | ``dStruct =>
    let fields := raw[5].getArgs.map parseField
    let packed ← packedAttr #[raw[2], raw[7]] #[raw[0]]
    -- Structs with C's layout need the layouts of their members, so CStyle.Struct elaborates them.
    -- One with pointers, or a heap array (`T xs[]`), is a Lean structure, for now.
    unless ownsHeap fields do Macro.throwUnsupported
    if packed then Macro.throwErrorAt raw[3] "a struct with pointers or `T xs[]` cannot be packed"
    return (← transStruct ⟨raw[3]⟩ fields (unboxed := true)).push (← spellingCmd ⟨raw[3]⟩ ["struct"])
  | ``LeanRule.dLeanStruct =>
    return (← transStruct ⟨raw[2]⟩ (raw[4].getArgs.map parseField)).push
      (← spellingCmd ⟨raw[2]⟩ ["struct"])
  | ``dEnum =>
    let decl := s!"enum {raw[1].getId} {cEnumBody raw[3].getSepArgs};"
    return (← transEnum ⟨raw[1]⟩ raw[3].getSepArgs) ++
      #[← spellingCmd ⟨raw[1]⟩ ["enum"], ← cTypeDeclOf ⟨raw[1]⟩ decl]
  | ``LeanRule.dLeanTagged =>
    return (← transTagged ⟨raw[2]⟩ raw[4].getArgs).push (← spellingCmd ⟨raw[2]⟩ ["union"])
  | ``LeanRule.dLeanTypedefTagged =>
    let name : Ident := ⟨raw[7]⟩
    return (← transTagged name raw[5].getArgs) ++ (← tagAlias raw[3] name "union")
  | ``dTypedef =>
    let name : Ident := ⟨raw[2]⟩
    -- `struct Tag` may not be declared yet, making it incomplete: only the environment knows.
    if raw[1].isOfKind ``tyStruct then
      let kw := Syntax.mkStrLit (typeKeyword ⟨raw[1]⟩)
      return #[← `(command| cstyle_typedef_tag% $kw $(⟨raw[1][1]⟩) $name)]
    let decl := s!"typedef {cTypeText raw[1]} {name.getId};"
    return #[← `(command| public abbrev $name := $(← transType ⟨raw[1]⟩)),
      ← cTypeDeclOf name decl (typeRefs raw[1])]
  | ``dIncomplete =>
    let name : Ident := ⟨raw[1]⟩
    let kw := (firstAtom? raw[0]).getD "struct"
    return (← incompleteDecls name) ++
      #[← spellingCmd name [kw], ← cTypeDeclOf name s!"{kw} {name.getId};"]
  | ``dTypedefEnum =>
    let name : Ident := ⟨raw[6]⟩
    let cmds ← transEnum name raw[4].getSepArgs
    let tag := (optional? raw[2]).map (s!"{·.getId} ") |>.getD ""
    let decl := s!"typedef enum {tag}{cEnumBody raw[4].getSepArgs} {name.getId};"
    return cmds ++ (← tagAlias raw[2] name "enum") ++ #[← cTypeDeclOf name decl]
  | ``dTypedefStruct =>
    let fields := raw[7].getArgs.map parseField
    let packed ← packedAttr #[raw[4], raw[9]] #[raw[0], raw[2], raw[11]]
    unless ownsHeap fields do Macro.throwUnsupported
    let name : Ident := ⟨raw[10]⟩
    if packed then Macro.throwErrorAt name "a struct with pointers or `T xs[]` cannot be packed"
    let tag := (optional? raw[5]).map (·.getId) |>.toList
    return (← transStruct name fields tag (unboxed := true)) ++ (← tagAlias raw[5] name "struct")
  | ``LeanRule.dLeanTypedefStruct =>
    let fields := raw[5].getArgs.map parseField
    let name : Ident := ⟨raw[7]⟩
    let tag := (optional? raw[3]).map (·.getId) |>.toList
    return (← transStruct name fields tag) ++ (← tagAlias raw[3] name "struct")
  | ``dStatic =>
    let vd := raw[1]
    let isConst := (optional? vd[0]).isSome
    let mut out := #[]
    for decl in vd[2].getSepArgs do
      let x : Ident := ⟨decl[1]⟩
      let isPointer := decl[0].getNumArgs > 0
      let isArray := decl[2].getNumArgs > 0
      if isPointer && isArray then
        Macro.throwErrorAt decl "an array of pointers cannot be a static variable"
      if decl[0].getNumArgs > 1 then
        Macro.throwErrorAt decl "a static variable is at most a pointer: `T *x`"
      -- A private constant could not be read by the module's public functions, whose bodies are
      -- public.
      if isConst && !isPointer then
        Macro.throwErrorAt vd[0] "a `static const` never changes: declare it `const`"
      -- Its initial value, as a local declared the same way would start.
      let one := vd.setArg 2 (mkNullNode #[decl])
      out := out ++ (← (← fixedArrayDecls one).mapM fun (t, n) => `(command| cstyle_fixed_array% ($t) ($n)))
      let seq ← mkSeq ((← transDeclarators {} one).push (← `(doElem| pure $x:ident)))
      out := out.push (← `(command| @[expose] private def $x := Id.run do $seq))
      let kind := if isArray then "array" else if isPointer then "pointer" else "value"
      out := out.push ⟨Syntax.node .none `CStyle.cStaticDecl #[Syntax.atom .none "cstyle_static%", x,
        Syntax.mkStrLit kind, mkNullNode (if isConst then #[mkAtom "const"] else #[]), vd[1],
        mkNullNode #[one]]⟩
    return out
  | ``dConst =>
    -- `x.cConst` marks it a constant, which a header declares if its type is the header's.
    let x : Ident := ⟨raw[2]⟩
    let v ← storedAs raw[4] ⟨placeCalls "const" (← transExpr ⟨raw[4]⟩)⟩
    return #[← `(command| @[expose] public def $x:ident : $(← transType ⟨raw[1]⟩) := $v),
      ← `(command| public def $(mkIdentFrom x (x.getId ++ `cConst)):ident : Unit := ())]
  | _ => Macro.throwErrorAt d "unsupported C declaration"

-- Registered last: as a command alternative, `cdecl` would otherwise make the command quotations
-- above ambiguous.
syntax (name := cdeclCmd) cdeclChecked : command

@[command_elab cUnboxed] meta def elabCUnboxed : Lean.Elab.Command.CommandElab := fun stx => do
  let cmd := stx[1]
  unless isAttribute (← getEnv) `unboxed_struct do return ← Lean.Elab.Command.elabCommand cmd
  -- `declModifiers` is the declaration's first part; its attributes are its second.
  let attr ← `(Lean.Parser.Term.attrInstance| unboxed_struct)
  let mods := cmd[0]
  let attrs := mods[1]
  let attrs ← if attrs.getNumArgs == 0 then do
      let a ← `(Lean.Parser.Term.attributes| @[$attr:attrInstance])
      pure (Lean.mkNullNode #[a])
    else
      let inner := attrs[0]
      pure (Lean.mkNullNode #[inner.setArg 1 (Lean.mkNullNode (Lean.mkSepArray (inner[1].getSepArgs.push attr.raw) (Lean.mkAtom ",")))])
  Lean.Elab.Command.elabCommand (cmd.setArg 0 (mods.setArg 1 attrs))

/-! ### Sources

The C text of a function is a program of its own for `c_source%` (`CStyle.Print`), which prints it
as C that needs no Lean. The translation to Lean does not keep it, so each function, implementation
and static variable is recorded as it was written. -/

/-- A function or static variable as written, with C names normalized. -/
structure CSource where
  /-- Its Lean name, without the prefix of a private one. An implementation has its export's. -/
  name : Name
  /-- `function`, `implements` or `static`. -/
  kind : String
  mod : Name
  /-- The function as a `dFun`, or the static variable's `cvardecl`, without positions. -/
  stx : Syntax
  /-- Where its names are resolved. -/
  ns : Name
  opens : List OpenDecl
  /-- It was declared under `printed.strict`. -/
  strict : Bool := false

meta instance : Inhabited CSource := ⟨⟨.anonymous, "", .anonymous, .missing, .anonymous, [], false⟩⟩

meta section
register_option printed.strict : Bool := {
  defValue := false
  descr := "`c_source%` refuses each function declared here wherever it would add a test or a value \
    for what the core defines and C does not (an index out of bounds, a divisor of zero, a shift \
    count of the width or more, a `strnlen` bound past the array, a variable not given a value), \
    naming what the source must show"
}
end

/-- Every function and static variable recorded, the imported ones by module. -/
meta initialize sourceExt :
    Lean.SimplePersistentEnvExtension CSource (Array (Array CSource) × Array CSource) ←
  Lean.registerSimplePersistentEnvExtension {
    addImportedFn := fun es => (es, #[])
    addEntryFn := fun (es, new) e => (es, new.push e) }

/-- `s` without its positions, which mean nothing in another file. -/
meta partial def withoutInfo : Syntax → Syntax
  | .node _ k args => .node .none k (args.map withoutInfo)
  | .atom _ v => .atom .none v
  | .ident _ _ n _ => .ident .none n.toString.toRawSubstring n []
  | .missing => .missing

/-- Records the function or static variable `x`, written as `s`. -/
meta def recordSource (kind : String) (x : Name) (s : Syntax) : Lean.Elab.Command.CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let entry : CSource := { name := ns ++ x.eraseMacroScopes, kind, mod := (← getEnv).mainModule,
                           stx := withoutInfo s, ns, opens := ← Lean.getOpenDecls,
                           strict := printed.strict.get (← Lean.getOptions) }
  modifyEnv (sourceExt.addEntry · entry)

/-! ### Functions calling each other

C declares a function before it is defined, with a prototype, so that functions may call each
other. Lean declares such functions together, in a `mutual` block, as `partial` definitions: Lean
cannot prove that such recursion ends. A prototype makes its function pending; a function that is
pending, or that calls one that is or one held back, is held back until none it calls, directly or
through others held back, is pending; those held back are then declared together. A function still
held back at the end of the file calls a prototype never defined: that is an error. -/

/-- `cstyle_proto% f`: `f` is declared, and will be defined. -/
syntax (name := cProto) "cstyle_proto%" ident : command
/-- `cstyle_fun% f cmds`: the declarations of the function `f`. -/
syntax (name := cFun) "cstyle_fun%" ident command* : command
/-- `cstyle_helper% d sig`: the function `d`, with the C prototype `sig`, as an implementation's
helper, which makes platform calls (`CStyle.Implements`). -/
syntax (name := cHelper) "cstyle_helper%" cdecl str : command

/-- Whether `f`, called without model arguments, is the platform's: an `extern` taking model
arguments, or a helper making such calls, each recording its model parameters in `f.cModel`. -/
meta def isPlatformCallee (f : Syntax) : Lean.Elab.Term.TermElabM Bool := do
  return (← modelParamsOf f) > 0 && (← cDecl? f `cModel).isSome

structure Pending where
  /-- Functions declared by a prototype and not yet defined. -/
  declared : Array Name := #[]
  /-- The functions held back, with their declarations. -/
  held : Array (Name × Array Syntax) := #[]
  /-- Where each function in `declared` was declared, for the error if it never is defined. -/
  protos : Array (Name × Syntax) := #[]

meta instance : Inhabited Pending := ⟨{}⟩

meta initialize pendingExt : Lean.EnvExtension Pending ← Lean.registerEnvExtension (pure {})

@[command_elab cProto] meta def elabCProto : Lean.Elab.Command.CommandElab := fun stx => do
  let f := stx[1].getId
  -- C allows a prototype after the definition too: the function is defined, not pending.
  if (← getEnv).contains ((← Lean.getCurrNamespace) ++ f) then return
  modifyEnv fun env => pendingExt.modifyState env fun st =>
    if st.declared.contains f then st
    else { st with declared := st.declared.push f, protos := st.protos.push (f, stx[1]) }

/-- The functions of `held` that call one of `declared`, directly or through others of `held`:
those still to hold back. -/
meta def blockedBy (declared : Array Name) (held : Array (Name × Array Syntax)) : Array Name := Id.run do
  let calls := held.map fun (f, cs) => (f, cs.flatMap identsIn)
  let mut blocked := (calls.filter fun (_, ns) => ns.any declared.contains).map (·.1)
  let mut more := true
  while more do
    let next := calls.filter fun (f, ns) => !blocked.contains f && ns.any blocked.contains
    more := !next.isEmpty
    blocked := blocked ++ next.map (·.1)
  return blocked

/-- At the end of the file, the functions still held back, which call a prototype never defined,
are reported, so that they do not disappear silently. -/
@[command_elab Lean.Parser.Command.eoi] meta def elabPendingEoi : Lean.Elab.Command.CommandElab :=
  fun _ => do
    -- This module's own end: its extension is not yet initialized, and it holds no functions.
    if ((← getEnv).getModuleIdxFor? ``pendingExt).isNone then Lean.Elab.throwUnsupportedSyntax
    let st := pendingExt.getState (← getEnv)
    if st.held.isEmpty then Lean.Elab.throwUnsupportedSyntax
    modifyEnv fun env => pendingExt.setState env {}
    for (p, ref) in st.protos do
      let lost := blockedBy #[p] st.held
      unless st.declared.contains p && !lost.isEmpty do continue
      let lost := ", ".intercalate (lost.toList.map fun f => s!"`{f}`")
      Lean.logErrorAt ref m!"`{p}` is declared by a prototype but never defined, so the functions \
        calling it, directly or through others, are not defined: {lost}"

/-- `cmd`, a `def`, made `partial`. -/
meta def makePartial (cmd : Syntax) : Syntax :=
  let mods := cmd[0]
  cmd.setArg 0 (mods.setArg 6 (Lean.mkNullNode
    #[Syntax.node .none ``Lean.Parser.Command.partial #[Lean.mkAtom "partial"]]))

/-- The full names of the types `uses` names, separated by commas. One that does not resolve is
left out: elaborating the declaration naming it reports it. -/
meta def usesText (uses : Array Syntax) : Lean.Elab.Command.CommandElabM String := do
  let names ← uses.filterMapM fun u => Lean.Elab.Command.liftCoreM do
    try some <$> Lean.resolveGlobalConstNoOverload u catch _ => pure none
  return ",".intercalate (names.toList.map toString)

/-- The value of the enumerator `x`, an `int32_t` constant. -/
meta def enumeratorValue (x : Ident) : Lean.Elab.Command.CommandElabM Int :=
  Lean.Elab.Command.liftTermElabM do
    let n ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo x
    let bits ← Lean.Meta.withTransparency .all <| Lean.Meta.whnf <|
      mkApp (mkConst ``UInt32.toNat) (mkApp (mkConst ``Int32.toUInt32) (mkConst n))
    let some k := bits.rawNatLit? <|> bits.nat?
      | throwErrorAt x "an enumerator's value is a constant"
    return if k < 2 ^ 31 then (k : Int) else (k : Int) - 2 ^ 32

@[command_elab cEnumCmd] meta def elabCEnum : Lean.Elab.Command.CommandElab := fun stx => do
  let name : Ident := ⟨stx[1]⟩
  let items := stx[3].getSepArgs.map fun i => ((⟨i[0]⟩ : Ident), (⟨i[2]⟩ : Term))
  -- The values first, with the enum an `int32_t`: an enumerator's value may use the ones before
  -- it, and which type the enum has depends on all of them.
  let values ← withoutModifyingEnv do
    Lean.Elab.Command.elabCommand (← `(command| public abbrev $name := int32_t))
    items.mapM fun (x, v) => do
      Lean.Elab.Command.elabCommand (← `(command| public abbrev $x : $name := c_enumval% ($v)))
      enumeratorValue x
  let ty ← if values.all (0 ≤ ·) then `(uint32_t) else `(int32_t)
  Lean.Elab.Command.elabCommand (← `(command| public abbrev $name := $ty))
  Lean.Elab.Command.elabCommand (← `(command|
    public def $(mkIdentFrom name (name.getId ++ `cEnum)):ident : Unit := ()))
  for ((x, _), v) in items.zip values do
    let lit ← if v < 0 then `(c_ilit% - $(Syntax.mkNumLit (toString (-v))):num)
      else `(c_ilit% $(Syntax.mkNumLit (toString v)):num)
    Lean.Elab.Command.elabCommand (← `(command| public abbrev $x : $name := $lit))
    Lean.Elab.Command.elabCommand (← `(command| @[expose] public def
      $(mkIdentFrom x (x.getId ++ `cEnumerator)):ident : String := $(Syntax.mkStrLit (toString v))))

public meta section

/-- `A = B` for two enumerators of an `unsigned int` enum, decided. An `int32_t` enum's are decided
by `Int32.ofUInt32.injEq`, as their values are `Int32.ofUInt32` literals; a `uint32_t` literal
has no constructor to see through, and its name hides it. -/
simproc enumeratorEq ((_ : UInt32) = _) := fun e => do
  let_expr Eq _ a b := e | return .continue
  let env ← getEnv
  let isEnumerator (x : Expr) := match x with
    | .const n _ => env.contains (n ++ `cEnumerator)
    | _ => false
  unless isEnumerator a && isEnumerator b do return .continue
  let value (x : Expr) : MetaM (Option Nat) := do
    return (← Lean.Meta.withTransparency .all <| Lean.Meta.whnf
      (mkApp (mkConst ``UInt32.toNat) x)).rawNatLit?
  let (some va, some vb) := (← value a, ← value b) | return .continue
  -- Proved by `decide`, which unfolds the enumerators.
  let eq := va == vb
  let d ← Lean.Meta.mkDecide e
  let thm := if eq then ``eq_true_of_decide else ``eq_false_of_decide
  let proof := mkApp3 (mkConst thm) e d.appArg! (← Lean.Meta.mkEqRefl (toExpr eq))
  return .done { expr := mkConst (if eq then ``True else ``False), proof? := some proof }

end

@[command_elab cTypeDeclCmd] meta def elabCTypeDecl : Lean.Elab.Command.CommandElab := fun stx => do
  let some decl := stx[2].isStrLit? | Lean.Elab.throwUnsupportedSyntax
  let x := stx[1]
  for (suffix, value) in [(`cTypeDecl, decl), (`cTypeUses, ← usesText stx[4].getSepArgs)] do
    Lean.Elab.Command.elabCommand (← `(command| @[expose] public def
      $(mkIdentFrom x (x.getId ++ suffix)):ident : String := $(Syntax.mkStrLit value)))

@[command_elab cModelDecl] meta def elabCModelDecl : Lean.Elab.Command.CommandElab := fun stx => do
  let f : Ident := ⟨stx[1]⟩
  let n := stx[2].isNatLit?.getD 0
  let (some kind, some sig) := (stx[3].isStrLit?, stx[4].isStrLit?) | Lean.Elab.throwUnsupportedSyntax
  let uses := stx[6].getSepArgs
  let record (suffix : Name) (value : String) : Lean.Elab.Command.CommandElabM Unit := do
    let x := mkIdentFrom f (f.getId ++ suffix)
    let lit := Syntax.mkStrLit value
    Lean.Elab.Command.elabCommand (← if kind == "static" then `(command| private def $x : String := $lit)
      else `(command| @[expose] public def $x : String := $lit))
  -- A prototype recorded them first: the definition must agree.
  -- Its own: a function of the same name outside the namespace is another one.
  let declared ← Lean.Elab.Command.liftTermElabM (ownDecl? f `cModelParams)
  if declared.isSome then
    let m ← Lean.Elab.Command.liftTermElabM (modelParamsOf f)
    unless m == n do
      throwErrorAt f "`{f.getId}` has {n} model parameters here, but {m} in its prototype"
  else if n > 0 then record `cModelParams (toString n)
  for (k, suffix) in [("export", `cExport), ("extern", `cExtern)] do
    if kind == k && (← Lean.Elab.Command.liftTermElabM (ownDecl? f suffix)).isNone then
      if kind == "export" then
        -- Its place among the module's exports, for its header: an imported module's
        -- declarations have no positions to order them by, and it records them unordered.
        let order := (← getEnv).constants.foldStage2 (fun count name _ =>
          if let .str _ "cExport" := name then count + 1 else count) 0
        record `cExportOrder (toString order)
        record `cExportUses (← usesText uses)
      record suffix sig

@[command_elab cModelCheck] meta def elabCModelCheck : Lean.Elab.Command.CommandElab := fun stx => do
  let has ← Lean.Elab.Command.liftTermElabM (modelParamsOf stx[1])
  if let some msg := modelArgsError? stx[1].getId has (stx[2].isNatLit?.getD 0) (apiOpen (← getEnv)) then
    throwErrorAt stx[1] msg

/-! ### Functions using static variables -/

/-- `cstyle_static% x kind const type`: `x` is a static variable of the module, of `kind` `value`,
`array` or `pointer` (see `StaticVar`). -/
syntax (name := cStaticDecl) "cstyle_static%" ident str (&"const")? ctype (cvardecl)? : command
meta instance : Inhabited StaticVar := ⟨⟨.anonymous, false, false, false, .missing⟩⟩

/-- The module's static variables, in the order they are declared. -/
meta initialize staticsExt : Lean.EnvExtension (Array StaticVar) ← Lean.registerEnvExtension (pure #[])

@[command_elab cStaticDecl] meta def elabCStaticDecl : Lean.Elab.Command.CommandElab := fun stx => do
  let kind := stx[2].isStrLit?.getD ""
  let v : StaticVar := ⟨stx[1].getId, kind == "array", kind == "pointer", (optional? stx[3]).isSome,
    stx[4]⟩
  modifyEnv fun env => staticsExt.modifyState env (·.push v)
  if let some d := optional? stx[5] then recordSource "static" v.name d

/-- The functions `s` calls. -/
meta partial def calleesIn (s : Syntax) : Array Syntax :=
  let here := if s.isOfKind ``eCall || s.isOfKind ``ApiRule.eModelCall then #[s[0]] else #[]
  s.getArgs.foldl (fun acc a => acc ++ calleesIn a) here

/-- The variables `s` uses, by the first part of their name. -/
meta partial def varsIn (s : Syntax) : Array Name :=
  if s.isOfKind ``eVar then s[0].getId.components.head?.toArray
  else s.getArgs.foldl (fun acc a => acc ++ varsIn a) #[]

/-- The names `s` declares: its locals. -/
meta partial def localsIn (s : Syntax) : Array Syntax :=
  let here := if s.isOfKind ``cdeclarator then #[s[1]] else #[]
  s.getArgs.foldl (fun acc a => acc ++ localsIn a) here

/-- Whether the function `f` with the body `body` is among functions calling each other through
prototypes: declared by one, or calling one not yet defined or held back. If it is, it is no longer
pending, for it is not to be defined: the caller reports why. -/
meta def callsPending (f : Name) (body : Syntax) : Lean.Elab.Command.CommandElabM Bool := do
  let st := pendingExt.getState (← getEnv)
  let pending (g : Name) := st.declared.contains g || st.held.any (·.1 == g)
  unless pending f || (calleesIn body).any (pending ·.getId) do return false
  modifyEnv fun env => pendingExt.modifyState env fun st => { st with declared := st.declared.erase f }
  return true

/-- The static variables the function `d`, with `n` model parameters, uses: those its body names,
and those of the functions it calls. -/
meta def staticsOf (d : Syntax) (n : Nat) : Lean.Elab.Command.CommandElabM Hidden := do
  let env ← getEnv
  let f := d[4]
  let body := d[8]
  let statics := staticsExt.getState env
  let names := statics.map (·.name)
  let params := d[6].getSepArgs.filterMap fun p => optional? p[3]
  for x in params ++ localsIn body do
    if names.contains x.getId then
      throwErrorAt x "`{x.getId}` is a static variable of this module: a parameter or local of the \
        same name would hide it"
  -- Each static variable used, and whether it may be written: assigned, or passed to a call.
  let written := assignedVars body
  let mut uses : Array (Name × Bool) :=
    ((varsIn body).filter names.contains).map fun x => (x, written.contains x)
  let mut calls := #[]
  let mut seen : Array Name := #[]
  for g in calleesIn body do
    if g.getId == f.getId || seen.contains g.getId then continue
    seen := seen.push g.getId
    let some (.defnInfo c) ← Lean.Elab.Command.liftTermElabM (cDecl? g `cStatics) | continue
    let .lit (.strVal s) := c.value.consumeMData | continue
    if (env.getModuleIdxFor? c.name).isSome then
      throwErrorAt g "`{g.getId}` uses static variables of its module, which only that module's \
        functions can call it with"
    let theirs := (s.splitOn ",").toArray.map fun e =>
      match e.splitOn ":" with
      | [x, w] => (Name.mkSimple x, w == "w")
      | _ => (Name.mkSimple e, true)
    calls := calls.push (g.getId, ← Lean.Elab.Command.liftTermElabM (modelParamsOf g), theirs.map (·.1))
    uses := uses ++ theirs
  let used := statics.filterMap fun v =>
    if uses.any (·.1 == v.name) then some (v, uses.any fun (x, w) => x == v.name && w) else none
  if used.isEmpty then return ⟨#[], #[], calls, ""⟩
  -- A function declared by a prototype was called as using none, and one calling it is held back
  -- (`elabCFun`), its record with it.
  if ← callsPending f.getId body then
    throwErrorAt f "functions calling each other cannot use static variables: `{f.getId}` uses \
      `{used[0]!.1.name}`"
  let mine := used.map (·.1.name)
  if (calleesIn body).any (·.getId == f.getId) then calls := calls.push (f.getId, n, mine)
  let params := used.map fun (v, w) => staticParam f v !w
  let derefs := (used.filter fun (v, _) => !v.isArray).map (·.1.name)
  let record := ",".intercalate (used.toList.map fun (v, w) => s!"{v.name}:{if w then "w" else "r"}")
  return ⟨params, derefs, calls, record⟩

/-- The function `d` of a `cstyle_defn%` with the static variables it uses (see `withStatics`), and
the declaration recording them, `f.cStatics`. -/
meta def staticsDefn (d : Syntax) : Lean.Elab.Command.CommandElabM (Syntax × Array Syntax) := do
  let n ← Lean.Elab.Command.liftTermElabM (modelParamsOf d[4])
  let hidden ← staticsOf d n
  if hidden.calls.isEmpty && hidden.params.isEmpty then return (d, #[])
  let d := withStatics d n hidden
  if hidden.record.isEmpty then return (d, #[])
  let x := mkIdentFrom d[4] (d[4].getId ++ `cStatics)
  let lit := Syntax.mkStrLit hidden.record
  let record ← if (optional? d[0]).isSome then `(command| private def $x : String := $lit)
    else `(command| @[expose] public def $x : String := $lit)
  return (d, #[record])


/-- The constant the type `t` names and the header whose struct it is, if it is one's, written as C
spells it. -/
meta def headerOfType? (t : Syntax) : Lean.Elab.Command.CommandElabM (Option CHeader) := do
  unless t.isOfKind ``tyName || t.isOfKind ``tyStruct do return none
  if (scalarName? ⟨t⟩).isSome then return none
  let x := t[if t.isOfKind ``tyName then 0 else 1]
  let some full ← Lean.Elab.Command.liftCoreM do
      try some <$> Lean.resolveGlobalConstNoOverload x catch _ => pure none | return none
  let some h := header? (← getEnv) full | return none
  Lean.Elab.Command.liftTermElabM do
    Lean.Elab.addConstInfo x full
    checkSpelling x (typeKeyword ⟨t⟩) x.getId full
  return some h

/-- `s` with the struct of each header it names its hidden parameter, and those headers. -/
meta partial def nameHeaders (s : Syntax) :
    StateT (Array CHeader) Lean.Elab.Command.CommandElabM Syntax := do
  if let some h ← headerOfType? s then
    modify fun hs => if hs.any (·.name == h.name) then hs else hs.push h
    let x := s[if s.isOfKind ``tyName then 0 else 1]
    return Syntax.node .none ``tyName #[mkIdentFrom x (headerVar h.root)]
  match s with
  | .node info k args => return .node info k (← args.mapM nameHeaders)
  | _ => return s

/-- The first variable in `s` of the struct of a header that C's initial value, zeros, would need the
members of, or an array of them. -/
meta partial def unmadeStruct? (vars : Array Name) (s : Syntax) : Option (Syntax × String) :=
  let here := if s.isOfKind ``cvardecl && s[1].isOfKind ``tyName && vars.contains s[1][0].getId then
      s[2].getSepArgs.findSome? fun d =>
        if d[2].getNumArgs > 0 then some (d[1], "an array of them is not supported")
        else if d[0].getNumArgs > 0 then none
        else if d[3].getNumArgs < 2 || firstAtom? d[3][1] == some "{" then
          some (d[1], "nothing but its header's calls can make one: give it the result of a call, or \
            another one")
        else none
    else none
  here <|> s.getArgs.findSome? (unmadeStruct? vars)

/-- The variables of `d` that are structs of headers, whose types are `vars`, or pointers to one: those
that it declares once, so that no other variable has the name. -/
meta partial def structVars (vars : Array Name) (d : Syntax) : Array Name :=
  let all := declared d
  all.filterMap fun (x, own) => if own && (all.filter (·.1 == x)).size == 1 then some x else none
where
  declared (s : Syntax) : Array (Name × Bool) :=
    let own (t : Syntax) := t.isOfKind ``tyName && vars.contains t[0].getId
    if s.isOfKind ``cparam then
      if (optional? s[3]).isSome then #[(s[3][0].getId, own s[1] && s[3][1].getNumArgs == 0)] else #[]
    else if s.isOfKind ``cvardecl then
      s[2].getSepArgs.map fun x => (x[1].getId, own s[1] && x[2].getNumArgs == 0)
    else s.getArgs.foldl (fun acc a => acc ++ declared a) #[]

/-- The first of the variables `xs`, structs of headers or pointers to one, that `s` compares or uses as
a condition. -/
meta partial def comparedStruct? (xs : Array Name) (s : Syntax) : Option Syntax :=
  let root (e : Syntax) : Syntax :=
    let e := unparen e
    if e.isOfKind ``eDeref then unparen e[1] else e
  let conditions :=
    if s.getNumArgs == 3 && ["==", "!=", "&&", "||"].contains (s[1].getAtomVal.trimAscii.toString) then
      [s[0], s[2]]
    else if s.isOfKind ``eNot then [s[1]]
    else if s.isOfKind ``eCond then [s[0]]
    else if s.isOfKind ``sIf || s.isOfKind ``sWhile then [s[2]]
    else if s.isOfKind ``sDoWhile then [s[4]]
    else if s.isOfKind ``sFor then s[4].getArgs.toList
    else []
  ((conditions.map root).find? fun a => a.isOfKind ``eVar && xs.contains a[0].getId) <|>
    s.getArgs.findSome? (comparedStruct? xs)

/-- The header whose struct the function `f` names in its body alone, if there is one: a call of it
does not say of which provider it is. -/
meta def hiddenHeader? (f : Syntax) : Lean.Elab.Term.TermElabM (Option CHeader) := do
  let hs ← headersOf f
  if hs.isEmpty then return none
  let info ← Lean.getConstInfo (← Lean.Elab.realizeGlobalConstNoOverloadWithInfo f)
  Lean.Meta.forallTelescope info.type fun xs r => do
    let types ← (← xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit).mapM (Lean.Meta.inferType ·)
    hs.findM? fun h => do
      let some x ← xs.findM? fun x => return (← x.fvarId!.getUserName) == headerVar h.root | return false
      return !(types.push r).any (·.containsFVar x.fvarId!)

/-- The function `d`, naming no header's struct any more but by its hidden parameter, and the headers
it is about any provider of: those it names, and those its callees take whose struct is the same. -/
meta def headerUse (d : Syntax) : Lean.Elab.Command.CommandElabM (Syntax × HeaderUse) := do
  if (headerExt.getState (← getEnv)).isEmpty then return (d, {})
  let (d', named) ← (nameHeaders d).run #[]
  let f := d[4]
  if named.isEmpty then
    for g in calleesIn d[8] do
      if let some h ← Lean.Elab.Command.liftTermElabM (hiddenHeader? g) then
        throwErrorAt g "`{g.getId}` is about any `{h.name}`, and neither its parameters nor its result \
          say which: only a function that names `{h.name}` itself can call it"
    return (d, {})
  if ← callsPending f.getId d[8] then
    throwErrorAt f "functions calling each other, declared by a prototype, cannot be about a \
      header's struct: `{f.getId}` names `{named[0]!.name}`"
  let roots := named.map (·.root)
  if let .str _ s := f.getId then
    if s.startsWith "prop_" || s.startsWith "witness_" then
      if let some r := roots.find? (· != roots[0]!) then
        throwErrorAt f "a rule is about the providers of one struct, and `{f.getId}` names two, \
          `{roots[0]!}` and `{r}`: it could be proved of no type"
  if let some (x, why) := unmadeStruct? (roots.map headerVar) d' then
    throwErrorAt x "`{x.getId}` is of a header's struct, which each provider decides: {why}"
  if let some x := comparedStruct? (structVars (roots.map headerVar) d') d'[8] then
    throwErrorAt x "`{x[0].getId}` is of a header's struct, which each provider decides: neither it nor a \
      pointer to it can be compared or be a condition: use what its header's calls say of it"
  let mut headers := named
  let mut calls := #[]
  for g in calleesIn d[8] do
    if g.getId == f.getId || calls.any (·.1 == g.getId) then continue
    let theirs := (← Lean.Elab.Command.liftTermElabM (headersOf g)).filter (roots.contains ·.root)
    if theirs.isEmpty then continue
    for h in theirs do
      unless headers.any (·.name == h.name) do headers := headers.push h
    let vars := theirs.foldl (init := #[]) fun (acc : Array Name) h =>
      let x := headerVar h.root
      if acc.contains x then acc else acc.push x
    calls := calls.push (g.getId, vars)
  return (d', { headers, calls })

@[command_elab cFun] meta def elabCFun : Lean.Elab.Command.CommandElab := fun stx => do
  let f := stx[1].getId
  -- Its calls pass as many model arguments as their callees have model parameters, or the
  -- function is not declared: an error in its body would only repeat the mistake.
  let (helper, cmds) := stx[2].getArgs.partition (·.isOfKind ``cHelper)
  let (checks, cmds) := cmds.partition (·.isOfKind ``cModelCheck)
  -- A call without model arguments of a platform call, or of a helper making them, makes this
  -- function a helper too.
  if let some h := helper[0]? then
    let platform ← checks.anyM fun c => do
      pure (c[2].isNatLit? == some 0) <&&> Lean.Elab.Command.liftTermElabM (isPlatformCallee c[1])
    if platform then return ← Lean.Elab.Command.elabCommand h
  -- Its model parameters are recorded at once, even when it is held back, for the calls of the
  -- functions it calls each other with.
  let (models, cmds) := cmds.partition (·.isOfKind ``cModelDecl)
  for c in models do Lean.Elab.Command.elabCommand c
  for c in checks do
    try elabCModelCheck c
    catch ex =>
      modifyEnv fun env => pendingExt.modifyState env fun st => { st with declared := st.declared.erase f }
      throw ex
  let cmds ← cmds.flatMapM fun c => do
    unless c.isOfKind ``cDefn do return #[c]
    let statics := (staticsExt.getState (← getEnv)).map fun v =>
      (v.name, ((if v.isPointer then 1 else 0), v.isArray))
    if let some (s, msg) := pointerUseError? c[1] statics then throwErrorAt s msg
    let (d, use) ← headerUse c[1]
    if use.headers.isEmpty then
      if (← Lean.Elab.Command.liftTermElabM (modelParamsOf c[1][4])) == 0 then
        recordSource "function" f c[1]
    else if let some m := models.find? fun m => m[3].isStrLit?.any (["export", "extern"].contains ·) then
      throwErrorAt c[1][4] "`{f}` names the struct of the header `{use.headers[0]!.name}`, which \
        each provider decides, so C cannot call it: it cannot be `{m[3].isStrLit?.getD ""}`"
    let (d, statics) ← staticsDefn d
    let handles ← handleParams d
    return statics ++ (← Lean.Elab.liftMacroM (transFun d handles use)).map (·.raw)
  let st := pendingExt.getState (← getEnv)
  let calls := cmds.any fun c => (identsIn c).any fun n =>
    st.declared.contains n || st.held.any (·.1 == n)
  if !st.declared.contains f && !calls then
    for c in cmds do Lean.Elab.Command.elabCommand c
    return
  let declared := st.declared.erase f
  let held := st.held.push (f, cmds)
  -- Those calling no pending function, even through others held back, are declared now; a
  -- prototype never defined holds back only the functions calling it.
  let blocked := blockedBy declared held
  let (stillHeld, ready) := held.partition fun (g, _) => blocked.contains g
  modifyEnv fun env => pendingExt.setState env { st with
    declared, held := stillHeld, protos := st.protos.filter fun (p, _) => declared.contains p }
  if ready.isEmpty then return
  let st : Pending := { held := ready }
  -- Each function's other declarations (`f.cRefs`, ...), then the functions together, then the
  -- move checks.
  let declName (c : Syntax) : Name :=
    if c.isOfKind ``Lean.Parser.Command.declaration then c[1][1][0].getId else .anonymous
  let isDef (f : Name) (c : Syntax) := c.isOfKind ``cTotal || declName c == f
  for (f, cs) in st.held do
    for c in cs do
      unless isDef f c || c.isOfKind `CStyle.cMoves do Lean.Elab.Command.elabCommand c
  let defs := st.held.flatMap fun (f, cs) => (cs.filter (isDef f)).map fun c =>
    makePartial (if c.isOfKind ``cTotal then c[2] else c)
  if defs.size == 1 then Lean.Elab.Command.elabCommand defs[0]!
  else
    Lean.Elab.Command.elabCommand (Syntax.node .none ``Lean.Parser.Command.mutual
      #[Lean.mkAtom "mutual", Lean.mkNullNode defs, Lean.mkAtom "end"])
  for (_, cs) in st.held do
    for c in cs do
      if c.isOfKind `CStyle.cMoves then Lean.Elab.Command.elabCommand c

/-- `cstyle_typed_arrays%`: declares the heap arrays of wider scalars (`typedArrays`), each a
`ByteArray` of its elements' bytes, where the compiler reads and writes them whole
(`ByteArray.ugetU32` ...); without that, heap arrays of them are `Array`s. -/
syntax (name := cTypedArrays) "cstyle_typed_arrays%" : command

@[command_elab cTypedArrays] meta def elabCTypedArrays : Lean.Elab.Command.CommandElab := fun _ => do
  unless (← getEnv).contains `ByteArray.ugetU32 do return
  -- Each: name, element, width, the read and write, and the conversions from and to them.
  let specs : List (String × String × Nat × String × String × String × String) := [
    ("U16Array", "UInt16", 2, "ugetU16", "usetU16", "", ""),
    ("I16Array", "Int16", 2, "ugetU16", "usetU16", ".toInt16", ".toUInt16"),
    ("U32Array", "UInt32", 4, "ugetU32", "usetU32", "", ""),
    ("I32Array", "Int32", 4, "ugetU32", "usetU32", ".toInt32", ".toUInt32"),
    ("U64Array", "UInt64", 8, "ugetU64", "usetU64", "", ""),
    ("I64Array", "Int64", 8, "ugetU64", "usetU64", ".toInt64", ".toUInt64"),
    ("F32Array", "Float32", 4, "ugetF32", "usetF32", "", "")]
  for (arr, elem, w, get, set, ofRaw, toRaw) in specs do
    let src := s!"
/-- A heap array of `{elem}`s, kept as the `ByteArray` of their bytes. -/
public structure CStyle.{arr} where
  bytes : ByteArray
  deriving Inhabited, BEq, DecidableEq, Repr

@[inline] public def CStyle.{arr}.getU (a : CStyle.{arr}) (i : USize) : {elem} :=
  if h : i < a.bytes.usize / {w} then (a.bytes.{get} i h){ofRaw} else 0

@[inline] public def CStyle.{arr}.modifyU (a : CStyle.{arr}) (i : USize) (f : {elem} → {elem}) :
    CStyle.{arr} :=
  if h : i < a.bytes.usize / {w} then
    ⟨a.bytes.{set} i (f (a.bytes.{get} i h){ofRaw}){toRaw} h⟩
  else a

public instance : CHeapArray CStyle.{arr} {elem} where
  get a i := a.getU i.toUSize
  modify a i f := a.modifyU i.toUSize f
  getU := CStyle.{arr}.getU
  modifyU := CStyle.{arr}.modifyU
  toArray a := (Array.range (a.bytes.size / {w})).map fun i => a.getU i.toUSize
  size a := a.bytes.size / {w}
  zeros n := ⟨⟨Array.replicate (n * {w}) 0⟩⟩
"
    -- The declarations, separated by blank lines, parsed and elaborated in order.
    for part in src.splitOn "\n\n" do
      if part.trimAscii.isEmpty then continue
      match Lean.Parser.runParserCategory (← getEnv) `command part with
      | .ok stx => Lean.Elab.Command.elabCommand stx
      | .error e => throwError "cstyle_typed_arrays%: {e}"

@[command_elab cTypedefTag] meta def elabCTypedefTag : Lean.Elab.Command.CommandElab := fun stx => do
  let some kw := stx[1].isStrLit? | Lean.Elab.throwUnsupportedSyntax
  let (tag, name) : Ident × Ident := (⟨stx[2]⟩, ⟨stx[3]⟩)
  let declared ← Lean.Elab.Command.liftCoreM do
    try
      discard <| Lean.resolveGlobalConstNoOverload tag
      pure true
    catch _ => pure false
  let decl := s!"typedef {kw} {tag.getId} {name.getId};"
  let cmds ← if declared then
      Lean.Elab.liftMacroM do
        return #[← `(command| public abbrev $name := c_type% $(Syntax.mkStrLit kw) $tag),
          ← cTypeDeclOf name decl #[tag]]
    else
      Lean.Elab.liftMacroM do
        return (← incompleteDecls name) ++ (← tagAlias (mkNullNode #[tag]) name kw) ++
          #[← cTypeDeclOf name decl]
  for c in cmds do Lean.Elab.Command.elabCommand c

/-- `cstyle_moves% f`: checks the function `f`'s moves (CStyle.Moves). -/
syntax (name := cMoves) "cstyle_moves%" cdecl : command

@[macro cdeclCmd] meta def expandCDecl : Macro
  | `(command| $d:cdecl) => return mkNullNode (← transDecl d)
  | _ => Macro.throwUnsupported

end CStyle

end
