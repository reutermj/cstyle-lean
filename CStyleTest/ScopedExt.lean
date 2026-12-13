module

public meta import Lean.Elab.Command
public import CStyle

/-! Extensions that are only active where their namespace is open, for `CStyleTest.Scoped`:
`scoped` declarations with new keywords (`spec_only`, `refines`), a call form `f<m>(x)` in a small
expression category with comparisons, and a macro and an elaborator keyed on their kinds. -/

public section

namespace CStyleTest.Scoped

open Lean Elab Command

/-- A tree by the last component of its kinds, without its tokens. -/
meta partial def shape : Syntax → String
  | .node _ k args =>
    let args := args.filter fun a => !a.isAtom && !(a.isOfKind nullKind && a.getNumArgs == 0)
    if k == nullKind then " ".intercalate (args.map shape).toList
    else if k.getString! == "sVar" || k.getString! == "sParen" then shape args[0]!
    else s!"{k.getString!}({", ".intercalate (args.map shape).toList})"
  | .ident _ _ n _ => n.toString
  | .atom _ v => v
  | .missing => "?"

/-- `#show_cdecl d`: the tree the parser gave the declaration `d`, by its kinds. -/
syntax (name := showDecl) "#show_cdecl " cdecl : command

@[command_elab showDecl] meta def elabShowDecl : CommandElab := fun stx =>
  logInfo (shape stx[1])

/-- `#try_cdecl "d"`: what `#show_cdecl d` shows, or the parse error, with the syntax active here. -/
syntax (name := tryDecl) "#try_cdecl " str : command

@[command_elab tryDecl] meta def elabTryDecl : CommandElab := fun stx => do
  match Parser.runParserCategory (← getEnv) `cdecl stx[1].isStrLit?.get! with
  | .ok d => logInfo (shape d)
  | .error e => logInfo m!"error: {e}"

/-- Comparisons and calls, as in `cexpr`, without its model calls. -/
declare_syntax_cat sexpr
syntax:max (name := sVar) ident : sexpr
syntax:max (name := sNum) num : sexpr
syntax:max (name := sParen) "(" sexpr ")" : sexpr
syntax:max (name := sCall) ident "(" sexpr,* ")" : sexpr
syntax:55 (name := sLt) sexpr:55 " < " sexpr:56 : sexpr
syntax:55 (name := sGt) sexpr:55 " > " sexpr:56 : sexpr

/-- `#show_sexpr e`: the tree of `e`, by its kinds. -/
syntax (name := showExpr) "#show_sexpr " sexpr : command

@[command_elab showExpr] meta def elabShowExpr : CommandElab := fun stx =>
  logInfo (shape stx[1])

end CStyleTest.Scoped

namespace CStyle.Ext.Spike

open Lean

/-- `spec_only uint32_t f();`, a declaration with a leading keyword. In `cdecl`, whose leading
identifiers may also be keywords (`behavior := both`), the `syntax` command makes a leading word
a non-reserved symbol: it is never a token, so it never takes the name from C code. -/
scoped syntax (name := dSpecOnly) "spec_only" ctype ident "(" ")" ";" : cdecl

/-- `uint32_t f() refines g;`: a keyword after the first token is a token, reserved where this
extension is open. -/
scoped syntax (name := dRefines) ctype ident "(" ")" "refines" ident ";" : cdecl

/-- `f<m>(x)`: a call with model arguments, above comparisons, as `cexpr`'s. -/
scoped syntax:max (name := sModelCall) atomic(ident "<" sexpr:56,+ ">" "(") sexpr,* ")" : sexpr

/-- `uint32_t f() refines g;` as a command, which `cdeclCmd` would otherwise translate. -/
scoped syntax (name := cRefines) "spike_refines% " cdecl : command

scoped macro_rules
  | `(command| spike_refines% $_:ctype $f:ident ( ) refines $g:ident ;) =>
    `(def $(mkIdentFrom f (f.getId ++ `refines)) : Name := $(quote g.getId))

/-- `twice! e`: `e + e`, by an elaborator. -/
scoped syntax (name := twice) "twice! " term:max : term

@[term_elab twice] meta def elabTwice : Lean.Elab.Term.TermElab := fun stx expected? => do
  Lean.Elab.Term.elabTerm (← `($(⟨stx[1]⟩) + $(⟨stx[1]⟩))) expected?

end CStyle.Ext.Spike

-- An extension with only syntax and macros: its namespace exists to be opened, as a `syntax`
-- declares its parser in it.
namespace CStyle.Ext.SyntaxOnly
scoped syntax "only_syntax%" : term
scoped macro_rules | `(only_syntax%) => `(7)
end CStyle.Ext.SyntaxOnly

-- In the module declaring it, too, the extension is closed after its namespace.
/-- info: error: <input>:1:13: expected ';' or '{' -/
#guard_msgs in #try_cdecl "uint32_t f() refines g;"
