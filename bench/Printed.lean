module

public meta import Lean.Elab.Term
public import CStyle
public meta import CStyle

/-!
`printed_or_refusal% f` is the C of `c_source% [f]` or, where the printer refuses `f`, an `#error`
with its reason: a refusal is a result to tabulate (`bench/printing.md`, from `c_source_info%`),
not a failed build. Any other error of the printer is one.
-/

public section

open Lean Elab Term CStyle.Ext.Api

syntax (name := printedOrRefusal) "printed_or_refusal%" ident : term

@[term_elab printedOrRefusal] meta def elabPrintedOrRefusal : TermElab := fun stx _ => do
  try
    withoutErrToSorry <| elabTerm (← `(c_source% [$(⟨stx[1]⟩):ident])) none
  catch e =>
    if (CStyle.Print.refusalOf? e).isNone then throw e
    let msg := (← e.toMessageData.toString).replace "\n" " "
    let quoted := (msg.replace "\\" "\\\\").replace "\"" "\\\""
    return mkStrLit s!"#error \"{quoted}\"\n"

end
