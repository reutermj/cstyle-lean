module

public import CStyle
public import CStyleTest.ScopedExt
meta import CStyle

/-! Scoped syntax as the switch for an extension (`CStyleTest.ScopedExt`): its keywords and forms
exist only where its namespace is open. -/

open CStyleTest.Scoped

-- Not open: `refines` is a name, and `a < b > (c)` two comparisons.
uint32_t before_open(void) {
  uint32_t refines = 2;
  return refines + 1;
}
#guard before_open = 3

/-- info: sGt(sLt(a, b), c) -/
#guard_msgs in #show_sexpr a < b > (c)

/-- info: error: <input>:1:13: expected ';' or '{' -/
#guard_msgs in #try_cdecl "uint32_t f() refines g;"

section
open CStyle.Ext.Spike
open CStyle.Ext.SyntaxOnly

#guard only_syntax% = 7

/-- info: dRefines(tyName(uint32_t), f, g) -/
#guard_msgs in #show_cdecl uint32_t f() refines g;

/-- info: dSpecOnly(tyName(uint32_t), f) -/
#guard_msgs in #show_cdecl spec_only uint32_t f();

/-- info: sModelCall(f, b, c) -/
#guard_msgs in #show_sexpr f < b > (c)
-- Without `(` after `>`, still comparisons.
/-- info: sGt(sLt(a, b), c) -/
#guard_msgs in #show_sexpr a < b > c

spike_refines% uint32_t g() refines h;
#guard g.refines == `h

#guard twice! 21 = 42

-- Open, the leading `spec_only` is still a name; `refines`, a token, is not.
uint32_t while_open(void) {
  uint32_t spec_only = 5;
  return spec_only;
}
#guard while_open = 5

/-- info: error: <input>:1:28: expected '%=', '&=', '*=', '++', '+=', '-=', '/=', ';', '<<=', '=', '>>=', '^=',
'|=' or cname -/
#guard_msgs in #try_cdecl "uint32_t f(void) { uint32_t refines = 2; return refines; }"
end

-- Closed again.
uint32_t after_end(void) {
  uint32_t refines = 4;
  return refines;
}
#guard after_end = 4

/-- info: sGt(sLt(a, b), c) -/
#guard_msgs in #show_sexpr a < b > (c)

-- `open ... in` opens it for one command.
/-- info: dRefines(tyName(uint32_t), f, g) -/
#guard_msgs in open CStyle.Ext.Spike in #show_cdecl uint32_t f() refines g;

/-- info: error: <input>:1:13: expected ';' or '{' -/
#guard_msgs in #try_cdecl "uint32_t f() refines g;"

/-! `export` is Lean's keyword, a token wherever Lean is: no extension can take it back. A
variable may have its name (`cnameKw`); a function may not, as its name is an `ident`. -/

uint32_t uses_export(void) {
  uint32_t export = 6;
  return export;
}
#guard uses_export = 6

/-- info: error: <input>:1:9: expected identifier -/
#guard_msgs in #try_cdecl "uint32_t export(void) { return 1; }"
