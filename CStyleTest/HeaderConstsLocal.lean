module

public import CStyle
meta import CStyle
public import CStyleTest.HeaderConstsApi

/-! A file including the header has its constants as macros: a local of the same name is refused,
though the file uses no constant. -/

open CStyle.Ext.Api

implements hc_status hc_run(uint32_t x) {
  int32_t HC_FAIL = (int32_t)(x & 1);
  return HC_FAIL;
}

/--
error: cannot print as C: the constant `HC_FAIL` is a macro in C, and a variable or function has the same name: rename one
-/
#guard_msgs in
example := c_source% CStyleTest.HeaderConstsLocal "hc.h"
