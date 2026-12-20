module

public import CStyle
meta import CStyle
public import CStyleTest.HeaderConstsApi

/-! A file including the header may not use a constant of its own named like one of the header's. -/

open CStyle.Ext.Api

const hc_status HC_FAIL = 7;

implements hc_status hc_run(uint32_t x) {
  return x == 0 ? 0 : HC_FAIL;
}

/--
error: cannot print as C: two constants are named `HC_FAIL`, one in the header: rename one
-/
#guard_msgs in
example := c_source% CStyleTest.HeaderConstsClash "hc.h"
