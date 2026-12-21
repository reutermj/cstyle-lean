module

public import CStyleTest.HeaderOwners.A
public import CStyleTest.HeaderOwners.B

/-! An API whose header includes the headers of `CStyleTest.HeaderOwners.A` and
`CStyleTest.HeaderOwners.B`, which both declare `ho_point`: its header test compiles them in one
file. -/

open CStyle.Ext.Api

export int32_t hc_both(ho_status a, hb_status b, ho_point *p) {
  return a + b + p->x;
}
