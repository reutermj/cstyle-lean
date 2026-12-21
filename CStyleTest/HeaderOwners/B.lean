module

public import CStyleTest.HeaderOwners.Types

/-! An API that, like `CStyleTest.HeaderOwners.A` and without importing it, declares `ho_point`
of a module without exports in its header: for `CStyleTest.HeaderOwners.C`. -/

open CStyle.Ext.Api

typedef int32_t hb_status;

export hb_status hb_get(ho_point *p) {
  return (hb_status)p->y;
}
