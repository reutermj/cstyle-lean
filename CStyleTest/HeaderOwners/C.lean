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

open HoNs in
-- Types of a module without exports whose guards must differ: their C names do.
export int32_t hc_pairs(ho_pair *a, HoNs_ho_pair *b, struct ho_tagged *t) {
  return a->a + t->c + (int32_t)b->b;
}
