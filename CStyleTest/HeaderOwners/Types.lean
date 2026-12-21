module

public import CStyle

/-! A module of types without exports, for `CStyleTest.HeaderOwners`. -/

open CStyle.Ext.Api

typedef struct {
  int32_t x;
  int32_t y;
} ho_point;
