module

public import CStyleTest.HeaderOwners.Types

/-! An API whose header declares `ho_point`, of a module without exports, and not its model
`ho_model`, which no prototype uses: for `CStyleTest.HeaderOwners`. -/

open CStyle.Ext.Api

typedef int32_t ho_status;

const ho_status HO_OK = 0;

typedef struct {
  uint32_t n;
} ho_model;

export ho_status ho_move<ho_model *m>(ho_point *p) {
  m->n += 1;
  p->x += 1;
  return HO_OK;
}
