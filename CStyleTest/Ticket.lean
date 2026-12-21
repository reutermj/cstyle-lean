module

public import CStyle

/-! An API (docs/writing-an-api.md), built and checked by the Bazel macro `cstyle_api`: a ticket
dispenser, which hands out tickets numbered from 1, at most 100. This module is its spec; its
properties and implementation are in `CStyleTest/Ticket/`. -/

open CStyle.Ext.Api

typedef int32_t tk_status;

const tk_status TK_OK = 0;
const tk_status TK_EMPTY = 1;

-- The model: how many tickets the dispenser has handed out.
typedef struct {
  uint32_t taken;
} tk_dispenser;

-- Hands out the next ticket in `*ticket`, or reports that all 100 are taken.
export tk_status tk_take<tk_dispenser *d>(uint32_t *ticket) {
  if (d->taken >= 100) return TK_EMPTY;
  d->taken += 1;
  *ticket = d->taken;
  return TK_OK;
}

-- How many tickets are taken.
export uint32_t tk_taken<const tk_dispenser *d>(void) {
  return d->taken;
}

-- A new dispenser.
tk_dispenser tk_new(void) {
  tk_dispenser d = {.taken = 0};
  return d;
}
