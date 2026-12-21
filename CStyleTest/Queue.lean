module

public import CStyle
public import CStyleTest.Ticket

/-! An API with a spec and no implementation yet, whose prototypes use types of another API, the
ticket dispenser: its header includes the ticket dispenser's for `tk_status`, and declares
`tk_dispenser`, the ticket dispenser's model, which that header does not. Its C file has no
functions. -/

open CStyle.Ext.Api

-- The model: the tickets called so far.
typedef struct {
  uint32_t called;
} qu_board;

-- Calls the next ticket, `*ticket`, unless no ticket `d` has handed out is left to call.
export tk_status qu_call<qu_board *b>(const tk_dispenser *d, uint32_t *ticket) {
  if (b->called >= d->taken) return TK_EMPTY;
  b->called += 1;
  *ticket = b->called;
  return TK_OK;
}
