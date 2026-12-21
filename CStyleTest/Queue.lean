module

public import CStyle
public import CStyleTest.Ticket

/-! An API with a spec and no implementation yet, whose prototypes use a type of another API, the
ticket dispenser's `tk_status`: its header includes the ticket dispenser's, and its C file has no
functions. -/

open CStyle.Ext.Api

-- The model: the tickets called so far.
typedef struct {
  uint32_t called;
} qu_board;

-- Calls the next ticket, `*ticket`, unless no ticket below `taken` is left to call.
export tk_status qu_call<qu_board *b>(uint32_t taken, uint32_t *ticket) {
  if (b->called >= taken) return TK_EMPTY;
  b->called += 1;
  *ticket = b->called;
  return TK_OK;
}
