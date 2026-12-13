// C calling the ticket dispenser through the header `cstyle_api` generates. Its status codes,
// constants in Lean, are not in the header: TK_OK is 0 and TK_EMPTY 1.
#include "CStyleTest/TicketApi/ticket_api.h"

// The first failed check's number, or 0.
uint32_t run_ticket_ffi(uint32_t unused) {
  (void)unused;
  if (tk_taken() != 0) return 1;
  uint32_t t = 0;
  for (uint32_t i = 1; i <= 100; i++) {
    if (tk_take(&t) != 0 || t != i) return 2;
  }
  if (tk_taken() != 100) return 3;
  // None left: `*ticket` is left as it was.
  if (tk_take(&t) != 1 || t != 100) return 4;
  return 0;
}
