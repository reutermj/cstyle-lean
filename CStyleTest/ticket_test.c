// C calling the ticket dispenser through the header `cstyle_api` generates, linked with its
// implementation printed as C: no Lean.
#include "CStyleTest/Ticket.h"

int main(void) {
  if (tk_taken() != 0) return 1;
  uint32_t t = 0;
  for (uint32_t i = 1; i <= 100; i++) {
    if (tk_take(&t) != TK_OK || t != i) return 2;
  }
  if (tk_taken() != 100) return 3;
  // None left: `*ticket` is left as it was.
  if (tk_take(&t) != TK_EMPTY || t != 100) return 4;
  return 0;
}
