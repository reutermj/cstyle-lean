module

import CStyleTest.TicketApi.Implementation

/-! C calling the ticket dispenser's implementation through its header, `ticket_api.h`. -/

@[extern "run_ticket_ffi"] opaque runTicketFfi : UInt32 → BaseIO UInt32

public def main : IO UInt32 := do
  let failed ← runTicketFfi 0
  if failed != 0 then IO.eprintln s!"check {failed} in ticket_ffi.c failed"
  return failed
