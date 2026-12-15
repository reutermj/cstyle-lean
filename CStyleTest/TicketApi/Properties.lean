module

public import CStyle
public import CStyleTest.TicketApi.Spec

/-! Part 2 of the ticket dispenser: what the API promises. Part 3, proof helpers, is the proofs
below: they need no lemmas of their own. -/

open CStyle.Ext.Api

-- Two tickets taken one after the other differ.
bool prop_tickets_differ(tk_dispenser d) {
  uint32_t a = 0;
  uint32_t b = 0;
  if (tk_take<&d>(&a) != TK_OK) return true;
  if (tk_take<&d>(&b) != TK_OK) return true;
  return a != b;
}

#property prop_tickets_differ by
  intro d
  simp only [prop_tickets_differ, tk_take]
  by_cases h1 : 100 ≤ d.taken <;> by_cases h2 : 100 ≤ d.taken + 1 <;> simp [*, TK_OK, TK_EMPTY]

-- A new dispenser hands out two tickets.
bool witness_two_tickets(void) {
  tk_dispenser d = tk_new();
  uint32_t a = 0;
  uint32_t b = 0;
  if (tk_take<&d>(&a) != TK_OK) return false;
  if (tk_take<&d>(&b) != TK_OK) return false;
  return a != b;
}

#witness witness_two_tickets
