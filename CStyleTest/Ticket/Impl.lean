module

public import CStyle
public import CStyleTest.Ticket

/-! The ticket dispenser's implementation, which C calls, proved equivalent to the spec in the same
module. It keeps the next ticket rather than the number taken. -/

open CStyle.Ext.Api

static uint32_t next = 1;

implements tk_status tk_take(uint32_t *ticket) {
  if (next > 100) return TK_EMPTY;
  *ticket = next;
  next += 1;
  return TK_OK;
}

implements uint32_t tk_taken(void) {
  return next - 1;
}

-- What its state means in the spec's model.
tk_dispenser abs(void) {
  tk_dispenser d = {.taken = next - 1};
  return d;
}

-- The next ticket is one past those taken, at most 100 of them.
bool inv(void) {
  return next >= 1 && next <= 101;
}

refines initially tk_new with abs, inv by
  decide

refines tk_take with abs, inv by
  simp [inv] at hinv
  obtain ⟨h1, h2⟩ := hinv
  have e : (100 ≤ next - 1) ↔ 100 < next := by
    rw [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ h1]
    simp
    omega
  simp [tk_take, tk_take.impl, abs, inv, e]
  by_cases h : 100 < next <;> simp [h, h1, h2]
  refine ⟨tk_dispenser.ext_iff.mpr (by simp), ?_, ?_⟩ <;>
    simp only [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, UInt32.toNat_add] at * <;>
    simp at * <;> omega

refines tk_taken with abs, inv by
  simp [tk_taken, tk_taken.impl, abs]
