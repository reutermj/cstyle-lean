module

public import CStyleTest.Counters

/-! Half of `CStyleTest.Counters`' implementation. -/

open CStyle.Ext.Api

static uint32_t count;

implements uint32_t ct_next_a(void) {
  count += 1;
  return count;
}
