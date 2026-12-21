module

public import CStyleTest.Counters

/-! The other half, whose static variable is named like `CStyleTest.Counters.A`'s. -/

open CStyle.Ext.Api

static uint32_t count;
static uint32_t step = 2;

implements uint32_t ct_next_b(void) {
  count += step;
  return count;
}
