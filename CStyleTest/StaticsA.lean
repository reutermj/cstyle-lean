module

public import CStyle

/-! A module keeping state in a static variable, for `CStyleTest.Statics`, which imports it and
cannot call the function that uses it. -/

open CStyle.Ext.Api

static uint32_t ticks;

export uint32_t tick(void) {
  ticks += 1;
  return ticks;
}
