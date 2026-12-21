module

public import CStyle

/-! An API implemented in two modules, for `CStyleTest.PrintedModules`. -/

open CStyle.Ext.Api

typedef struct {
  uint32_t a;
  uint32_t b;
} ct_state;

export uint32_t ct_next_a<ct_state *s>(void) {
  s->a += 1;
  return s->a;
}

export uint32_t ct_next_b<ct_state *s>(void) {
  s->b += 2;
  return s->b;
}
