module

public import CStyle

/-! Pointer types for `CStyleTest.Imports`, which imports this module beside others that declare
their own: a handle type, a struct holding a pointer to itself and a struct holding a handle. -/

typedef struct b_core b_core;

typedef struct b_node {
  int32_t value;
  struct b_node *next;
} b_node;

typedef struct {
  b_core *core;
  uint32_t ticket;
} b_lease;
