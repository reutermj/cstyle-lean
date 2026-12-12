module

public import CStyle

/-! Pointer types for `CStyleTest.Imports`, which imports this module beside others that declare
their own: a handle type, a struct holding a pointer to itself and a struct holding a handle. -/

typedef struct a_core a_core;

typedef struct a_node {
  int32_t value;
  struct a_node *next;
} a_node;

typedef struct {
  a_core *core;
  uint32_t ticket;
} a_lease;
