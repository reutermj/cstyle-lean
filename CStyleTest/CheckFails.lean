module

public import CStyle

/-! An API that fails each of `#check_api`'s checks, for `CStyleTest.Check`. -/

open CStyle.Ext.Api

typedef struct {
  uint32_t n;
} ck_state;

export uint32_t ck_count<const ck_state *s>(void) {
  return s->n;
}

-- An export with an implementation, but no `refines`.
export uint32_t ck_version(void) {
  return 1;
}

implements uint32_t ck_version(void) {
  return 1;
}

-- A property without `#property`.
bool prop_count_small(ck_state s) {
  return ck_count<&s>() < 10;
}

-- A witness without `#witness`.
bool witness_count(void) {
  ck_state s = {.n = 1};
  return ck_count<&s>() == 1;
}

-- A proof by the compiler's evaluation, which the kernel does not check.
theorem version_one : ck_version = 1 := by
  native_decide

-- An axiom of its own.
axiom ck_small (s : ck_state) : ck_count s < 10
