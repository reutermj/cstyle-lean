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

-- An export with an implementation, in `CStyleTest.CheckFails.Impl`, but no `refines`.
export uint32_t ck_version(void) {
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

-- Theorems of the names that `#property` and `#witness` give, which say something else.
bool prop_is_three(uint32_t x) {
  return x == 3;
}
public theorem prop_is_three.holds : True := trivial
bool witness_is_false(void) {
  return false;
}
public theorem witness_is_false.holds : witness_is_false = false := rfl

-- And of the name that `refines` gives.
export uint32_t ck_size(void) {
  return 1;
}
theorem ck_size.refines : True := trivial

-- A proof by the compiler's evaluation, which the kernel does not check.
theorem version_one : ck_version = 1 := by
  native_decide

-- An axiom of its own.
axiom ck_small (s : ck_state) : ck_count s < 10
