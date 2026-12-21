module

public import CStyle

/-! What the printer (`c_source%`) leaves to the elaborator. The printer translates only functions
that elaborated, so it does not check these again: each is a function the elaborator rejects. The
list is in docs/printing-c.md, "What the elaborator checks". -/

open CStyle.Ext.Api

set_option linter.unusedVariables false

typedef struct dev dev;
struct pt { uint32_t x; uint32_t y; };
union un { uint32_t a; uint16_t b; };
struct pk { uint32_t x; uint32_t k[3]; };
static uint32_t s;
uint32_t bump(void) { s += 1; return s; }
uint32_t inc(uint32_t *p) { *p += 1; return *p; }
uint32_t inc16(uint16_t *p) { *p += 1; return 0; }
uint32_t add_to(uint32_t *p, uint32_t *q) { *p += *q; return *p; }
uint32_t take(uint32_t a[]) { a[0] = 1; return 0; }
uint32_t clear(uint32_t a[]) { a[0] = 0; return 0; }
uint32_t two(uint32_t a, uint32_t b) { return a; }
void nothing(void) { }

/-! Operand types -/

/--
error: failed to synthesize instance of type class
  HAdd dev.«*» Nat uint32_t
-/
#guard_msgs (substring := true) in
uint32_t arith_ptr(dev *d) { return d + 1; }

/--
error: failed to synthesize instance of type class
  HAdd pt Nat uint32_t
-/
#guard_msgs (substring := true) in
uint32_t arith_struct(struct pt p) { return p + 1; }

/--
error: failed to synthesize instance of type class
  HAdd Bool uint32_t
-/
#guard_msgs (substring := true) in
uint32_t arith_bool(bool b, uint32_t x) { return b + x; }

/--
error: failed to synthesize instance of type class
  Neg pt
-/
#guard_msgs (substring := true) in
uint32_t neg_struct(struct pt p) { return -p; }

/--
error: failed to synthesize instance of type class
  Neg Bool
-/
#guard_msgs (substring := true) in
uint32_t neg_bool(bool b) { return -b; }

/--
error: Application type mismatch: The argument
  d
-/
#guard_msgs (substring := true) in
uint32_t compl_handle(dev *d) { return ~d; }

/--
error: Type mismatch
  x
-/
#guard_msgs (substring := true) in
bool bool_eq_number(bool b, uint32_t x) { return b == x; }

/--
error: failed to synthesize instance of type class
  CStyle.CCond pt
-/
#guard_msgs (substring := true) in
uint32_t struct_condition(struct pt p) { if (p) return 1; return 0; }

/--
error: failed to synthesize instance of type class
  CStyle.CIndex Bool
-/
#guard_msgs (substring := true) in
uint32_t bool_index(bool b) { uint32_t a[2] = {0}; return a[b]; }

/--
error: failed to synthesize instance of type class
  CStyle.CIndex pt
-/
#guard_msgs (substring := true) in
uint32_t struct_index(struct pt p) { uint32_t a[2] = {0}; return a[p]; }

/--
error: failed to synthesize instance of type class
  CStyle.CCast pt uint32_t
-/
#guard_msgs (substring := true) in
uint32_t cast_struct(struct pt p) { return (uint32_t)p; }

/--
error: Application type mismatch: The argument
  p
-/
#guard_msgs (substring := true) in
uint32_t arms_struct(uint32_t c, struct pt p) { return c ? p : 1; }

/--
error: Application type mismatch: The argument
  true
-/
#guard_msgs (substring := true) in
uint32_t arms_bool(uint32_t c) { return c ? 1 : true; }

/-! Declarations and stores -/

/--
error: failed to synthesize instance of type class
  OfNat pt 3
-/
#guard_msgs (substring := true) in
uint32_t store_struct(void) { struct pt p = 3; return p.x; }

/--
error: Type mismatch
  p
-/
#guard_msgs (substring := true) in
uint32_t store_scalar(struct pt p) { uint32_t x = p; return x; }

/--
error: Invalid field `modify_toBitVec`: The environment does not contain `UInt32.modify_toBitVec`, so it is not possible to project the field `modify_toBitVec` from an expression
  default
-/
#guard_msgs (substring := true) in
uint32_t brace_scalar(void) { uint32_t x = {1}; return x; }

/--
error: a nested initializer needs its member's type, expected type contains metavariables

-/
#guard_msgs (substring := true) in
uint32_t compound_scalar(void) { uint32_t x = (uint32_t){1}; return x; }

/--
error: an array's initializer lists its elements
-/
#guard_msgs (substring := true) in
uint32_t designated_array(void) { uint32_t a[2] = {.x = 1}; return a[0]; }

/--
error: too many initializers: `pt` has 2 members
-/
#guard_msgs (substring := true) in
uint32_t too_many_values(void) { struct pt p = {1, 2, 3}; return p.x; }

/--
error: a pointer to a pointer is supported only as a parameter
-/
#guard_msgs (substring := true) in
uint32_t pointer_to_pointer(void) { dev **d = NULL; return 0; }

/-! Names and objects -/

/--
error: Unknown identifier `nosuch_t`
-/
#guard_msgs (substring := true) in
uint32_t unknown_type(void) { nosuch_t x; return 0; }

/--
error: `uint32_t` is not a struct or union: it has no member `toUInt64`
-/
#guard_msgs (substring := true) in
uint64_t dot_scalar(uint32_t x) { return x.toUInt64; }

/--
error: an array has no members: `size` is not one
-/
#guard_msgs (substring := true) in
uint32_t dot_array(void) { uint32_t a[3] = {0}; return a.size.toUInt32; }

/--
error: Variable `x` cannot be mutated. Only variables declared using `let mut` can be mutated.
-/
#guard_msgs (substring := true) in
uint32_t assign_const(void) { const uint32_t x = 1; x = 2; return x; }

/--
error: Variable `a` cannot be mutated. Only variables declared using `let mut` can be mutated.
-/
#guard_msgs (substring := true) in
uint32_t assign_const_elem(void) { const uint32_t a[2] = {1, 2}; a[0] = 3; return 0; }

/--
error: expression is not assignable
-/
#guard_msgs (substring := true) in
uint32_t assign_value(uint32_t x) { (x + 1) = 2; return x; }

/-! Arguments -/

/--
error: Type mismatch
  two 1
-/
#guard_msgs (substring := true) in
uint32_t arg_count(void) { return two(1); }

/--
error: failed to synthesize instance of type class
  CArray (Array uint16_t) uint32_t
-/
#guard_msgs (substring := true) in
uint32_t arg_array_type(void) { uint16_t a[2] = {0}; return take(a); }

/--
error: Variable `a` cannot be mutated. Only variables declared using `let mut` can be mutated.
-/
#guard_msgs (substring := true) in
uint32_t arg_const_array(void) { const uint32_t a[2] = {1, 2}; return take(a); }

/--
error: Type mismatch
-/
#guard_msgs (substring := true) in
uint32_t arg_address_type(void) { uint16_t x = 0; return inc(&x); }

/--
error: Type mismatch
-/
#guard_msgs (substring := true) in
uint32_t arg_array_address(void) { uint32_t a[2] = {0}; return inc(&a); }

/--
error: Type mismatch
  p
-/
#guard_msgs (substring := true) in
uint32_t arg_pointer_type(uint16_t *p) { return inc(p); }

/--
error: `inc` writes through its parameter `p`, so the argument for it must be an array or pointer variable, a member or element of one, or an address, `&x`, for the write to go back to
-/
#guard_msgs (substring := true) in
uint32_t arg_not_pointer(uint32_t x) { return inc(x); }

/-! Order of evaluation -/

/--
error: `bump` writes the static variable `s`, so a call of it cannot be in an arm of `?:`: make the call in an `if` statement
-/
#guard_msgs (substring := true) in
uint32_t call_in_arm(uint32_t c) { return c ? bump() : 0; }

/--
error: `s` is read beside the call of `bump`, which writes the static variable `s`: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs (substring := true) in
uint32_t read_static(void) { return s + bump(); }

/--
error: `*p` is read beside the call of `inc`, which writes through `p`: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs (substring := true) in
uint32_t read_through_pointer(uint32_t *p) { return *p + inc(p); }

/--
error: `a[0]` is read beside the call of `clear`, which writes through `a`: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs (substring := true) in
uint32_t read_passed_array(void) { uint32_t a[2] = {1, 2}; return a[0] + clear(a); }

/--
error: `q.k[1]` is read beside the call of `clear`, which writes through `q.k`
-/
#guard_msgs (substring := true) in
uint32_t read_member_array(struct pk q) { return q.k[1] * 10 + clear(q.k); }

/--
error: `u.a` is read beside the call of `inc16`, which writes through `&u.b`, in the same union: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs (substring := true) in
uint32_t read_union(void) { union un u = {0}; return u.a + inc16(&u.b); }

/--
error: `q->k[1]` is read beside the call of `clear`, which writes through `q->k`
-/
#guard_msgs (substring := true) in
uint32_t read_member_array_index(struct pk *q) { uint32_t a[4] = {0}; a[q->k[1] & 3] = clear(q->k); return a[0]; }

/--
error: `j` is read beside the call of `inc`, which writes through `&j`: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs (substring := true) in
uint32_t read_target_index(void) { uint32_t a[4] = {0}; uint32_t j = 0; a[j] = inc(&j); return a[0]; }

/--
error: `&x` is passed to `add_to` twice, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
-/
#guard_msgs (substring := true) in
uint32_t overlapping_arguments(void) { uint32_t x = 0; return add_to(&x, &x); }

/-! Preconditions: only the `assert`s a function begins with, each of one condition calling
nothing. -/

/-- error: `assert` states a precondition: only the statements a function begins with can be one -/
#guard_msgs in
uint32_t late_assert(uint32_t i) {
  uint32_t j = i + 1;
  assert(j < 64);
  return j;
}

/-- error: a precondition cannot call a function -/
#guard_msgs in
uint32_t calling_assert(uint32_t i) {
  assert(bump() < 64);
  return i;
}

/-- error: `assert` takes one condition -/
#guard_msgs in
uint32_t two_conditions(uint32_t i) {
  assert(i < 64, i > 0);
  return i;
}
