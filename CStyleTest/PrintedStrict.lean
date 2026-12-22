module

public import CStyle.Checked
meta import CStyle

/-! Strict printing: where `c_source%` would add a test or a value for what the core defines and
C does not, it refuses the function instead, naming what C needs there. The source shows it with a
test, with an `assert` its callers meet, or by calling a function of `CStyle.Checked`, and the
printed C has no guards. -/

open CStyle.Ext.Api
set_option linter.unusedVariables false
set_option printed.strict true

static uint32_t table[8];

/-! Each guard the printer adds, refused. -/

uint32_t elem(uint32_t i) { return table[i]; }
/--
error: cannot print `elem` as C: `table [ i ]`: needs `i < 8u`, which the printer cannot show: test it first, or call a function of `CStyle.Checked`
-/
#guard_msgs in
example := c_source% [elem]

void put(uint32_t i, uint32_t v) { table[i] = v; }
/--
error: cannot print `put` as C: `table [ i ]`: needs `i < 8u`, which the printer cannot show: test it first, or call a function of `CStyle.Checked`
-/
#guard_msgs in
example := c_source% [put]

-- A negative index is 0 in the core.
uint32_t at_signed(int32_t i) { return i < 8 ? table[i] : 0; }
/--
error: cannot print `at_signed` as C: `table [ i ]`: needs `i >= 0`, which the printer cannot show: test it first, or call a function of `CStyle.Checked`
-/
#guard_msgs in
example := c_source% [at_signed]

uint32_t ratio(uint32_t a, uint32_t b) { return a / b; }
/--
error: cannot print `ratio` as C: `a / b`: needs `b != 0u`, which the printer cannot show: test it first, or call a function of `CStyle.Checked`
-/
#guard_msgs in
example := c_source% [ratio]

uint32_t left(uint32_t a, uint32_t b) { return a % b; }
/--
error: cannot print `left` as C: `a % b`: needs `b != 0u`, which the printer cannot show: test it first, or call a function of `CStyle.Checked`
-/
#guard_msgs in
example := c_source% [left]

-- The least `int32_t` divided by -1 overflows.
int32_t quot(int32_t a, int32_t b) { return b < 0 ? a / b : 0; }
/--
error: cannot print `quot` as C: `a / b`: needs `b != -1 || a != (-2147483647 - 1)`, which the printer cannot show: test it first, or call a function of `CStyle.Checked`
-/
#guard_msgs in
example := c_source% [quot]

uint32_t shift(uint32_t a, uint32_t n) { return a << n; }
/--
error: cannot print `shift` as C: `a << n`: needs `n < 32`, which the printer cannot show: test it first, or call a function of `CStyle.Checked`
-/
#guard_msgs in
example := c_source% [shift]

int32_t shift_signed(int32_t a, int32_t n) { return a >> n; }
/--
error: cannot print `shift_signed` as C: `a >> n`: needs `n >= 0 && n < 32`, which the printer cannot show: test it first, or call a function of `CStyle.Checked`
-/
#guard_msgs in
example := c_source% [shift_signed]

uint32_t shift_wide(uint32_t a) { return a << 33; }
/--
error: cannot print `shift_wide` as C: `a << 33`: needs `33 < 32`, which the printer cannot show: test it first, or call a function of `CStyle.Checked`
-/
#guard_msgs in
example := c_source% [shift_wide]

uint32_t later(uint32_t a) {
  uint32_t x;
  x = a;
  return x;
}
/--
error: cannot print `later` as C: `x`: needs a value where it is declared: C leaves the variable indeterminate, and the core reads 0
-/
#guard_msgs in
example := c_source% [later]

uint32_t first_of(void) {
  uint32_t xs[4];
  xs[0] = 1;
  return xs[0];
}
/--
error: cannot print `first_of` as C: `xs [ 4 ]`: needs a value where it is declared: C leaves the variable indeterminate, and the core reads 0
-/
#guard_msgs in
example := c_source% [first_of]

-- An array parameter's length is the caller's, which the source cannot name yet: only a constant
-- index, a mask or a `strnlen` bound shows one below it.
uint32_t nth(const uint32_t xs[], uint32_t i) { return xs[i]; }
uint32_t nth_of(uint32_t i) { uint32_t xs[2] = {1, 2}; return nth(xs, i); }
/--
error: cannot print `nth` as C: `xs [ i ]`: needs `i < xs_len`, which the printer cannot show: test it first, or call a function of `CStyle.Checked`
-/
#guard_msgs in
example := c_source% [nth_of]

/-! Each shown in the source, which then prints as written. -/

uint32_t at_tested(uint32_t i) { return i < 8 ? table[i] : 0; }
uint32_t at_masked(uint32_t i) { return table[i & 7]; }
uint32_t ratio_tested(uint32_t a, uint32_t b) { return b == 0 ? 0 : a / b; }
uint32_t ratio_checked(uint32_t a, uint32_t b) { return div_or_zero_u32(a, b); }
int32_t quot_checked(int32_t a, int32_t b) { return div_or_zero_i32(a, b); }
uint32_t shift_checked(uint32_t a, uint32_t n) { return shl_mod_u32(a, n); }
uint32_t given(uint32_t a) { uint32_t x = 0; x = a; return x; }

-- An `assert` is the callers' to meet: `entry`'s argument is below 8.
uint32_t at_assumed(uint32_t i) {
  assert(i < 8);
  return table[i];
}
uint32_t entry(uint32_t i) { return at_assumed(i & 7); }

/--
info: {"entries":[{"name":"at_tested","printed":true},{"name":"at_masked","printed":true},{"name":"ratio_tested","printed":true},{"name":"ratio_checked","printed":true},{"name":"quot_checked","printed":true},{"name":"shift_checked","printed":true},{"name":"given","printed":true},{"name":"entry","printed":true}],"externs":[],"functions":[{"name":"at_tested","static":false},{"name":"at_masked","static":false},{"name":"ratio_tested","static":false},{"name":"div_or_zero_u32","static":true},{"name":"ratio_checked","static":false},{"name":"div_or_zero_i32","static":true},{"name":"quot_checked","static":false},{"name":"shl_mod_u32","static":true},{"name":"shift_checked","static":false},{"name":"given","static":false},{"name":"at_assumed","static":true},{"name":"entry","static":false}],"guards":[],"printed":true}
-/
#guard_msgs in
#eval IO.print (c_source_info% [at_tested, at_masked, ratio_tested, ratio_checked, quot_checked,
  shift_checked, given, entry])
