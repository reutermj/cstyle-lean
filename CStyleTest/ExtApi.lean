module

public import CStyle
meta import CStyle

/-! The API pattern exists where `CStyle.Ext.Api` is open: there `f<m>(x)` is a call passing a
model argument; elsewhere `a < b > (c)` is two comparisons, as in C. -/

-- Before the open: comparisons.
bool cmp_before(uint32_t a, uint32_t b, bool c) {
  return a < b > (c);
}
#guard cmp_before 1 2 false = true
#guard cmp_before 2 1 false = false
#guard c!(1 < 2 > (false)) = true

section
open CStyle.Ext.Api

uint32_t twice<uint32_t *m>(uint32_t x) {
  return *m * x;
}

uint32_t call_open(uint32_t m, uint32_t x) {
  return twice<&m>(x);
}
#guard call_open 2 5 = 10

-- Without `(` after `>`, still comparisons.
bool cmp_open(uint32_t a, uint32_t b, bool c) {
  return a < b > c;
}
#guard cmp_open 1 2 false = true

-- With it, a call, which `a`, without model parameters, cannot take.
/--
error: `a` has no model parameters, so `a<...>(...)` cannot call it; C's comparisons `a < b > (c)` need parentheses: `(a < b) > (c)`
-/
#guard_msgs in
bool cmp_as_call(uint32_t a, uint32_t b, bool c) {
  return a < b > (c);
}
end

-- After the section: comparisons again.
bool cmp_after(uint32_t a, uint32_t b, bool c) {
  return a < b > (c);
}
#guard cmp_after 1 2 false = true
#guard c!(1 < 2 > (false)) = true

-- `open ... in` opens it for one command.
open CStyle.Ext.Api in
uint32_t call_in(uint32_t m) {
  return twice<&m>(3);
}
#guard call_in 4 = 12

bool cmp_last(uint32_t a, uint32_t b, bool c) {
  return a < b > (c);
}
#guard cmp_last 1 2 false = true
