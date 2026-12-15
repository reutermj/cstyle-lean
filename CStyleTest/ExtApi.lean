module

public import CStyle
meta import CStyle

/-! The API pattern exists where `CStyle.Ext.Api` is open: there `f<m>(x)` is a call passing a
model argument; elsewhere `a < b > (c)` is two comparisons, as in C. -/

-- For `c!(...)`, which is Lean interop's: the two extensions open independently.
open CStyle.Ext.Lean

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

/-! Where the extension is not open, a call of a function with model parameters says it needs it. -/

/--
error: `twice` has model parameters, and a call passing model arguments, `f<...>(...)`, is the API pattern's, which needs `open CStyle.Ext.Api`
-/
#guard_msgs in
uint32_t closed_call(uint32_t m, uint32_t x) {
  return twice<m>(x);
}

/--
error: `twice` has model parameters, and a call passing model arguments, `f<...>(...)`, is the API pattern's, which needs `open CStyle.Ext.Api`
-/
#guard_msgs in
uint32_t closed_call_addr(uint32_t m, uint32_t x) {
  return twice<&m>(x);
}

/--
error: a call passing model arguments, `f<...>(...)`, is the API pattern's, which needs `open CStyle.Ext.Api`
-/
#guard_msgs in
uint32_t closed_call_two(uint32_t m, uint32_t x) {
  return twice<&m>(x, x);
}

/--
error: `twice` takes 1 model argument first: a call passing model arguments, `f<...>(...)`, is the API pattern's, which needs `open CStyle.Ext.Api`
-/
#guard_msgs in
uint32_t closed_plain_call(uint32_t x) {
  return twice(x);
}

-- A comparison whose right operand is a comma-free `( )` is still C's, in a call's arguments too.
bool both(bool p, bool q) {
  return p && q;
}
bool cmp_args(uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
  return both(a < b, c > (d));
}
#guard cmp_args 1 2 4 3 = true

/-! Opening the extension adds no names: C functions named after its rules stay
unambiguous, in proofs and in its own commands. -/

section
open CStyle.Ext.Api

bool property(uint32_t x) {
  return x == x;
}
bool witness(void) {
  return property(3);
}
bool checkApi(void) {
  return true;
}

example : property 2 = true := by simp [property]
example : witness = true := by unfold witness property; simp
#property property by intro x; simp [property]
#witness witness
#guard checkApi
end

/-- The names opening `CStyle.Ext.Api` adds: the first component of each name under it. -/
meta def extApiNames (env : Lean.Environment) : List String :=
  (env.constants.toList.filterMap fun (n, _) =>
      if (`CStyle.Ext.Api).isPrefixOf n && n != `CStyle.Ext.Api then
        (n.componentsRev.reverse.drop 3).head?.map toString
      else none).eraseDups

#eval show Lean.CoreM Unit from do
  unless (extApiNames (← Lean.getEnv)).isEmpty do
    throwError "opening `CStyle.Ext.Api` adds {extApiNames (← Lean.getEnv)}"
