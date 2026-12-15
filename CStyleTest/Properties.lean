module

public import CStyle
public import CStyleTest.Models

/-! Properties: C functions returning `bool`, true when the property holds. `#property` states
that one holds for every value of its parameters, and `#witness` that one with no parameters
holds, proved by running it. -/

open CStyle.Ext.Api

-- An early `return true` is a precondition.
bool prop_halves(uint32_t x) {
  if (x % 2 != 0) return true;
  return x / 2 + x / 2 == x;
}

#property prop_halves by
  intro x
  have := x.toNat_lt
  simp only [prop_halves]
  split <;> simp_all [UInt32.toNat_inj.symm, UInt32.toNat_add, UInt32.toNat_div,
    UInt32.toNat_mod] <;> omega

/-- info: prop_halves.holds (x : uint32_t) : prop_halves x = true -/
#guard_msgs in
#check prop_halves.holds

/-! Witnesses: properties with no parameters, proved by running them. One that reaches the
property's last `return` shows its early returns leave something to prove. -/

-- Loops inside loops: `claims` claims four times in a loop.
bool witness_claims(void) {
  return claims(0) == 1102 && claims(1) == 11105;
}

#witness witness_claims

-- A `while` loop, and no loop at all.
bool witness_steps(void) {
  uint32_t n = 5;
  uint32_t steps = 0;
  while (n != 0) {
    n -= 1;
    steps += 1;
  }
  return steps == 5;
}

#witness witness_steps

bool witness_version(void) {
  return nh_version() == 3;
}

#witness witness_version

/-- info: 'witness_claims.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_claims.holds

/-! Errors -/

-- Taking the model as a model parameter, the property writes through it and returns it.
bool prop_by_model<nh_host *host>(uint32_t d) {
  nh_core *a = NULL;
  return nh_claim_core<host>(device(d), &a) == NH_OK || true;
}

/-- error: `prop_by_model` returns `host` as well as its `bool`, as it writes through it or passes it on, but a property returns a plain `bool`: take a model by value, `T x` rather than `<T *x>`, and pass its address to calls, `&x` -/
#guard_msgs in
#property prop_by_model by simp

uint32_t not_bool(uint32_t x) {
  return x;
}

/-- error: `not_bool` returns `uint32_t`, but a property returns `bool` -/
#guard_msgs in
#property not_bool by simp

/-- error: `prop_halves` takes parameters, but a witness takes none: `#property prop_halves` states that it holds for every value of them -/
#guard_msgs in
#witness prop_halves

bool witness_false(void) {
  return claims(0) == 1103;
}

/-- error: `witness_false` returns `false`, so it is no witness -/
#guard_msgs in
#witness witness_false

bool prop_false(uint32_t x) {
  return x == x + 1;
}

-- A proof that fails declares nothing.
#guard_msgs (drop error) in
#property prop_false by
  intro x
  simp

/-- error: Unknown constant `prop_false.holds` -/
#guard_msgs in
#check prop_false.holds
