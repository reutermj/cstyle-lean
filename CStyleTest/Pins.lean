module

public import CStyle
import all CStyleTest.PinFails

/-! `#pins`: that a function's properties leave no other function, and `#check_pins`: that what the
properties rely on is pinned. -/

open CStyle.Ext.Api

uint32_t clamp(uint32_t x) {
  if (x > 10) return 10;
  return x;
}

bool prop_clamp_keeps_small(uint32_t x) {
  if (x > 10) return true;
  return clamp(x) == x;
}

#property prop_clamp_keeps_small by
  intro x
  by_cases h : 10 < x <;> simp [prop_clamp_keeps_small, clamp, h]

bool prop_clamp_limits(uint32_t x) {
  return x <= 10 || clamp(x) == 10;
}

#property prop_clamp_limits by
  intro x
  by_cases h : 10 < x <;> simp_all [prop_clamp_limits, clamp]

#pins clamp from prop_clamp_keeps_small, prop_clamp_limits by
  intro g small limits x
  replace small := small x
  replace limits := limits x
  by_cases h : 10 < x
  · simpa [clamp, h, UInt32.not_le.mpr h] using limits
  · simpa [clamp, h] using small

/-- info: 'clamp.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clamp.pinned

/-! Properties that say too little: another function satisfies them, so the statement is false. -/

theorem small_is_not_enough : ∃ g : uint32_t → uint32_t, g ≠ clamp ∧
    ∀ x, (if x > 10 then true else g x == x) = true := by
  refine ⟨id, fun h => ?_, fun x => by simp⟩
  exact absurd (congrFun h 11) (by decide)

/-- error: the proof that `clamp` is pinned did not finish -/
#guard_msgs in
#pins clamp from prop_clamp_keeps_small by
  intro g small x
  sorry

/-! A property reaches the function through another, `clamp_twice`: `g` replaces it there too. -/

uint32_t clamp_twice(uint32_t x) {
  return clamp(clamp(x));
}

bool prop_twice(uint32_t x) {
  return clamp_twice(x) == (x > 10 ? 10 : x);
}

#property prop_twice by
  intro x
  by_cases h : 10 < x <;> simp [prop_twice, clamp_twice, clamp, h]

#guard_msgs (drop error) in
#pins clamp from prop_twice by
  intro g twice x
  guard_hyp twice : ∀ x, (g (g x) == if x > 10 then 10 else x) = true
  simp

/-! Pointers and arrays, and `when`: here, only for even numbers. -/

void put_twice(uint32_t *a, uint32_t *b, uint32_t x) {
  *a = x;
  *b = x / 2;
}

bool even(uint32_t _a, uint32_t _b, uint32_t x) {
  return x % 2 == 0;
}

bool prop_put_twice(uint32_t a, uint32_t b, uint32_t x) {
  if (x % 2 != 0) return true;
  put_twice(&a, &b, x);
  return a == x && b == x / 2;
}

#property prop_put_twice by
  intro a b x
  simp [prop_put_twice, put_twice]

#pins put_twice when even from prop_put_twice by
  intro g h a b x hx
  have h := h a b x
  have hx : x % 2 = 0 := by simpa [even] using hx
  simp [hx] at h
  exact Prod.ext rfl (Prod.ext h.1 h.2)

uint32_t first(const uint32_t xs[], uint32_t n) {
  return n == 0 ? 0 : xs[0];
}

bool prop_first(const uint32_t xs[], uint32_t n) {
  return first(xs, n) == (n == 0 ? 0 : xs[0]);
}

#property prop_first by
  intro S _ xs n
  simp [prop_first, first]

#pins first from prop_first by
  intro g h xs n
  simpa [first] using h xs n

/-- info: first.pinned (g : {__xs_storage : Type} → [CArray __xs_storage uint32_t] → __xs_storage → uint32_t → uint32_t) -/
#guard_msgs (substring := true) in
#check first.pinned

uint8_t first_byte(const uint8_t bytes[]) {
  return bytes[0];
}

bool prop_first_byte(const uint8_t bytes[]) {
  return first_byte(bytes) == bytes[0];
}

#property prop_first_byte by
  intro S _ bytes
  simp [prop_first_byte, first_byte]

-- Bytes are a `ByteArray`, as `malloc` gives.
#pins first_byte from prop_first_byte by
  intro g h bytes
  guard_hyp bytes : ByteArray
  simpa [first_byte] using h bytes

/-! `upto`: the spec leaves the number open, but not that it is even. -/

uint32_t some_even(uint32_t x) {
  return x * 2;
}

bool same_parity(uint32_t a, uint32_t b) {
  return a % 2 == b % 2;
}

bool prop_some_even(uint32_t x) {
  return some_even(x) % 2 == 0;
}

#property prop_some_even by
  intro x
  have := x.toNat_lt
  simp [prop_some_even, some_even, ← UInt32.toNat_inj, UInt32.toNat_mod, UInt32.toNat_mul]

#pins some_even upto same_parity from prop_some_even by
  intro g h x
  replace h := h x
  have h' := prop_some_even.holds x
  simp_all [prop_some_even, same_parity]

/-! Errors -/

bool prop_unproved(uint32_t x) {
  return clamp(x) == 3;
}

/-- error: `prop_unproved` is not proved: `#pins` assumes it, so it has to hold, by `#property` or `#witness` -/
#guard_msgs in
#pins clamp from prop_unproved by simp

-- A theorem of the name that `#property` gives, which says something else, does not prove it.
bool prop_named(uint32_t x) {
  return clamp(x) == 3;
}
theorem prop_named.holds : True := trivial
/-- error: `prop_named` is not proved: `#pins` assumes it, so it has to hold, by `#property` or `#witness` -/
#guard_msgs in
#pins clamp from prop_named by simp

/-- error: `prop_first` does not call `clamp` -/
#guard_msgs in
#pins clamp from prop_first by simp

/-- error: `even` has to take the parameters of `clamp`, and return `bool` -/
#guard_msgs in
#pins clamp when even from prop_clamp_limits by simp

/-- error: `even` has to take what `clamp` returns and writes, twice, and return `bool` -/
#guard_msgs in
#pins clamp upto even from prop_clamp_limits by simp

/-! `#check_pins` -/

/--
error: the properties may say too little:
  `PF_LIMIT`, which `prop_pf_clamp` relies on, has no `#pins PF_LIMIT`
  `PfPoint.is_origin`, which `prop_pf_origin` relies on, has no `#pins PfPoint.is_origin`
  the pins rely on each other: `pf_ping` → `pf_pong` → `pf_ping`
-/
#guard_msgs in
#check_pins CStyleTest.PinFails

-- An exception says what a reviewer reads, and trusting one function of a circle breaks it.
#guard_msgs in
#check_pins CStyleTest.PinFails except PF_LIMIT, PfPoint.is_origin, pf_ping

-- One that nothing needs is an error, so that the list shrinks as pins are added.
/--
error: the properties may say too little:
  the exception `clamp` is not relied on
  the exception `pf_clamp` is pinned
-/
#guard_msgs in
#check_pins CStyleTest.PinFails except PF_LIMIT, PfPoint.is_origin, pf_ping, pf_clamp, clamp
