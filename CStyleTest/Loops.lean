module

public import CStyle
import Std.Tactic.Do

/-!
Proving loops correct with `mvcgen`. A C function `f` is `Id.run do ...`, so
`Id.of_wp_run_eq` turns `f n = r` into a Hoare triple about its body, and `mvcgen` splits it
into verification conditions given two invariants:

* `inv1`: a measure that decreases on every iteration (`ULift.up`), proving termination;
* `inv2`: what holds while looping (`.inl`) and once the loop exits (`.inr`), over the loop's
  mutable variables in declaration order (`s.1`, `s.2`, ...).
-/

open Std.Do
-- `mvcgen` is being renamed `vcgen`; Lean v4.36's `vcgen` is still experimental.
set_option linter.deprecated.syntax false

uint32_t steps_to_zero(uint32_t n) {
  uint32_t steps = 0;
  while (n != 0) {
    n -= 1;
    steps += 1;
  }
  return steps;
}

theorem steps_to_zero_eq (n : uint32_t) : steps_to_zero n = n := by
  generalize h : steps_to_zero n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up s.1.toNat
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 + s.2 = n⌝
    | .inr s => ⌜s.1 = 0 ∧ s.1 + s.2 = n⌝
  all_goals (try simp only [WhileVariant.eval] at *) <;> grind

uint32_t count(uint32_t n) {
  uint32_t c = 0;
  for (uint32_t i = 0; i < n; i++) {
    c += 1;
  }
  return c;
}

theorem count_eq (n : uint32_t) : count n = n := by
  generalize h : count n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2 ≤ n ∧ s.1 = s.2⌝
    | .inr s => ⌜s.1 = n⌝
  all_goals (try simp only [WhileVariant.eval] at *) <;> grind

-- In a `heap` function the program is a `StateM Mem`: the measure takes the loop's variables and
-- then the memory. Writing through `buf` makes it a loop variable too: `(buf, (c, i))`.
heap uint32_t fill(uint32_t n) {
  uint32_t *buf = malloc(sizeof(uint32_t) * 4);
  uint32_t c = 0;
  for (uint32_t i = 0; i < n; i++) {
    buf[i % 4] = i;
    c += 1;
  }
  return c;
}

theorem fill_eq (n : uint32_t) : ⦃⌜True⌝⦄ fill n ⦃⇓ r => ⌜r = n⌝⦄ := by
  mvcgen [fill, CStyle.Mem.alloc]
  invariants
  | inv1 => fun s _ => ULift.up (n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2.2 ≤ n ∧ s.2.1 = s.2.2⌝
    | .inr s => ⌜s.2.1 = n⌝
  all_goals (try simp only [WhileVariant.eval] at *) <;> grind
