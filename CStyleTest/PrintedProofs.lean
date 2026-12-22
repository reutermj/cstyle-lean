module

public import CStyleTest.Printed
public import CStyle.PrintProof

/-! Theorems that functions printed as C (`c_source%`) do what their Lean definitions do
(`prove_printed`, see `CStyle/PrintProof.lean`): the loop-free functions of
`CStyleTest/Printed.lean` without calls or arrays, and more here that use what those do not. -/

open CStyle.Ext.Api

prove_printed ring_next
prove_printed group
prove_printed mix

/-! These overflow a signed type on some arguments (`a << n` of a negative `a`, and
`q * -9223372036854775807`), so ISO C leaves them undefined there: they rely on `-fwrapv`, which
the printed C is compiled with, and are proved with it only, without the attempt under ISO C.
`narrow` does not overflow, but its proof under ISO C would need bounds on products, which `grind`
does not find. -/

-- No report: the attempt is not made.
#guard_msgs in set_option printed.iso false in prove_printed arith32
set_option printed.iso false in prove_printed arith64
set_option printed.iso false in prove_printed narrow

/-! Pointer parameters, `bool`, `void`, `switch`, short-circuit conditions and conversions. -/

static uint32_t hits;
static int64_t total64 = -5;

enum level { LOW, MID = 4, HIGH };

bool add_clamped(uint32_t a, uint32_t b, uint32_t *out) {
  uint32_t s = a + b;
  if (s < a) {
    *out = 0xffffffff;
    hits += 1;
    return false;
  }
  *out = s;
  return true;
}

int32_t classify(int32_t x, enum level l) {
  switch (x) {
    case 0: return 10;
    case 1:
    case 2: return 20 + (int32_t)l;
    case -5: return x * 3;
    default: break;
  }
  if (l == HIGH) return -x;
  return x / 7 + x % -7;
}

void accumulate(int8_t a, uint16_t b, bool negate) {
  int64_t v = (int64_t)a * b;
  if (negate) v = -v;
  total64 += v;
  hits = (uint32_t)(total64 >> 3) ^ 'a';
}

uint64_t shifts(uint64_t x, uint32_t s, int64_t d, uint8_t k) {
  uint64_t r = (x << s) ^ (x >> (s + 1)) ^ (x << (k & 7));
  r += d != 0 ? (uint64_t)(x / (uint64_t)d) : x % ((uint64_t)d | 1);
  return s > 40 ? r : ~r;
}

int32_t safe_div(int32_t a, int32_t b, int32_t *rem) {
  if (b != 0 && (a != -2147483647 - 1 || b != -1)) {
    *rem = a % b;
    return a / b;
  }
  *rem = 0;
  return 0;
}

bool in_range(int16_t x, uint8_t lo, uint8_t hi) {
  return !(x < lo) && x <= hi || lo > hi && (bool)x;
}

prove_printed add_clamped
prove_printed shifts
prove_printed safe_div
prove_printed in_range

/-! `classify(INT_MIN, HIGH)` computes `-x`, and `accumulate` overflows `total64 += v` near
`INT64_MIN`: proved with `-fwrapv` only. -/

set_option printed.iso false in prove_printed classify
set_option printed.iso false in prove_printed accumulate

open CStyle.CAst in
#guard (c_ast% [classify]).call .iso 10 "classify" [-2147483648, 5] == .ub
open CStyle.CAst in
#guard match (c_ast% [classify]).call .wrapv 10 "classify" [-2147483648, 5] with
  | .ok (r, _, _) => r == some (-2147483648)
  | _ => false

/-! Signed arithmetic that ISO C defines, by the types of its operands or by the conditions it is
under: proved under ISO C, and from that with `-fwrapv`. -/

int64_t widen_sum(int32_t a, int32_t b) { return (int64_t)a + b; }

int32_t inc_below(int32_t x) {
  if (x < 2147483647) return x + 1;
  return x;
}

int32_t inc_ne(int32_t x) {
  if (x != 2147483647) return x + 1;
  return x;
}

int32_t neg_ne(int32_t x) {
  if (x == -2147483647 - 1) return 0;
  return -x;
}

int32_t half_sum(int32_t a, int32_t b) { return a / 2 + b / 2; }

int32_t shl_small(int32_t x) { return (x & 0xff) << 8; }

prove_printed widen_sum
prove_printed inc_below
prove_printed inc_ne
prove_printed neg_ne
prove_printed half_sum
prove_printed shl_small

/-! And what it does not: these overflow on some arguments. -/

int32_t inc(int32_t x) { return x + 1; }

int32_t shl_top(int32_t x) { return (x & 0xff) << 24; }

/--
info: `inc` printed as C is proved with -fwrapv only: the proof under ISO C, where a signed overflow is undefined, did not go through
-/
#guard_msgs in prove_printed inc
/--
info: `shl_top` printed as C is proved with -fwrapv only: the proof under ISO C, where a signed overflow is undefined, did not go through
-/
#guard_msgs in prove_printed shl_top

/-- error: Unknown constant `inc.printed_iso` -/
#guard_msgs in #print axioms inc.printed_iso

/-- error: Unknown constant `arith32.printed_iso` -/
#guard_msgs in #print axioms arith32.printed_iso

/-! Comparisons C makes in `int` of narrow values with constants, and a branch stored narrow.
Those that multiply are proved with `-fwrapv` only: under ISO C, that a product of narrow values
does not overflow `int` needs bounds on products, which the proof does not find yet. -/

int32_t or_div(int8_t x, int8_t y) { return (((7 <= y) ? y : 0) | (x / 2)) * x; }
int32_t or_div_lt(int8_t x, int8_t y) { return (((7 < y) ? y : 0) | (x / 2)) * x; }
int32_t or_div_flip(int8_t x, int8_t y) { return (((y < 7) ? y : 0) | (x / 2)) * x; }
int32_t or_div_neg(int8_t x, int8_t y) { return (((y <= -7) ? y : 0) | (x / 2)) * x; }
int32_t below(uint8_t x) { return (x < 200) ? x : 0; }
int32_t above(uint8_t x) { return (x > 200) ? 1 : 2; }
int32_t at_least(uint16_t x) { return (x >= 1000) ? 1 : 2; }
int64_t at_most(uint16_t y) { return (y <= 1000) ? (int64_t)127 : 1000; }
-- A comparison with a constant that folds to 0, and branches that fold to constants.
uint16_t picked(uint8_t x) { return (x <= (2 >> 6)) ? (255 / 7) : 8; }
-- An int8_t compared in int with a mask of it, under a store narrowed to int8_t.
int8_t mixed(int8_t x, int8_t y) {
  return (x - (x ^ 0x7FFFFFFF)) <= ((8 >> 4) & x) ? 0x80000000 ^ (x % 2) : y * y * (-129 & 200);
}
int8_t masked(int8_t x, int8_t y) { return (x != y) ? ((y - 127) & ((uint16_t)y)) : 300; }

set_option printed.iso false in prove_printed or_div
set_option printed.iso false in prove_printed or_div_lt
set_option printed.iso false in prove_printed or_div_flip
set_option printed.iso false in prove_printed or_div_neg
prove_printed below
prove_printed above
prove_printed at_least
prove_printed at_most
prove_printed picked
set_option printed.iso false in prove_printed mixed
prove_printed masked

/-! The kernel checks the proofs, with the standard axioms only: no native evaluation. -/

/-- info: 'ring_next.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ring_next.printed
/-- info: 'arith32.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arith32.printed
/-- info: 'arith64.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arith64.printed
/-- info: 'narrow.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms narrow.printed
/-- info: 'group.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms group.printed
/-- info: 'mix.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mix.printed
/-- info: 'add_clamped.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_clamped.printed
/-- info: 'classify.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms classify.printed
/-- info: 'accumulate.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accumulate.printed
/-- info: 'shifts.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shifts.printed
/-- info: 'safe_div.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms safe_div.printed
/-- info: 'in_range.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms in_range.printed
/-- info: 'widen_sum.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms widen_sum.printed
/-- info: 'inc_below.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inc_below.printed
/-- info: 'inc_ne.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inc_ne.printed
/-- info: 'neg_ne.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_ne.printed
/-- info: 'half_sum.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms half_sum.printed
/-- info: 'shl_small.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shl_small.printed
/-- info: 'inc.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inc.printed
/-- info: 'shl_top.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shl_top.printed

/-! Those proved under ISO C. -/

/-- info: 'ring_next.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ring_next.printed_iso
/-- info: 'group.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms group.printed_iso
/-- info: 'mix.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mix.printed_iso
/-- info: 'add_clamped.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add_clamped.printed_iso
/-- info: 'shifts.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shifts.printed_iso
/-- info: 'safe_div.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms safe_div.printed_iso
/-- info: 'in_range.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms in_range.printed_iso
/-- info: 'widen_sum.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms widen_sum.printed_iso
/-- info: 'inc_below.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inc_below.printed_iso
/-- info: 'inc_ne.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inc_ne.printed_iso
/-- info: 'neg_ne.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_ne.printed_iso
/-- info: 'half_sum.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms half_sum.printed_iso
/-- info: 'shl_small.printed_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shl_small.printed_iso

/-- info: 'or_div.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms or_div.printed
/-- info: 'or_div_lt.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms or_div_lt.printed
/-- info: 'or_div_flip.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms or_div_flip.printed
/-- info: 'or_div_neg.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms or_div_neg.printed
/-- info: 'above.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms above.printed
/-- info: 'at_least.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms at_least.printed
/-- info: 'below.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms below.printed
/-- info: 'at_most.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms at_most.printed
/-- info: 'picked.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms picked.printed
/-- info: 'mixed.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixed.printed
/-- info: 'masked.printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms masked.printed

/-! What it does not prove: reported, not an error. -/

/-- info: `skips` printed as C is not proved, tested only: it has a loop -/
#guard_msgs in prove_printed skips

/-- info: `lookup` printed as C is not proved, tested only: it calls a function or uses an array -/
#guard_msgs in prove_printed lookup

/-- info: `wide` printed as C is not proved, tested only: it calls a function or uses an array -/
#guard_msgs in prove_printed wide

uint8_t first_byte(void) {
  uint8_t s[4] = "ab";
  return s[0];
}

/--
info: `first_byte` printed as C is not proved, tested only: it uses a struct, a union, a bit field, a string or an array parameter
-/
#guard_msgs in prove_printed first_byte

-- A loop-free function whose proof does not go through yet: reported, and it leaves no theorem.
-- If the proofs come to cover it, this needs another such function.
int16_t not_closed(int16_t x, uint16_t s) { return x >> (s % 16); }

/-- info: `not_closed` printed as C is not proved, tested only: the proof did not go through -/
#guard_msgs in prove_printed not_closed

/-- error: Unknown constant `not_closed.printed` -/
#guard_msgs in #print axioms not_closed.printed

/-! `printed.trace` shows the goal left for the last step instead of proving. -/

uint32_t traced(uint32_t a, uint32_t b) { return a + b; }

/--
info: the goal for grind:
none: the rewriting proves it
---
info: `traced` printed as C is not proved, tested only: printed.trace is set
-/
#guard_msgs in set_option printed.trace true in prove_printed traced


/-! A struct used whole is refused as one, though no member of it is read. -/

typedef struct { int32_t x; int32_t y; } PP;
static PP gp;

int32_t sp(PP p) { PP q = p; p = q; return 0; }
int32_t sg(void) { PP q = gp; gp = q; return 1; }

/--
info: `sp` printed as C is not proved, tested only: it uses a struct, a union, a bit field, a string or an array parameter
-/
#guard_msgs in prove_printed sp

/--
info: `sg` printed as C is not proved, tested only: it uses a struct, a union, a bit field, a string or an array parameter
-/
#guard_msgs in prove_printed sg
