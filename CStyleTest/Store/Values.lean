module

public import CStyle
public import CStyleTest.Store.Slot
public import CStyleTest.Store.Table

/-! Providers whose type is also that of other values: a store that is a number, or the struct that a
call takes its settings in. A condition is about the values that a prototype or a rule names the header's
struct for, and no other value of that type. Each rule that is refused here is false. -/

open CStyle.Ext.Api

#header gauge {
  typedef struct gauge gauge;

  gauge gauge_new(uint32_t start);
  void gauge_step(gauge *g);
  uint32_t gauge_read(const gauge *g);
}

typedef uint32_t dial;

void dial_step(dial *d) {
  if (*d < 2) *d += 1;
}
uint32_t dial_read(const dial *d) {
  return *d;
}
bool dial_ok(const dial *d) {
  return *d <= 2;
}
/--
warning: Variable name `d` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _d

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
bool dial_never(const dial *d) {
  return false;
}

/-! `start` is a number, as a dial is, and may be 100. -/

dial dial_any(uint32_t start) {
  return start;
}

/--
error: unsolved goals
case refine_1
x : uint32_t
⊢ x ≤ 2
---
error: the proof that the calls keep `dial_ok` true did not finish
-/
#guard_msgs in
#provide gauge with dial { .gauge_new = dial_any, .gauge_step = dial_step, .gauge_read = dial_read }
    where dial_ok by
  refine ⟨?_, ?_⟩ <;> intro x
  · simp [dial_any, dial_ok]
  · simp only [dial.provides.gauge.gauge_step]
    by_cases h : x < 2 <;> simp [dial_step, dial_ok, h] <;> grind

-- No condition is true of a new one because it would be assumed of the number it is made of.
/--
error: unsolved goals
⊢ False
---
error: the proof that the calls keep `dial_never` true did not finish
-/
#guard_msgs in
#provide gauge with dial { .gauge_new = dial_any, .gauge_step = dial_step, .gauge_read = dial_read }
    where dial_never by
  simp [dial_never]

dial dial_new(uint32_t start) {
  return start < 2 ? start : 2;
}

#provide gauge with dial { .gauge_new = dial_new, .gauge_step = dial_step, .gauge_read = dial_read }
    where dial_ok by
  refine ⟨?_, ?_⟩ <;> intro x
  · simp only [dial.provides.gauge.gauge_new]
    by_cases h : x < 2 <;> simp [dial_new, dial_ok, h] <;> grind
  · simp only [dial.provides.gauge.gauge_step]
    by_cases h : x < 2 <;> simp [dial_step, dial_ok, h] <;> grind

-- What a call returns is a number too, and nothing has to be shown of that.
/--
info: dial.provides.gauge.possible :
  (∀ (start : uint32_t), dial_ok (gauge_new start) = true) ∧
    ∀ (g : UInt32), dial_ok g = true → dial_ok (gauge_step g).snd = true
-/
#guard_msgs in
#check dial.provides.gauge.possible

-- Of a dial, and not of `limit`.
bool prop_read_is_small(gauge g, uint32_t limit) {
  return gauge_read(&g) <= 2 || limit == 0;
}
#property prop_read_is_small of dial by
  intro g limit possible
  simp_all [prop_read_is_small, dial_read, dial_ok]
/--
info: prop_read_is_small.holds.UInt32 (g : UInt32) (limit : uint32_t) (possible : dial_ok g = true) :
  prop_read_is_small g limit = true
-/
#guard_msgs in
#check prop_read_is_small.holds.UInt32

bool prop_any_limit(gauge g, uint32_t limit) {
  return gauge_read(&g) + limit <= 4;
}
example : prop_any_limit (1 : dial) 100 = false := by decide
/--
error: unsolved goals
g : UInt32
limit : uint32_t
possible : g ≤ 2
⊢ g + limit ≤ 4
---
error: the proof of `prop_any_limit` did not finish
-/
#guard_msgs in
#property prop_any_limit of dial by
  intro g limit possible
  simp [dial_ok] at possible
  simp [prop_any_limit, dial_read]

-- A theorem of the name that `#property` gives, which assumes what it likes, is no proof of the rule.
public theorem prop_any_limit.holds.UInt32 (g : dial) (limit : uint32_t) (possible : dial_ok g = true)
    (small : dial_ok limit = true) : prop_any_limit (__gauge := dial) g limit = true := by
  simp [dial_ok] at possible small
  simp [prop_any_limit, dial_read]
  grind

-- A new one is made of any number.
bool prop_new_reads_start(uint32_t start) {
  gauge g = gauge_new(start);
  return gauge_read(&g) == start;
}
/--
error: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce

start : uint32_t
⊢ prop_new_reads_start start = true
-/
#guard_msgs in
#property prop_new_reads_start of dial by
  intro start possible
  simp

-- Nor of a dial that is in an array, or a word that is.
bool prop_first_is_small(const gauge gauges[], const uint32_t words[]) {
  return gauge_read(&gauges[0]) <= 2 && words[0] <= 2;
}
/--
error: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce

S : Type
inst✝¹ : CArray S UInt32
gauges : S
T : Type
inst✝ : CArray T uint32_t
words : T
⊢ prop_first_is_small gauges words = true
-/
#guard_msgs in
#property prop_first_is_small of dial by
  intro S _ gauges T _ words possible
  simp

/-! A struct that a call takes its settings in, and that provides the header itself. -/

#header server {
  typedef struct server server;
  typedef struct {
    uint32_t size;
  } settings;

  server server_open(settings s);
  uint32_t server_size(const server *s);
}

settings settings_open(settings s) {
  return s;
}
uint32_t settings_size(const settings *s) {
  return s->size;
}
/--
warning: Variable name `s` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _s

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
bool settings_never(const settings *s) {
  return false;
}
bool settings_small(const settings *s) {
  return s->size <= 2;
}

/--
error: unsolved goals
⊢ False
---
error: the proof that the calls keep `settings_never` true did not finish
-/
#guard_msgs in
#provide server with settings { .server_open = settings_open, .server_size = settings_size }
    where settings_never by
  simp [settings_never]

settings settings_cut(settings s) {
  settings cut = { .size = s.size < 2 ? s.size : 2 };
  return cut;
}

#provide server with settings { .server_open = settings_cut, .server_size = settings_size }
    where settings_small by
  intro s
  by_cases h : s.size < 2 <;> simp [settings_cut, settings_small, h] <;> grind

/--
warning: Variable name `s` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _s

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
bool prop_settings_are_small(server s, settings t) {
  return t.size <= 2;
}
/--
error: unsolved goals
s t : settings
possible : s.size ≤ 2
⊢ t.size ≤ 2
---
error: the proof of `prop_settings_are_small` did not finish
-/
#guard_msgs in
#property prop_settings_are_small of settings by
  intro s t possible
  simp_all [prop_settings_are_small, settings_small]

/-! ## Parameters by position, whatever their names -/

#header names {
  typedef struct names names;

  names names_new(void);
  uint32_t names_unnamed(const names *n, uint32_t arg3, uint32_t);
  uint32_t names_odd(const names *r, uint32_t result, uint32_t x1);
  uint32_t names_arrays(const names *S, const uint32_t x[], uint32_t out[], uint32_t n);
}

typedef struct {
  uint32_t base;
} plain;

plain plain_new(void) {
  plain p = { .base = 1000 };
  return p;
}
uint32_t plain_odd(plain *const p, uint32_t x, uint32_t y) {
  return p->base + x - 2 * y;
}
uint32_t plain_arrays(const plain *p, const uint32_t a[], uint32_t out[], uint32_t n) {
  out[0] = a[1] + n;
  return p->base;
}

#provide names with plain {
  .names_new = plain_new, .names_unnamed = plain_odd, .names_odd = plain_odd, .names_arrays = plain_arrays,
}

#guard names_unnamed plain_new 30 4 == 1022
#guard names_odd plain_new 30 4 == 1022
#guard names_arrays plain_new (#[1, 2] : Array uint32_t) (#[0] : Array uint32_t) 5 == (1000, #[7])

/--
info: plain.provides.names.names_unnamed (n : plain) (arg3 arg3_ : uint32_t) :
  names_unnamed n arg3 arg3_ = plain_odd n arg3 arg3_
-/
#guard_msgs in
#check plain.provides.names.names_unnamed

bool prop_first_does_not_matter(names n, uint32_t a, uint32_t b) {
  return names_unnamed(&n, a, b) == names_unnamed(&n, 77, b);
}
/--
error: unsolved goals
n : plain
a b : uint32_t
⊢ a = 77
---
error: the proof of `prop_first_does_not_matter` did not finish
-/
#guard_msgs in
#property prop_first_does_not_matter of plain by
  intro n a b
  simp [prop_first_does_not_matter, plain_odd]

/--
error: `twice_sub` has two parameters `x`
-/
#guard_msgs in
#header names_twice {
  typedef struct names_twice names_twice;
  uint32_t twice_sub(const names_twice *n, uint32_t x, uint32_t x);
}

/--
error: `j_new` and `j.new` have one name in Lean, `j_new`: rename one
-/
#guard_msgs in
#header names_joined {
  typedef struct names_joined names_joined;
  names_joined j.new(void);
  names_joined j_new(void);
}

-- Two structs whose names differ in a dot.
#header a_b {
  typedef struct a_b a_b;
  uint32_t ab_size(const a_b *x);
}
namespace a
#header b {
  typedef struct b b;
  uint32_t size(const b *x);
}
end a

uint32_t sizes(const a_b *x, const a.b *y) {
  return ab_size(x) * 10 + a.size(y);
}
uint32_t plain_size(const plain *p) {
  return p->base;
}
/--
warning: Variable name `t` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _t

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
uint32_t table_size(const table *t) {
  return 4;
}
#provide a_b with plain { .ab_size = plain_size }
#provide a.b with table { .size = table_size }
example : sizes plain_new table.kv_new = 10004 := by decide
