module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Plain C, with no extension open: what the API pattern gives a meaning to means what C says
here, and the extensions' own forms, which are not C, say what they need. -/

-- `a < b > (c)` is two comparisons, `(a < b) > (c)`.
bool between(uint32_t a, uint32_t b, bool c) {
  return a < b > (c);
}
#guard between 1 2 false = true
#guard between 2 1 false = false

-- The pattern's words are names.
uint32_t implements(uint32_t refines) {
  uint32_t implementation = refines;
  uint32_t initially = implementation + 1;
  uint32_t export = initially;
  return export;
}
#guard implements 1 = 2

-- `extern T f(...);` declares `f`, as `T f(...);` does, and `extern T f(...) { ... }` defines it.
extern bool is_even(uint32_t n);
extern bool is_odd(uint32_t n) {
  if (n == 0) return false;
  return is_even(n - 1);
}
bool is_even(uint32_t n) {
  if (n == 0) return true;
  return is_odd(n - 1);
}
#guard is_even 10 && is_odd 7

extern uint32_t triple(uint32_t x) {
  return 3 * x;
}
#guard triple 4 = 12

-- Static variables, out-parameters and handles are C's, and need nothing open.
static uint32_t calls;
struct token;

uint32_t count(void) {
  calls += 1;
  return calls;
}

void next_token(uint32_t n, struct token **out) {
  *out = (struct token *)(uintptr_t)(n + 1);
}

uint32_t token_id(void) {
  struct token *t = NULL;
  uint32_t n = count();
  next_token(n, &t);
  return (uint32_t)(uintptr_t)t;
}
-- A function using a static variable takes it, and hands back its new value.
#guard token_id 0 = (2, 1)

/-- error: `extern` variables are not supported: a module's variables are its own, `static` -/
#guard_msgs in
extern uint32_t counter;

/-! The pattern's own forms point at the open. -/

/--
error: model parameters, `export` and `implements` are the API pattern's, which needs `open CStyle.Ext.Api`
-/
#guard_msgs in
uint32_t scaled<uint32_t *m>(uint32_t x) {
  return *m * x;
}

/--
error: model parameters, `export` and `implements` are the API pattern's, which needs `open CStyle.Ext.Api`
-/
#guard_msgs in
export uint32_t answer(void) {
  return 42;
}

/--
error: model parameters, `export` and `implements` are the API pattern's, which needs `open CStyle.Ext.Api`
-/
#guard_msgs in
implements uint32_t answer(void) {
  return 42;
}

/--
error: model parameters, `export` and `implements` are the API pattern's, which needs `open CStyle.Ext.Api`
-/
#guard_msgs in
extern uint32_t platform_read<uint32_t *m>(void) {
  return *m;
}

/-- error: `#property` is the API pattern's, which needs `open CStyle.Ext.Api` -/
#guard_msgs in
#property between by simp

/-- error: `#witness` is the API pattern's, which needs `open CStyle.Ext.Api` -/
#guard_msgs in
#witness between

/-- error: `refines` is the API pattern's, which needs `open CStyle.Ext.Api` -/
#guard_msgs in
refines triple with triple by simp

/-- error: `#check_api` is the API pattern's, which needs `open CStyle.Ext.Api` -/
#guard_msgs in
#check_api CStyleTest.PlainC

/-- error: `c_header%` is the API pattern's, which needs `open CStyle.Ext.Api` -/
#guard_msgs in
#check c_header% CStyleTest.PlainC

/-! Lean interop's forms point at its open, and `lean` is a name. -/

/-- error: `lean struct` and `lean union` are Lean interop, which needs `open CStyle.Ext.Lean` -/
#guard_msgs in
lean struct Scene {
  uint32_t xs[];
};

/-- error: `lean struct` and `lean union` are Lean interop, which needs `open CStyle.Ext.Lean` -/
#guard_msgs in
typedef lean struct {
  uint32_t n;
} counter_t;

/-- error: `lean struct` and `lean union` are Lean interop, which needs `open CStyle.Ext.Lean` -/
#guard_msgs in
lean union Shape {
  Circle { double r; };
  Empty;
};

/-- error: `lean struct` and `lean union` are Lean interop, which needs `open CStyle.Ext.Lean` -/
#guard_msgs in
typedef lean union {
  On;
  Off;
} light_t;

/-- error: `c!(...)` is Lean interop, which needs `open CStyle.Ext.Lean` -/
#guard_msgs in
#check c!(triple(2))

struct lean {
  uint32_t n;
};

uint32_t bump(struct lean l) {
  return l.n + 1;
}

uint32_t bump_one(void) {
  struct lean l = { .n = 1 };
  return bump(l);
}
#guard bump_one = 2

uint32_t double_it(uint32_t lean) {
  uint32_t tagged = lean + lean;
  return tagged;
}
#guard double_it 2 = 4

-- `packed` and `tagged` are identifiers too, as tags, members and variables.
struct packed {
  uint8_t tagged;
  uint32_t n;
};

union tagged {
  uint32_t packed;
  float f;
};

uint32_t unpack(uint32_t x) {
  struct packed p = { .tagged = 1, .n = x };
  union tagged t = { .packed = p.n };
  uint32_t packed = t.packed + (uint32_t)p.tagged;
  return packed;
}
#guard unpack 2 = 3

/-! A prototype says a function is defined later, so the functions calling it wait for it. One
never defined is valid C while nothing calls it; at the end of the file, the functions waiting for
one are reported rather than left out silently. -/

-- Declared and never called: valid C, and it holds back nothing else.
uint32_t never_called(uint32_t x);
extern uint32_t never_called_extern(uint32_t x);

bool even_again(uint32_t n);
bool odd_again(uint32_t n) {
  if (n == 0) return false;
  return even_again(n - 1);
}
bool even_again(uint32_t n) {
  if (n == 0) return true;
  return odd_again(n - 1);
}
#guard even_again 4 && odd_again 3

-- A prototype after the definition declares nothing new.
uint32_t defined_first(uint32_t x) {
  return x + 1;
}
uint32_t defined_first(uint32_t x);
uint32_t calls_defined_first(uint32_t x) {
  return defined_first(x);
}
#guard calls_defined_first 1 = 2

-- A function calling one held back waits with it.
bool waits_for(uint32_t n);
bool waits(uint32_t n) {
  return waits_for(n);
}
bool waits_too(uint32_t n) {
  return !waits(n);
}
bool waits_for(uint32_t n) {
  return n == 0;
}
#guard waits 0 && waits_too 1

extern uint32_t never_defined(uint32_t x);
uint32_t never_defined_plain(uint32_t x);
uint32_t calls_undefined(uint32_t x) {
  return never_defined(x);
}
uint32_t calls_caller(uint32_t x) {
  return calls_undefined(x) + 1;
}
uint32_t calls_undefined_plain(uint32_t x) {
  return never_defined_plain(x);
}

-- What the end of the file reports, here before it.
/--
error: `never_defined` is declared by a prototype but never defined, so the functions calling it, directly or through others, are not defined: `calls_undefined`, `calls_caller`
---
error: `never_defined_plain` is declared by a prototype but never defined, so the functions calling it, directly or through others, are not defined: `calls_undefined_plain`
-/
#guard_msgs in
run_cmd Lean.Elab.Command.elabCommand (Lean.mkNode ``Lean.Parser.Command.eoi #[Lean.mkAtom ""])
