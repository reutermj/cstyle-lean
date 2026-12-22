module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Pointers as references: a pointer parameter the function writes through is returned with its
result, and the call writes it back. -/

typedef int32_t i32;
typedef uint32_t u32;

typedef struct { i32 x; i32 y; } V;

typedef struct { V points[3]; u32 count; } Shape;

void scale(V *p, i32 k) {
  p->x *= k;
  (*p).y = (*p).y * k;
}

bool divmod(u32 a, u32 b, u32 *q, u32 *r) {
  if (b == 0) return false;
  *q = a / b;
  *r = a % b;
  return true;
}

void zero(u32 buf[], u32 n) {
  for (u32 i = 0; i < n; i += 1) buf[i] = 0;
}

void zero_twice(u32 buf[]) {
  zero(buf, 1);
  zero(buf, 2);
}

i32 norm1(V *p) {
  return p->x + p->y;
}

u32 demo() {
  V v = (V){ .x = 1, .y = 2 };
  scale(&v, 3);
  u32 q;
  u32 r;
  bool ok = divmod(17, 5, &q, &r);
  u32 a[4] = {1, 2, 3, 4};
  zero(a, 2);
  zero_twice(a);
  Shape s;
  s.points[1] = v;
  scale(&s.points[1], 2);
  i32 n = norm1(&v);
  return (u32)v.y + q * 10 + r + a[2] + (u32)s.points[1].x + (ok ? 1000 : 0) + (u32)n * 100;
}

-- v = (3, 6); q = 3, r = 2; a = {0,0,3,4}; s.points[1].x = 6; n = 9
#guard demo == 6 + 30 + 2 + 3 + 6 + 1000 + 900

/-! A member of a struct member, reached through a pointer or an array element: the parser reads
`in.m` after `->` or `.` as one identifier, and assignment splits it. -/

typedef struct { i32 m; u32 b : 3; } Inner;
typedef struct { i32 m; Inner in; } Mid;
typedef struct { Mid mid; } Outer;

void set_i32(i32 *q, i32 v) { *q = v; }

void nested(Outer *p, Mid xs[], u32 i) {
  p->mid.in.m = 5;
  p->mid.in.m += 2;
  p->mid.in.b = 6;
  p->mid.in.b += 3;
  (*p).mid.m = 4;
  (*p).mid.in.m -= 1;
  xs[i].in.m = 10;
  xs[i].in.m *= 3;
  set_i32(&xs[0].in.m, 2);
}

void nested_arg(Outer *p) {
  set_i32(&p->mid.in.m, 12);
}

u32 nested_demo() {
  Outer o;
  Mid xs[2];
  nested(&o, xs, 1);
  u32 a = (u32)o.mid.in.m;
  nested_arg(&o);
  u32 b = (u32)o.mid.in.m;
  u32 bits = o.mid.in.b;
  return a * 10000000 + b * 100000 + bits * 10000 + (u32)o.mid.m * 100
    + (u32)(xs[1].in.m - 28 + xs[0].in.m);
}

-- a = 5 + 2 - 1 = 6; b = 12; in.b = (6 + 3) % 8 = 1; mid.m = 4;
-- xs[1].in.m = 30, xs[0].in.m = 2
#guard nested_demo == 6 * 10000000 + 12 * 100000 + 1 * 10000 + 4 * 100 + 4

theorem nested_in_m (o : Outer) (xs : Array Mid) :
    (nested o xs 1).2.1.mid.in.m = 6 := by
  simp [nested]; decide

theorem scale_x (v : V) (k : i32) : (scale v k).2.x = v.x * k := by
  simp [scale]

/-! `*`, `->` and `.` on what C allows them on only. A pointer parameter used only through `p->x`
takes the value, and a static variable is taken through a pointer, so the core cannot tell `*x`
from `x`, or `p.x` from `p->x`, by their types. -/

/-- error: `x` is not a pointer: it cannot be dereferenced -/
#guard_msgs in
u32 deref_scalar(u32 x) {
  return *x;
}

/-- error: `n` is not a pointer: it cannot be dereferenced -/
#guard_msgs in
u32 deref_local(void) {
  u32 n = 2;
  return *n;
}

static u32 ticks;

/-- error: `ticks` is not a pointer: it cannot be dereferenced -/
#guard_msgs in
u32 deref_static(void) {
  return *ticks;
}

/-- error: `a` is an array: its first element is `a[0]` -/
#guard_msgs in
u32 deref_array(u32 a[]) {
  return *a;
}

/-- error: `p` points to a pointer: the member is `(*p)->x` -/
#guard_msgs in
i32 arrow_out_param(V **p) {
  return p->x;
}

/-- error: `a` is an array: the member of its first element is `a[0].x` -/
#guard_msgs in
i32 arrow_array(V a[]) {
  return a->x;
}

/-- error: `v` is not a pointer: its member is `v.x` -/
#guard_msgs in
i32 arrow_value(V v) {
  return v->x;
}

/-- error: `p` is a pointer: the member it points to is `p->x` -/
#guard_msgs in
i32 dot_pointer(V *p) {
  return p.x;
}

/-- error: `p` is a pointer: the member it points to is `p->x` -/
#guard_msgs in
void dot_pointer_write(V *p) {
  p.x = 3;
}

/-- error: `*p` is a pointer: the member it points to is `(*p)->x` -/
#guard_msgs in
i32 dot_out_param(V **p) {
  return (*p).x;
}

/-- error: a member or element that is not a pointer cannot be dereferenced -/
#guard_msgs in
i32 arrow_member(Mid m) {
  return m.in->m;
}

/-- error: a member or element that is not a pointer cannot be dereferenced -/
#guard_msgs in
void arrow_member_write(Outer *p) {
  p->mid->m = 1;
}

-- A local declared in a `switch` is gone after it: `p` is the parameter again.
i32 switch_shadow(V *p, i32 k) {
  switch (k) {
    case 0:
      i32 p = 1;
      k = p;
      break;
    default:
      break;
  }
  return p->x + k;
}

i32 switch_shadow_demo(void) {
  V v = (V){ .x = 5, .y = 0 };
  return switch_shadow(&v, 0) * 10 + switch_shadow(&v, 1);
}

#guard switch_shadow_demo == 6 * 10 + 6

/-! A call that writes something back is made before the expression it is in, so it cannot be
where C makes it only sometimes: in an arm of `?:`; nor, yet, in an array's length or an index of
an assignment's target; nor where there is nothing to write back to, a `case` label or a constant.
Each error says which, or else what is wrong with the argument. -/

u32 tick(void) { ticks += 1; return ticks; }
u32 bump_by(u32 *p, u32 k) { *p += k; return *p; }
u32 fill(u32 a[]) { a[0] = 1; return 0; }
u32 peek(const u32 *p) { return *p; }

/-- error: `tick` writes the static variable `ticks`, so a call of it cannot be in an arm of `?:`:
make the call in an `if` statement -/
#guard_msgs in
u32 call_in_arm(u32 c) { return c ? tick() : 0; }

/-- error: `bump_by` writes through its parameter `p`, so a call of it cannot be in an arm of `?:`:
make the call in an `if` statement -/
#guard_msgs in
u32 address_in_arm(u32 c) { u32 x = 0; return c ? bump_by(&x, 2) + c : 0; }

/-- error: a call passing an address, `&x`, cannot be in an arm of `?:`: make the call in an `if`
statement -/
#guard_msgs in
u32 read_in_arm(u32 c) { u32 x = 0; return c ? peek(&x) : 0; }

/-- error: `tick` writes the static variable `ticks`, so a call of it cannot be a `case` label,
which is a constant -/
#guard_msgs in
u32 call_in_case(u32 c) { switch (c) { case tick(): return 1; default: return 0; } }

-- The array's type and the function are declared apart, and each reports it.
/--
error: `fill` writes through its parameter `a`, so a call of it cannot be in an array's length:
make the call into a variable first
---
error: `fill` writes through its parameter `a`, so a call of it cannot be in an array's length:
make the call into a variable first
-/
#guard_msgs in
u32 call_in_length(void) { u32 a[2] = {0, 0}; u32 b[fill(a) + 1]; return 0; }

/-- error: `tick` writes the static variable `ticks`, so a call of it cannot be in the value of a
constant or an `enum`, which has nothing to write back to -/
#guard_msgs in
const u32 TICKED = tick();

/-- error: `fill` writes through its parameter `a`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 arg_not_array(u32 x) { return fill(x); }

/-- error: `bump_by` writes through its parameter `p`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
void arg_not_pointer(u32 x) { bump_by(x, 1); }

-- A literal, `NULL`, a cast or a call's result is no variable for the write to go back to, whatever
-- its type.
/-- error: `bump_by` writes through its parameter `p`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
void literal_arg(void) { bump_by(5, 1); }

/-- error: `fill` writes through its parameter `a`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 zero_arg(void) { return fill(0); }

/-- error: `bump_by` uses its parameter `p` only for what it points to, so the argument for it
cannot be `NULL` -/
#guard_msgs in
u32 null_arg(void) { return bump_by(NULL, 1); }

/-- error: `bump_by` writes through its parameter `p`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 cast_arg(u32 *p) { return bump_by((u32 *)p, 1); }

u32 *same_ptr(u32 *p) { return p; }

-- A call's result is no variable either, though the call that makes it is made first.
/-- error: `bump_by` writes through its parameter `p`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 result_arg(void) { u32 x = 0; return bump_by(same_ptr(&x), 1); }

/-- error: `bump_by` writes through its parameter `p`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 pointer_result_arg(u32 *p) { return bump_by(same_ptr(p), 1); }

/-- error: `bump_by` writes through its parameter `p`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 sum_arg(u32 *p) { return bump_by(p + 1, 1); }

-- On the right of `&&` or `||`, where the call is made only if the left does not decide.
/-- error: `bump_by` writes through its parameter `p`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 or_arg(u32 c, u32 x) { return c || bump_by(x, 1); }

/-- error: `fill` writes through its parameter `a`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 and_arg(u32 c, u32 x) { u32 r = c && fill(x); return r; }

/-- error: `bump_by` writes through its parameter `p`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 and_and_arg(u32 c, u32 x) { u32 y = 0; return c && bump_by(&y, 1) && bump_by(x, 1); }

/-- error: `bump_by` uses its parameter `p` only for what it points to, so the argument for it
cannot be `NULL` -/
#guard_msgs in
void and_null(u32 c) { c && bump_by(NULL, 1); }

-- An expression statement makes its calls first, as a `return` does.
u32 and_statement(u32 c) { u32 y = 0; c && bump_by(&y, 1); return y; }

#guard and_statement 1 == 1 && and_statement 0 == 0

-- So does a call that is the statement, for the calls in its arguments.
u32 same_val(u32 x) { return x; }
u32 nested_statement(void) { u32 y = 0; same_val(bump_by(&y, 1)); return y; }
u32 nested_read_statement(void) { u32 y = 0; same_val(peek(&y)); return y; }

#guard nested_statement == 1
#guard nested_read_statement == 0

-- A pointer in parentheses is the pointer.
u32 paren_arg(u32 *p) { return bump_by((p), 1); }
u32 paren_arg_demo(void) { u32 x = 1; u32 r = paren_arg(&x); return r * 10 + x; }

#guard paren_arg_demo == 2 * 10 + 2

/-- error: `bump_by` writes through its parameter `p`, so a call of it cannot be in an index of an
assignment's target: make the call into a variable first -/
#guard_msgs in
u32 call_in_target(void) { u32 x = 0; u32 a[4] = {0, 0, 0, 0}; a[bump_by(&x, 1)] = 2; return a[1]; }

/-- error: `tick` writes the static variable `ticks`, so a call of it cannot be in an index of an
assignment's target: make the call into a variable first -/
#guard_msgs in
u32 static_call_in_target(void) { u32 a[4] = {0, 0, 0, 0}; a[tick()] = 2; return a[1]; }

/-- error: `fill` writes through its parameter `a`, so a call of it cannot be in an index of an
assignment's target: make the call into a variable first -/
#guard_msgs in
u32 array_call_in_target(void) {
  u32 b[2] = {0, 0};
  u32 a[4] = {0, 0, 0, 0};
  a[fill(b)] = 2;
  return a[1];
}

-- `(x) - f(&y)` parses as a cast and as a difference; as a value, its call is made first all the
-- same.
u32 call_in_difference(u32 x) {
  u32 y = 0;
  u32 r = (x) - bump_by(&y, 1);
  return r + y * 10;
}

#guard call_in_difference 5 == 4 + 10

-- A `while`'s condition makes its calls at the top of each iteration.
u32 call_in_while(void) {
  u32 x = 0;
  u32 n = 0;
  while (bump_by(&x, 2) < 7) n += 1;
  return n * 10 + x;
}

#guard call_in_while == 3 * 10 + 8

-- A `for`'s condition makes its calls before each test of it, after the steps, `continue` or not.
u32 call_in_for(void) {
  u32 x = 0;
  u32 n = 0;
  for (u32 i = 0; bump_by(&x, 2) < 7; i += 1) n += i + 1;
  return n * 10 + x;
}

#guard call_in_for == 6 * 10 + 8

u32 call_in_for_continue(void) {
  u32 x = 0;
  u32 n = 0;
  for (u32 i = 0; bump_by(&x, 1) < 5; i += 1) {
    if (i == 1) continue;
    n += 1;
  }
  return n * 10 + x;
}

#guard call_in_for_continue == 3 * 10 + 5

-- A `do`-`while`'s condition makes its calls after each iteration, and at a `continue`; it reads
-- the `x` around the loop, not the body's.
u32 call_in_do(void) {
  u32 x = 0;
  u32 n = 0;
  do {
    u32 x = 100;
    n += x - 99;
  } while (bump_by(&x, 2) < 7);
  return n * 10 + x;
}

#guard call_in_do == 4 * 10 + 8

u32 call_in_do_continue(void) {
  u32 x = 0;
  u32 n = 0;
  do {
    n += 1;
    if (n == 12) continue;
    n += 10;
  } while (bump_by(&x, 2) < 7);
  return n * 10 + x;
}

#guard call_in_do_continue == 34 * 10 + 8

-- A `switch`'s value makes its calls first, even where only `default` is left to run.
u32 call_in_switch(void) {
  u32 x = 0;
  switch (bump_by(&x, 2)) {
    case 2: return x * 10 + 1;
    default: return 0;
  }
}

#guard call_in_switch == 21

u32 call_in_default_switch(void) {
  u32 x = 0;
  switch (bump_by(&x, 3)) { default: break; }
  return x;
}

#guard call_in_default_switch == 3

/-! A number passed where the callee writes through a pointer is an error beside a reference
argument too, which makes the call take its arguments by reference, as is a struct passed where it
takes a pointer to one. -/

void add_to(u32 *a, u32 *b) { *a += 1; *b += 1; }
u32 bump_tick(u32 *p) { ticks += 1; *p += 1; return *p; }
void fill_both(u32 a[], u32 *p) { a[0] = 1; *p = 2; }
i32 scale_tick(V *p) { ticks += 1; p->x *= 2; return p->x; }

/-- error: `add_to` writes through its parameter `b`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 scalar_beside_address(u32 x) { u32 y = 0; add_to(&y, x); return x; }

/-- error: `add_to` writes through its parameter `b`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 literal_beside_address(void) { u32 y = 0; add_to(&y, 5); return y; }

void add_sizes(size_t *a, ssize_t *b) { *a += 1; *b += 1; }

/-- error: `add_sizes` writes through its parameter `b`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
ssize_t ssize_beside_address(ssize_t x) { size_t y = 0; add_sizes(&y, x); return x; }

/-- error: `add_sizes` writes through its parameter `a`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
size_t size_beside_address(size_t x) { ssize_t y = 0; add_sizes(x, &y); return x; }

/-- error: `bump_tick` writes through its parameter `p`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 scalar_beside_static(u32 x) { bump_tick(x); return x; }

/-- error: `fill_both` writes through its parameter `a`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 scalar_for_array(u32 x) { u32 y = 0; fill_both(x, &y); return y; }

/-- error: `scale_tick` writes through its parameter `p`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
i32 struct_for_pointer(void) { V v = { 1, 2 }; scale_tick(v); return v.x; }

-- A pointer parameter is passed on by reference, beside an address or a static variable.
u32 pass_on(u32 *p) {
  u32 x = 1;
  add_to(&x, p);
  bump_tick(p);
  return x * 10 + *p;
}

u32 pass_on_demo(void) {
  u32 y = 1;
  u32 r = pass_on(&y);
  return r * 10 + y;
}

-- It takes `ticks` and returns it with its result.
#guard pass_on_demo 0 == ((2 * 10 + 3) * 10 + 3, 1)

/-! A member passed without `&` is taken out of its struct and written back, as a pointer or an
array member is; a number or a struct member there is an error, as in C. -/

void inc(u32 *b) { *b += 1; }
void set_m(Mid *p) { p->m = 1; }
void first_x(V a[], u32 *p) { a[0].x = 1; *p = 2; }

/-- error: `add_to` writes through its parameter `b`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 member_beside_address(Shape s) { u32 y = 0; add_to(&y, s.count); return s.count; }

/-- error: `inc` writes through its parameter `b`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 member_alone(Shape s) { inc(s.count); return s.count; }

/-- error: `inc` writes through its parameter `b`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
u32 member_through_pointer(Shape *p) { inc(p->count); return p->count; }

/-- error: `set_m` writes through its parameter `p`, so the argument for it must be an array or
pointer variable, a member or element of one, or an address, `&x`, for the write to go back to -/
#guard_msgs in
i32 struct_member(Outer o) { set_m(o.mid); return o.mid.m; }

-- An array member is written back, beside an address.
u32 member_array(Shape s) {
  u32 y = 0;
  first_x(s.points, &y);
  return (u32)s.points[0].x * 10 + y;
}

#guard member_array default == 1 * 10 + 2

/-! `NULL` where the callee uses the parameter only for what it points to is an error: there is no
object to pass. A parameter the callee compares with `NULL` is a pointer, which holds it, and a call
passing `NULL` for every pointer it writes through has nothing to write back. -/

/-- error: `add_to` uses its parameter `b` only for what it points to, so the argument for it cannot
be `NULL` -/
#guard_msgs in
u32 null_beside_address(void) { u32 y = 0; add_to(&y, NULL); return y; }

/-- error: `inc` uses its parameter `b` only for what it points to, so the argument for it cannot be
`NULL` -/
#guard_msgs in
u32 null_alone(void) { inc((NULL)); return 0; }

/-- error: `scale_tick` uses its parameter `p` only for what it points to, so the argument for it
cannot be `NULL` -/
#guard_msgs in
i32 null_for_struct(void) { return scale_tick(NULL); }

-- Where the callee only reads through the parameter too, and a pointer holding `NULL` reads zero.
i32 sum_v(const V *p) { return p->x + p->y; }

/-- error: `peek` uses its parameter `p` only for what it points to, so the argument for it cannot
be `NULL` -/
#guard_msgs in
u32 null_read(void) { return peek(NULL); }

/-- error: `sum_v` uses its parameter `p` only for what it points to, so the argument for it cannot
be `NULL` -/
#guard_msgs in
i32 null_read_struct(void) { u32 x = 1; return sum_v((NULL)) + (i32)peek(&x); }

-- In a recursive call, which sees only the function's type as expected.
/-- error: `walk_back` uses its parameter `p` only for what it points to, so the argument for it
cannot be `NULL` -/
#guard_msgs in
u32 walk_back(const u32 *p, u32 n) { if (n == 0) return *p; return walk_back(NULL, n - 1); }

-- A parameter C declares as a value is not one used through a pointer.
u32 idv(u32 x) { return x; }

/-- error: `idv` takes its parameter `x` as a value, not a pointer, so the argument for it cannot be
`NULL` -/
#guard_msgs in
u32 null_for_value(void) { return idv(NULL); }

u32 null_held(void) {
  u32 *p = NULL;
  return peek(p) * 10 + peek((u32 *)NULL) + 1;
}

#guard null_held == 1

void maybe_set(u32 *a, u32 *p) { *a = 2; if (p != NULL) *p = 1; }
u32 maybe_mid(Mid *p) { if (!p) return 7; p->m = 1; return 1; }
u32 maybe_tick(u32 *p) { ticks += 1; if (p) *p = 1; return ticks; }

u32 null_tested(void) {
  u32 y = 0;
  maybe_set(&y, NULL);
  maybe_mid(NULL);
  return y * 10 + maybe_mid(NULL) + (maybe_mid(NULL) == 7 ? 100 : 0);
}

#guard null_tested == 2 * 10 + 7 + 100

u32 null_tested_tick(void) { return maybe_tick(NULL); }

#guard null_tested_tick 4 == (5, 5)

/-! `NULL` for an array parameter is an empty array, as C passes none with a length of zero. -/

void heap_fill(u32 *a, u32 n) { if (n) a[0] = 1; }
u32 heap_sum(const u32 a[], u32 n) { u32 s = 0; for (u32 i = 0; i < n; i += 1) s += a[i]; return s; }
u32 heap_fill_sum(u32 *a, u32 n) { if (n) a[0] = 1; return n ? a[0] : 5; }

u32 null_for_array(void) {
  heap_fill(NULL, 0);
  u32 y = heap_fill_sum(NULL, 0);
  return heap_sum(NULL, 0) + y * 10 + heap_fill_sum(NULL, 0);
}

#guard null_for_array == 5 * 10 + 5

void byte_fill(uint8_t *a, u32 n) { if (n) a[0] = 1; }
i32 xs_sum(const V a[], u32 n) { i32 s = 0; for (u32 i = 0; i < n; i += 1) s += a[i].x; return s; }
void copy_first(const u32 a[], u32 *b, u32 n) { b[0] = n ? a[0] : 9; }

u32 null_beside_array(void) {
  u32 b[2] = {0, 0};
  byte_fill(NULL, 0);
  copy_first(NULL, b, 0);
  return b[0] + (u32)xs_sum(NULL, 0);
}

#guard null_beside_array == 9
