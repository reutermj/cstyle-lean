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
