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

typedef struct { i32 m; u32 b : 3; u32 c : 5; } Inner;
typedef struct { i32 m; Inner in; } Mid;
typedef struct { Mid mid; Inner ins[2]; } Outer;

void set_i32(i32 *q, i32 v) { *q = v; }

void nested(Outer *p, Mid xs[], u32 i) {
  p->mid.in.m = 5;
  p->mid.in.m += 2;
  p->mid.in.b = 6;
  p->mid.in.c = 9;
  p->mid.in.b += 3;
  (*p).mid.m = 4;
  (*p).mid.in.m -= 1;
  p->ins[1].m = 8;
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
  u32 c = o.mid.in.c;
  return a * 10000000 + b * 100000 + bits * 10000 + c * 1000 + (u32)o.mid.m * 100
    + (u32)o.ins[1].m * 10 + (u32)(xs[1].in.m - 28 + xs[0].in.m);
}

-- a = 5 + 2 - 1 = 6; b = 12; in.b = (6 + 3) % 8 = 1; in.c = 9; mid.m = 4; ins[1].m = 8;
-- xs[1].in.m = 30, xs[0].in.m = 2
#guard nested_demo == 6 * 10000000 + 12 * 100000 + 1 * 10000 + 9 * 1000 + 4 * 100 + 8 * 10 + 4

theorem nested_in_m (o : Outer) (xs : Array Mid) :
    (nested o xs 1).2.1.mid.in.m = 6 := by
  simp [nested]; decide

theorem scale_x (v : V) (k : i32) : (scale v k).2.x = v.x * k := by
  simp [scale]
