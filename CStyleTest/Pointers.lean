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

theorem scale_x (v : V) (k : i32) : (scale v k).2.x = v.x * k := by
  simp [scale]
