module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! `typedef`: type names without `struct`. -/

-- For `lean struct`, `lean union` and `c!(...)`.
open CStyle.Ext.Lean

typedef uint32_t u32;
typedef int32_t i32;

typedef struct {
  i32 x;
  i32 y;
} Vec2;

typedef struct Seg_tag {
  Vec2 a;
  Vec2 b;
  u32 color;
} Segment;

typedef struct __attribute__((packed)) {
  uint8_t mode : 3;
  bool on : 1;
} Ctrl;

typedef struct Ctrl2_tag {
  uint8_t mode : 3;
  uint16_t level;
} __attribute__((packed)) Ctrl2;

typedef enum { RED, GREEN, BLUE } Color;

typedef struct {
  Color c;
  Vec2 points[3];
} Shape;

Vec2 add(Vec2 p, Vec2 q) {
  return (Vec2){ .x = p.x + q.x, .y = p.y + q.y };
}

u32 length2(Segment s) {
  i32 dx = s.b.x - s.a.x;
  i32 dy = s.b.y - s.a.y;
  return (u32)(dx * dx + dy * dy);
}

-- `(x) - y` is a subtraction when `x` is a variable, a cast of `-y` when it names a type.
u32 minus(u32 x, u32 y) {
  return (x) - y;
}

i32 negate_cast(u32 v) {
  return (i32) - (i32)v;
}

-- The tag names the same type as the typedef.
struct Seg_tag shift(struct Seg_tag s) {
  s.a.x += 1;
  return s;
}

#guard (add (c!((Vec2){ .x = 1, .y = 2 })) (c!((Vec2){ .x = 3, .y = 4 }))).y == 6
#guard minus 10 3 == 7
#guard negate_cast 5 == -5
#guard length2 c!((Segment){ .b = (Vec2){ .x = 3, .y = 4 } }) == 25
#guard (shift default).a.x == 1

theorem add_x (p q : Vec2) : (add p q).x = p.x + q.x := by simp [add]
u32 mixed(u32 x, u32 y, u32 z) { return (x) - y * z; }
#guard mixed 20 3 4 == 8
i32 typed(u32 y) { return (i32) - (i32)y * 2; }
#guard typed 3 == -6

-- `(s.b.x) & s.b.y` is a bitwise and of two members, here and as a call's argument.
i32 masked(i32 v) { return v; }
i32 member_and(Segment s) { return ((s.b.x) & s.b.y) + masked((s.a.x) & s.a.y); }
#guard member_and c!((Segment){ .a = (Vec2){ .x = 6, .y = 3 }, .b = (Vec2){ .x = 12, .y = 10 } }) == 10
-- Where `x` names a type, `(x) - y * z` stays a cast of `-y` times `z`.
i32 typed_product(i32 y, i32 z) { return (i32) - y * z + (i32)((u32) - (u32)y * (u32)z); }
#guard typed_product 3 4 == -24

/-- Generated lemmas and extensionality work through typedefs, including nested ones. -/
theorem shift_b (s : Segment) : (shift s).b = s.b := by simp [shift]

theorem shape_eq_iff (a b : Shape) : a = b ↔ a.c = b.c ∧ a.points = b.points := Shape.ext_iff

-- `typedef lean struct`: a Lean structure, named by the typedef and by `struct Tag`.
typedef lean struct Pt {
  int32_t x;
  int32_t xs[];
} LPoint;

static int32_t lean_point() {
  LPoint p = {3};
  struct Pt q = p;
  q.x += 1;
  return q.x;
}

#guard lean_point == 4

/-! Types are spelled as C spells them: a tag with its keyword, a `typedef` name without. -/

/-- error: write `struct Pt`: `Pt` is a struct tag, not a `typedef` name -/
#guard_msgs in
static int32_t bare_tag(Pt p) { return p.x; }

/-- error: `LPoint` is a `typedef` name: write `LPoint` without `struct` -/
#guard_msgs in
static int32_t keyword_typedef(struct LPoint p) { return p.x; }

/-! `__attribute__((packed))` packs where GCC and Clang do: after `struct` or `union`, or after the
closing brace. Where they ignore it, it is an error rather than ignored or applied silently. -/

#guard CStyle.sizeOf Ctrl == 1
#guard CStyle.sizeOf Ctrl2 == 3

/-- error: GCC and Clang ignore `packed` here; write it after `struct` or `union`, or after the closing brace -/
#guard_msgs in
typedef struct {
  uint8_t a;
  uint32_t b;
} Late __attribute__((packed));

/-- error: GCC and Clang ignore `packed` here; write it after `struct` or `union`, or after the closing brace -/
#guard_msgs in
typedef __attribute__((packed)) struct {
  uint8_t a;
  uint32_t b;
} Early;

/-- error: GCC and Clang ignore `packed` here; write it after `struct` or `union`, or after the closing brace -/
#guard_msgs in
__attribute__((packed)) typedef struct {
  uint8_t a;
  uint32_t b;
} First;

/-- error: GCC and Clang ignore `packed` here; write it after `struct` or `union`, or after the closing brace -/
#guard_msgs in
__attribute__((packed)) struct Before {
  uint8_t a;
  uint32_t b;
};

/-- error: `__attribute__((aligned))` is not supported: the only attribute is `packed` -/
#guard_msgs in
struct Aligned {
  uint8_t a;
} __attribute__((aligned(8)));

/-- error: `__attribute__((may_alias))` is not supported: the only attribute is `packed` -/
#guard_msgs in
typedef union __attribute__((packed, may_alias)) {
  uint8_t a;
} Alias;

/-- error: `packed` takes no arguments -/
#guard_msgs in
struct __attribute__((packed(1))) Arg {
  uint8_t a;
};

/-- error: a struct with pointers or `T xs[]` cannot be packed -/
#guard_msgs in
struct __attribute__((packed)) Node {
  uint8_t a;
  struct Node *next;
};
