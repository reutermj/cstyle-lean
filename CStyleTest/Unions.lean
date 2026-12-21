module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Unions: every member starts at the first byte, so writing one reinterprets the others. -/

union Value {
  uint32_t u;
  int32_t i;
  float f;
  uint8_t bytes[4];
};

typedef union {
  uint64_t bits;
  double d;
  bool flag;
} Word;

struct Tagged {
  uint8_t kind;
  union Value v;
};

-- Over 8 bytes, stored in a `ByteArray`.
union Big {
  uint8_t raw[12];
  uint64_t head;
};

-- Packed: byte aligned, so it adds no padding to a struct.
union __attribute__((packed)) Loose {
  uint16_t half;
  uint8_t three[3];
};

struct Holder {
  uint8_t tag;
  union Loose l;
};

-- A bit field wider than the other members: the conversion copies both bytes it touches.
union Bits {
  uint32_t b : 12;
  uint8_t c;
};

union Bits16 {
  uint8_t c;
  uint16_t b : 12;
};

-- Only a bit field: the union's bits end within its one byte.
union Only {
  uint8_t b : 4;
};

-- Its lemmas read the members through the union's copy.
struct HoldsBits {
  uint8_t tag;
  union Bits u;
  uint8_t tail;
};

static uint32_t pun() {
  union Value v = {0};
  v.f = 1.0f;
  return v.u;
}

static uint8_t low_byte() {
  union Value v = {};
  v.u = 0x11223344;
  return v.bytes[0];
}

static int32_t tagged() {
  struct Tagged t = {};
  t.kind = 1;
  t.v.i = -5;
  return t.v.i + (int32_t)t.kind;
}

static uint64_t big() {
  union Big b = {};
  b.raw[0] = 1;
  b.raw[9] = 2;
  return b.head;
}

static uint8_t bits_low() {
  union Bits u = {};
  u.b = 0xabc;
  return u.c;
}

static uint16_t bits16() {
  union Bits16 u = {};
  u.c = 0x12;
  u.b = u.b + 0x300;
  return u.b;
}

static uint8_t only() {
  union Only u = {};
  u.b = 0x1f;
  return u.b;
}

static uint32_t holds_bits() {
  struct HoldsBits h = { .tag = 1, .tail = 2 };
  h.u.b = 0xabc;
  return h.u.b + (uint32_t)h.u.c + (uint32_t)h.tag + (uint32_t)h.tail;
}

static double word() {
  Word w = { .d = 2.5 };
  return w.d;
}

#guard pun == 0x3f800000
#guard low_byte == 0x44
#guard tagged == -4
#guard big == 1
#guard word == 2.5
#guard bits_low == 0xbc
#guard bits16 == 0x312
#guard only == 0xf
#guard holds_bits == 0xabc + 0xbc + 1 + 2

/-! A member reads back what was written; a union nested in a struct is a member like any other. -/

theorem value_u (v : Value) (x : uint32_t) : (v.modify_u fun _ => x).u = x := by simp
theorem value_f (v : Value) (x : float) : (v.modify_f fun _ => x).f = x := by simp
theorem tagged_v (t : Tagged) (v : Value) : (t.modify_v fun _ => v).v = v := by simp
theorem tagged_kind (t : Tagged) (v : Value) : (t.modify_v fun _ => v).kind = t.kind := by simp
theorem big_head (b : Big) (x : uint64_t) : (b.modify_head fun _ => x).head = x := by simp

/-! A tagged union in plain C: an enum says which member of the union holds the value, and
`switch` on it reads that member. -/

enum shape_kind { SHAPE_CIRCLE, SHAPE_RECT, SHAPE_EMPTY };

struct shape_circle {
  int32_t r;
};

struct shape_rect {
  int32_t w;
  int32_t h;
};

union shape_data {
  struct shape_circle circle;
  struct shape_rect rect;
};

struct shape {
  enum shape_kind kind;
  union shape_data u;
};

static struct shape make_rect(int32_t w, int32_t h) {
  struct shape s = { .kind = SHAPE_RECT, .u = { .rect = { .w = w, .h = h } } };
  return s;
}

static int32_t area(struct shape s) {
  switch (s.kind) {
    case SHAPE_CIRCLE: return 3 * s.u.circle.r * s.u.circle.r;
    case SHAPE_RECT: return s.u.rect.w * s.u.rect.h;
    default: return 0;
  }
}

static int32_t areas() {
  struct shape c = { .kind = SHAPE_CIRCLE, .u = { .circle = { .r = 2 } } };
  struct shape e = { .kind = SHAPE_EMPTY };
  return area(c) + area(make_rect(2, 5)) + area(e);
}

#guard areas == 12 + 10 + 0

/-- `switch` takes the case the enum names, which reads the member that was written. -/
theorem area_rect (w h : int32_t) : area (make_rect w h) = w * h := by
  simp [area, make_rect]
