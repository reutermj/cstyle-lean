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
packed union Loose {
  uint16_t half;
  uint8_t three[3];
};

struct Holder {
  uint8_t tag;
  union Loose l;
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

static double word() {
  Word w = { .d = 2.5 };
  return w.d;
}

#guard pun == 0x3f800000
#guard low_byte == 0x44
#guard tagged == -4
#guard big == 1
#guard word == 2.5

/-! A member reads back what was written; a union nested in a struct is a member like any other. -/

theorem value_u (v : Value) (x : uint32_t) : (v.modify_u fun _ => x).u = x := by simp
theorem value_f (v : Value) (x : float) : (v.modify_f fun _ => x).f = x := by simp
theorem tagged_v (t : Tagged) (v : Value) : (t.modify_v fun _ => v).v = v := by simp
theorem tagged_kind (t : Tagged) (v : Value) : (t.modify_v fun _ => v).kind = t.kind := by simp
theorem big_head (b : Big) (x : uint64_t) : (b.modify_head fun _ => x).head = x := by simp
