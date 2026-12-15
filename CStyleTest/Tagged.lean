module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Tagged unions: a value is one of several variants, and `switch` says which. -/

-- For `lean struct`, `lean union` and `c!(...)`.
open CStyle.Ext.Lean

lean union Shape {
  Circle { double r; };
  Rect { double w; double h; };
  Empty;
};

static double area(union Shape s) {
  switch (s) {
    case Circle: return 3.0 * s.Circle.r * s.Circle.r;
    case Rect: return s.Rect.w * s.Rect.h;
    case Empty: return 0.0;
  }
  return 0.0;
}

static union Shape grow(union Shape s) {
  if (s.tag == 1) {
    s.Rect.w += 1.0;
  }
  return s;
}

static double make() {
  union Shape c = (union Shape){ .Circle = { .r = 2.0 } };
  union Shape r = (union Shape){ .Rect = { .w = 2.0, .h = 3.0 } };
  union Shape e = (union Shape){ .Circle = { .r = 1.0 } };
  e.Rect.h = 5.0;
  return area(c) + area(grow(r)) + area(e);
}

#guard make == 12.0 + 9.0 + 0.0

lean union Token {
  Num { int64_t value; };
  Op { char symbol; };
};

static int64_t eval_op(union Token a, union Token op, union Token b) {
  int64_t x = a.Num.value;
  int64_t y = b.Num.value;
  switch (op) {
    case Num: return 0;
    default:
      if (op.Op.symbol == '+') return x + y;
      return x * y;
  }
}

#guard eval_op ((default : Token).modify_Num fun _ => { value := 6 })
  (.ofOp { symbol := 42 }) (.ofNum { value := 7 }) == 42

/-! Proofs see an inductive type: `cases` gives one goal per variant. -/

theorem grow_tag (s : Shape) : (grow s).tag = s.tag := by
  cases s <;> simp [grow]

theorem token_eq (n : Token.Num.Payload) : (Token.ofNum n).Num = n := by simp

-- Nested designated initializers, in a declaration and for structs with C's layout.
struct Inner {
  uint8_t a;
  uint16_t b;
};

struct Outer {
  struct Inner inner;
  uint32_t n;
};

static int nested() {
  union Shape s = { .Rect = { .w = 4.0, .h = 0.5 } };
  struct Outer o = { .inner = { .b = 7 }, .n = 3 };
  return (int)s.Rect.w + (int)o.inner.b + (int)o.n + (int)o.inner.a;
}

#guard nested == 14

/-! Tagged unions with C's layout: each variant is a struct that starts with the tag. -/

-- A 2-bit tag sharing its word with 62-bit members: 8 bytes in all.
tagged union Value {
  uint64_t tag : 2;
  Int { int64_t v : 62; };
  Ptr { uint64_t addr : 62; };
  Nil;
};

-- Without a tag line the tag is a `uint8_t`.
tagged union Item {
  Circle { double r; };
  Pair { uint8_t a; uint32_t b; };
};

static int64_t get(union Value x) {
  switch (x) {
    case Int: return x.Int.v;
    case Ptr: return (int64_t)x.Ptr.addr;
    default: return 0;
  }
}

static int64_t values() {
  union Value a = { .Int = { .v = -5 } };
  union Value b = { .Ptr = { .addr = 7 } };
  union Value c = { .tag = Value_Nil_tag };
  return get(a) + get(b) + get(c) + (int64_t)b.tag;
}

static uint32_t items() {
  union Item i = { .Pair = { .a = 3, .b = 40 } };
  uint32_t n = i.Pair.b + (uint32_t)i.Pair.a + (uint32_t)i.tag;
  i.Circle.r = 1.0;
  return n;
}

#guard values == -5 + 7 + 0 + 1
#guard items == 44
#guard CStyle.sizeOf Value == 8
#guard CStyle.sizeOf Item == 16

/-- Writing a variant sets the tag to the variant's own. -/
theorem value_tag (s : Value) (p : Value.Int.Payload) : (s.modify_Int fun _ => p).tag = p.tag := by simp
theorem item_tag (s : Item) (p : Item.Pair.Payload) : (s.modify_Pair fun _ => p).tag = p.tag := by simp

-- Variants without members only: a `lean union`, not a C union of unnamed members.
lean union Light {
  Red;
  Green;
};

static int go(union Light l) {
  switch (l) {
    case Green: return 1;
    default: return 0;
  }
}

#guard go .ofGreen == 1 && go .ofRed == 0

-- Both kinds of tagged union can be declared with `typedef`; a tag names the same type.
typedef lean union {
  Some { int32_t value; };
  None;
} Maybe;

typedef tagged union Cell {
  uint32_t tag : 1;
  Full { uint32_t n : 31; };
  Empty;
} Slot;

static int32_t unwrap(Maybe m) {
  switch (m) {
    case Some: return m.Some.value;
    default: return -1;
  }
}

static uint32_t count(Slot s) {
  if (s.tag == Slot_Full_tag) return s.Full.n;
  return 0;
}

static uint32_t slots() {
  union Cell a = { .Full = { .n = 9 } };
  Slot b = { .tag = Slot_Empty_tag };
  return count(a) + count(b);
}

#guard unwrap (.ofSome { value := 4 }) == 4 && unwrap .ofNone == -1
#guard slots == 9
#guard CStyle.sizeOf Slot == 4
