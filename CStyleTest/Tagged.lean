module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Tagged unions: a value is one of several variants, and `switch` says which. -/

lean tagged union Shape {
  Circle { double r; };
  Rect { double w; double h; };
  Empty;
};

static double area(Shape s) {
  switch (s) {
    case Circle: return 3.0 * s.Circle.r * s.Circle.r;
    case Rect: return s.Rect.w * s.Rect.h;
    case Empty: return 0.0;
  }
  return 0.0;
}

static Shape grow(Shape s) {
  if (s.tag == 1) {
    s.Rect.w += 1.0;
  }
  return s;
}

static double make() {
  Shape c = (Shape){ .Circle = { .r = 2.0 } };
  Shape r = (Shape){ .Rect = { .w = 2.0, .h = 3.0 } };
  Shape e = (Shape){ .Circle = { .r = 1.0 } };
  e.Rect.h = 5.0;
  return area(c) + area(grow(r)) + area(e);
}

#guard make == 12.0 + 9.0 + 0.0

lean tagged union Token {
  Num { int64_t value; };
  Op { char symbol; };
};

static int64_t eval_op(Token a, Token op, Token b) {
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
  Shape s = { .Rect = { .w = 4.0, .h = 0.5 } };
  struct Outer o = { .inner = { .b = 7 }, .n = 3 };
  return (int)s.Rect.w + (int)o.inner.b + (int)o.n + (int)o.inner.a;
}

#guard nested == 14
