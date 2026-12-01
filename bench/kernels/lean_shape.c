//@ n=200000000
//@ desc=tagged union (lean union: a Lean inductive) built and dispatched with switch
lean union Shape {
  Circle { double r; };
  Rect { double w; double h; };
  Square { double side; };
};

static double area(union Shape s) {
  switch (s) {
    case Circle: return 3.0 * s.Circle.r * s.Circle.r;
    case Rect: return s.Rect.w * s.Rect.h;
    case Square: return s.Square.side * s.Square.side;
  }
  return 0.0;
}

static uint64_t run(uint64_t n) {
  double acc = 0.0;
  for (uint64_t i = 0; i < n; i++) {
    double v = (double)(i & 15);
    double a = 0.0;
    if ((i & 3) == 0) {
      union Shape s = { .Circle = { .r = v } };
      a = area(s);
    } else if ((i & 3) == 1) {
      union Shape s = { .Rect = { .w = v, .h = 2.0 } };
      a = area(s);
    } else {
      union Shape s = { .Square = { .side = v } };
      a = area(s);
    }
    acc += a;
  }
  return (uint64_t)acc;
}
