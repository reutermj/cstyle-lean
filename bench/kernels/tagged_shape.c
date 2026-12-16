//@ n=200000000
//@ desc=tagged union (a union of structs that each start with the tag) built and dispatched with switch
enum shape_tag { SHAPE_CIRCLE, SHAPE_RECT, SHAPE_SQUARE };

struct shape_circle {
  uint8_t tag;
  double r;
};

struct shape_rect {
  uint8_t tag;
  double w;
  double h;
};

struct shape_square {
  uint8_t tag;
  double side;
};

union shape {
  uint8_t tag;
  struct shape_circle circle;
  struct shape_rect rect;
  struct shape_square square;
};

static double area(union shape s) {
  switch (s.tag) {
    case (uint8_t)SHAPE_CIRCLE: return 3.0 * s.circle.r * s.circle.r;
    case (uint8_t)SHAPE_RECT: return s.rect.w * s.rect.h;
    case (uint8_t)SHAPE_SQUARE: return s.square.side * s.square.side;
  }
  return 0.0;
}

static uint64_t run(uint64_t n) {
  double acc = 0.0;
  for (uint64_t i = 0; i < n; i += 1) {
    double v = (double)(i & 15);
    double a = 0.0;
    if ((i & 3) == 0) {
      union shape s = { .circle = { .tag = (uint8_t)SHAPE_CIRCLE, .r = v } };
      a = area(s);
    } else if ((i & 3) == 1) {
      union shape s = { .rect = { .tag = (uint8_t)SHAPE_RECT, .w = v, .h = 2.0 } };
      a = area(s);
    } else {
      union shape s = { .square = { .tag = (uint8_t)SHAPE_SQUARE, .side = v } };
      a = area(s);
    }
    acc += a;
  }
  return (uint64_t)acc;
}
