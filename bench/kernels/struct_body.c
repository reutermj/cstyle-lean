//@ n=200000000
//@ desc=32-byte struct of 4 doubles updated by value
struct Body {
  double x;
  double y;
  double vx;
  double vy;
};

static struct Body step(struct Body b, double dt) {
  b.x += b.vx * dt;
  b.y += b.vy * dt;
  b.vy -= b.vx * dt;
  return b;
}

static uint64_t run(uint64_t n) {
  struct Body b = { .vx = 1.0, .vy = 2.0 };
  double dt = 1.0 / (double)n;
  for (uint64_t i = 0; i < n; i += 1) {
    b = step(b, dt);
  }
  return (uint64_t)((b.x + b.y) * 1000000.0);
}
