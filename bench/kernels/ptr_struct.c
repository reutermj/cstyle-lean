//@ n=20000000
//@ desc=32-byte structs updated through pointers to array elements
typedef struct {
  double x;
  double y;
  double vx;
  double vy;
} Body;

static void step(Body *b, double dt) {
  b->x += b->vx * dt;
  b->y += b->vy * dt;
  if (b->x < 0.0 || b->x > 100.0) {
    b->vx = -b->vx;
  }
  if (b->y < 0.0 || b->y > 100.0) {
    b->vy = -b->vy;
  }
}

static double speed2(Body *b) {
  return b->vx * b->vx + b->vy * b->vy;
}

static uint64_t run(uint64_t n) {
  Body bodies[16];
  for (uint32_t i = 0; i < 16; i += 1) {
    bodies[i].x = (double)i * 6.0;
    bodies[i].y = (double)(i * 7 % 16) * 6.0;
    bodies[i].vx = (double)(i % 5) - 2.0;
    bodies[i].vy = (double)(i % 3) - 1.0;
  }
  double acc = 0.0;
  for (uint64_t r = 0; r < n; r += 1) {
    for (uint32_t j = 0; j < 16; j += 1) {
      step(&bodies[j], 0.01);
    }
    acc += speed2(&bodies[(uint32_t)(r & 15)]);
  }
  for (uint32_t w = 0; w < 16; w += 1) {
    acc += bodies[w].x + bodies[w].y;
  }
  return (uint64_t)(acc * 1000.0);
}
