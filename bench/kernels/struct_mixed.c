//@ n=200000000
//@ desc=24-byte struct with double, uint32, bool, int16 members
struct Particle {
  double x;
  double v;
  uint32_t hits;
  bool alive;
  int16_t charge;
};

static struct Particle advance(struct Particle p, double dt) {
  p.x += p.v * dt;
  if (p.x > 1.0) {
    p.x -= 1.0;
    p.hits += 1;
    p.charge = (int16_t)(p.charge + 1);
  }
  p.alive = p.hits < 1000000000;
  return p;
}

static uint64_t run(uint64_t n) {
  struct Particle p = { .v = 3.0, .alive = true };
  double dt = 1.0 / 1024.0;
  for (uint64_t i = 0; i < n; i += 1) {
    p = advance(p, dt);
  }
  return (uint64_t)p.hits + (uint64_t)(uint16_t)p.charge + (p.alive ? 1 : 0);
}
