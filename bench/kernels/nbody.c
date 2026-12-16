//@ n=1000000
//@ desc=gravity simulation of 16 bodies: an array of structs of doubles, pairwise forces
typedef struct {
  double x;
  double y;
  double z;
  double vx;
  double vy;
  double vz;
  double mass;
} Body;

static void advance(Body bodies[], uint32_t count, double dt) {
  for (uint32_t i = 0; i < count; i += 1) {
    for (uint32_t j = i + 1; j < count; j += 1) {
      double dx = bodies[i].x - bodies[j].x;
      double dy = bodies[i].y - bodies[j].y;
      double dz = bodies[i].z - bodies[j].z;
      double d2 = dx * dx + dy * dy + dz * dz + 0.01;
      double mag = dt / (d2 * d2);
      double mi = bodies[i].mass * mag;
      double mj = bodies[j].mass * mag;
      bodies[i].vx -= dx * mj;
      bodies[i].vy -= dy * mj;
      bodies[i].vz -= dz * mj;
      bodies[j].vx += dx * mi;
      bodies[j].vy += dy * mi;
      bodies[j].vz += dz * mi;
    }
  }
  for (uint32_t k = 0; k < count; k += 1) {
    bodies[k].x += dt * bodies[k].vx;
    bodies[k].y += dt * bodies[k].vy;
    bodies[k].z += dt * bodies[k].vz;
  }
}

static double energy(const Body bodies[], uint32_t count) {
  double e = 0.0;
  for (uint32_t i = 0; i < count; i += 1) {
    e += 0.5 * bodies[i].mass * (bodies[i].vx * bodies[i].vx + bodies[i].vy * bodies[i].vy + bodies[i].vz * bodies[i].vz);
  }
  return e;
}

static uint64_t run(uint64_t n) {
  Body bodies[16];
  for (uint32_t i = 0; i < 16; i += 1) {
    double f = (double)i;
    bodies[i].x = f * 1.3;
    bodies[i].y = f * 0.7 - 3.0;
    bodies[i].z = (double)(i % 4) * 2.1;
    bodies[i].vx = 0.0;
    bodies[i].vy = (double)(i % 3) * 0.1;
    bodies[i].vz = 0.0;
    bodies[i].mass = 1.0 + (double)(i % 5) * 0.2;
  }
  for (uint64_t r = 0; r < n; r += 1) {
    advance(bodies, 16, 0.001);
  }
  return (uint64_t)(energy(bodies, 16) * 1000000.0);
}
