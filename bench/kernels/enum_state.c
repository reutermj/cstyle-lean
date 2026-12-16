//@ n=400000000
//@ desc=enum state machine
enum State { IDLE, RUNNING, BLOCKED, DONE };

static uint64_t run(uint64_t n) {
  enum State s = IDLE;
  uint64_t acc = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    if (s == IDLE) {
      s = RUNNING;
    } else if (s == RUNNING) {
      s = (i & 3) == 0 ? BLOCKED : RUNNING;
      acc += 1;
    } else if (s == BLOCKED) {
      s = (i & 7) == 0 ? DONE : RUNNING;
    } else {
      s = IDLE;
      acc += 3;
    }
  }
  return acc;
}
