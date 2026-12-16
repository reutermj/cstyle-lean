module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! A local declared again in another scope, as `i` in two loops: Lean's `do` notation allows one
mutable variable of a name per function, so the later ones are renamed within their scopes. -/

uint32_t siblings() {
  uint32_t s = 0;
  for (uint32_t i = 0; i < 3; i += 1) s += i;
  for (uint32_t i = 0; i < 4; i += 1) s += i;
  return s;
}

uint32_t nested_reuse(uint32_t n) {
  uint32_t s = 0;
  for (uint32_t i = 0; i < n; i += 1) s += i;
  for (uint32_t r = 0; r < 2; r += 1) {
    for (uint32_t i = 0; i < n; i += 1) { uint32_t t = i * 2; s += t; }
    uint32_t t = 1;
    s += t;
  }
  return s;
}

#guard siblings == 9
#guard nested_reuse 3 == 3 + 2 * 6 + 2

/-! Positional nested initializers, `{ {1, 2}, 3 }`: each takes the type of its position. -/

typedef struct { int32_t x; int32_t y; } P;
typedef struct { P a; P b; uint32_t n; } Seg;

uint32_t positional() {
  Seg s = {{1, 2}, {3, 4}, 5};
  P ps[2] = {{7, 8}, {9, 10}};
  Seg t = { .a = {5, 6}, .n = 1 };
  return (uint32_t)(s.a.x + s.b.y + ps[1].x + t.a.y) + s.n + t.n;
}

#guard positional == 1 + 4 + 9 + 6 + 5 + 1

/-! Functions calling each other, declared with a prototype first, are declared together. -/

bool is_even(uint32_t n);
bool is_odd(uint32_t n) { if (n == 0) return false; return is_even(n - 1); }
uint32_t unrelated(uint32_t n) { return n + 1; }
bool is_even(uint32_t n) { if (n == 0) return true; return is_odd(n - 1); }

uint32_t parity(uint32_t n) { return is_even(n) ? 2 : unrelated(0); }

#guard is_even 10
#guard !is_odd 10
#guard parity 7 == 1

/-! Calls that write back on the right of `&&` and `||`, which run only when the left does not
decide, and in a loop's condition, which runs each iteration. -/

bool take(uint32_t *n) { if (*n == 0) return false; *n -= 1; return true; }

uint32_t short_circuit() {
  uint32_t a = 1;
  uint32_t b = 5;
  uint32_t hits = 0;
  if (take(&a) && take(&b)) hits += 1;
  if (take(&a) && take(&b)) hits += 10;
  if (take(&a) || take(&b)) hits += 100;
  return hits * 1000 + a * 10 + b;
}

uint32_t drain() {
  uint32_t a = 5;
  uint32_t steps = 0;
  while (take(&a)) {
    steps += 1;
    if (a == 2) continue;
    steps += 10;
  }
  return steps;
}

#guard short_circuit == 101000 + 0 + 3
#guard drain == 5 + 40

/-! Words Lean reserves but C does not, such as `in`, `end` and `open`, as C names. -/

typedef struct { uint32_t from; uint32_t end; } Span;

uint32_t keywords(uint32_t in, uint32_t end) {
  uint32_t open = in;
  uint32_t at = 0;
  for (uint32_t from = open; from < end; from += 1) at += from;
  Span s = { .from = in, .end = end };
  return at + s.end - s.from;
}

#guard keywords 2 5 == 9 + 3

/-! Static functions calling each other through a pointer they write through, which each hands
back: the references of each are known inside the `mutual` block. -/

typedef struct { uint32_t pos; } Cur;

static uint32_t pv(Cur *c);
static uint32_t pa(Cur *c) { c->pos += 1; uint32_t v = pv(c); return v + 1; }
static uint32_t pv(Cur *c) { if (c->pos > 3) return c->pos * 10; return pa(c); }

static uint32_t walk() {
  Cur c = {0};
  uint32_t r = pv(&c);
  return r + c.pos;
}

-- pa runs 4 times: 40 + 4, then the cursor's 4.
#guard walk == 48
