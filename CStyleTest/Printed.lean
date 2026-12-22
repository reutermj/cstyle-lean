module

public import CStyle

/-! Implementations printed as C (`c_source%`), covering what the printer supports. The Bazel test
`printed_c_difftest` makes random calls of these as Lean compiles them and as printed;
`CStyleTest/PrintedText.lean` checks the text. Each spec is trivial: only the implementations
matter here. -/

open CStyle.Ext.Api

-- The specs ignore their parameters.
set_option linter.unusedVariables false

typedef struct dev dev;
typedef int32_t status;
enum color { RED, GREEN = 5, BLUE };

const uint32_t LEN = 8;
const status OK = 0;
const status FULL = -1;
const uint8_t MASK = 0x0f;
const bool STRICT = true;

typedef struct { uint32_t unused; } model;

-- The platform, which the test answers for at random. Both calls write their model: to Lean's
-- compiler one that only reads it is a pure function, whose calls it may merge or leave out.
extern int32_t plat_reserve<model *m>(dev *d, uint32_t *slot) {
  m->unused += 1;
  *slot = m->unused;
  return 0;
}
extern uint32_t plat_read<model *m>(uint32_t reg) { m->unused += 1; return m->unused + reg; }

static uint32_t table[8] = {1, 2, 3};
static int16_t total = -3;
static uint32_t next = 1;
static uint8_t flags[300];
static dev *last = NULL;

/-! Helpers, printed `static`. -/

uint32_t sum(void) {
  uint32_t s = 0;
  for (uint32_t i = 0; i < LEN; i += 1) s += table[i];
  return s;
}

bool put(uint32_t i, uint32_t v, uint32_t *old) {
  if (i >= LEN) return false;
  *old = table[i];
  table[i] = v;
  total += 1;
  return true;
}

uint64_t mix(uint64_t x) {
  x ^= x >> 33;
  x *= 0xff51afd7ed558ccdull;
  return x ^ (x >> 29);
}

uint32_t fact(uint32_t n) {
  if (n < 2) return 1;
  return n * fact(n - 1);
}

-- Functions calling each other, one printed before the other is defined.
bool is_odd(uint32_t n);
bool is_even(uint32_t n) {
  if (n == 0) return true;
  return is_odd(n - 1);
}
bool is_odd(uint32_t n) {
  if (n == 0) return false;
  return is_even(n - 1);
}

/-! Ring: a masked counter. -/
export uint32_t ring_next<model *m>(void) { return m->unused; }
implements uint32_t ring_next(void) {
  uint32_t slot = next & 63;
  next += 1;
  return slot;
}

/-! Arithmetic: promotion, conversions, and what C leaves undefined. -/
export int32_t arith32<model *m>(int32_t a, int32_t b, uint32_t n) { return a; }
implements int32_t arith32(int32_t a, int32_t b, uint32_t n) {
  int32_t r = a / b + a % b;
  r ^= a << n;
  r -= (a >> n) * b;
  r += -a & ~b | 7;
  return r;
}

export int64_t arith64<model *m>(int64_t a, int64_t b, int32_t n) { return a; }
implements int64_t arith64(int64_t a, int64_t b, int32_t n) {
  int64_t q = a / b;
  q -= a % (b | 1);
  q ^= a << n;
  return q * -9223372036854775807 + (a >> 70);
}

export uint32_t narrow<model *m>(uint8_t a, int8_t b, uint16_t c, int16_t d, bool e) { return a; }
implements uint32_t narrow(uint8_t a, int8_t b, uint16_t c, int16_t d, bool e) {
  uint8_t w = (uint8_t)(a * 2 + 1);
  int8_t x = (int8_t)(b - 100);
  uint16_t y = (uint16_t)(c << 3);
  int16_t z = (int16_t)(d * d);
  w += 200;
  w /= 3;
  x = (int8_t)(x >> 1);
  y -= c;
  z |= 'a';
  int32_t all = (a + b) * (c - d) + (e ? w : x) + ~a;
  all += a / b + c % a;
  return (uint32_t)all ^ (uint32_t)(y * 3) ^ (uint32_t)z ^ (uint32_t)(a & MASK);
}

export uint64_t wide<model *m>(uint32_t a, uint64_t b, size_t c) { return b; }
implements uint64_t wide(uint32_t a, uint64_t b, size_t c) {
  uint64_t x = a;
  x = x * 0xFFFFFFFF + (a + 1);
  x += mix(b) / a;
  x ^= b % (a & 1023);
  return x + (c > 100 ? 1ull : 0ull) + sizeof(uint32_t);
}

/-! Grouping, which the printed text must keep. -/
export uint32_t group<model *m>(uint32_t a, uint32_t b, uint32_t c) { return a; }
implements uint32_t group(uint32_t a, uint32_t b, uint32_t c) {
  uint32_t r = a - (b - c) + (a - b - c) * (a + b);
  r ^= (a | b) & c ^ (a & (b | c));
  r += a * (b % 7) % 5 + a * b % 5 + 100 / (b % 7 + 1) / 2 + 100 / ((b % 7 + 1) / 2 + 1);
  r -= (a << (b & 3)) + (a << (b & 3) + 1) - (~(a + b) >> 2);
  r += (a < b) == (b < c) ? 1 : 2;
  r += (a < b ? b < c : a == c) ? a < c ? 3 : 4 : 5;
  r ^= !(a < b && b < c || a == c) ? 6 : 7;
  return r - -(a + 1);
}

/-! Arrays, with indexes in bounds, out of bounds and unknown. -/
export uint32_t lookup<model *m>(uint32_t i, int32_t j, uint8_t k) { return i; }
implements uint32_t lookup(uint32_t i, int32_t j, uint8_t k) {
  uint32_t r = table[i] + table[i & 7] + table[i % LEN] * 3;
  r += table[j];
  if (j >= 0 && j < 8) r += table[j];
  if (j < 0 || j > 7) r += 1; else r ^= table[j];
  r += flags[k];
  return i < LEN ? r + table[i] : r;
}

export void update<model *m>(uint32_t i, int32_t j, uint8_t v) {}
implements void update(uint32_t i, int32_t j, uint8_t v) {
  flags[i] = v;
  flags[j] += v;
  if (i < 299) flags[i + 1] ^= 1;
  table[v & 7] *= i;
  table[j] = i;
}

/-! Preconditions, which the printer assumes in the function and checks at each call. -/
uint32_t entry(uint32_t i, uint32_t step) {
  assert(i < LEN && step > 0 && step <= 3);
  return table[i] / step + table[(i + step) & 7];
}

export uint32_t entries<model *m>(uint32_t i, uint32_t j) { return i; }
implements uint32_t entries(uint32_t i, uint32_t j) {
  if (j == 0 || j > 3) return entry(i & 7, 1);
  if (i >= LEN) return entry(i % LEN, j);
  return entry(i, j) + entry(LEN - 1 - i, 4 - j);
}

/-! What a condition says of a variable holds until it is written: by a call, through a pointer,
in a loop or in a branch. -/
uint32_t jump(uint32_t by) { next += by; return next; }

export uint32_t stale<model *m>(uint32_t i, uint32_t by, uint32_t *p) { return i; }
implements uint32_t stale(uint32_t i, uint32_t by, uint32_t *p) {
  uint32_t r = 0;
  next = next % 8;
  r += table[next];
  jump(by);
  r += table[next];
  if (i < 8) {
    if (by == 3) i += by;
    r += table[i];
    put(by & 7, i, &i);
    r += table[i];
  }
  if (*p < 8) {
    jump(1);
    r += table[*p];
    *p += by;
    r += table[*p];
  }
  uint32_t k = 0;
  while (k < 12) {
    r += table[k] * k;
    k += 1 + (by & 3);
  }
  return r;
}

/-! Loops, with `break`, `continue`, shadowing and nesting. -/
export uint32_t loops<model *m>(uint32_t n, int32_t k) { return n; }
implements uint32_t loops(uint32_t n, int32_t k) {
  uint32_t acc = 0;
  uint32_t local[5] = {3, n, 7};
  for (int32_t i = 0; i < 5; i += 1) {
    if (local[i] == 7) continue;
    acc = acc * 31 + local[i];
    if (acc % 11 == 0) break;
  }
  for (uint32_t i = 0; i < LEN; i += 1) {
    for (uint32_t j = i; j > 0; j -= 1) {
      if (table[j - 1] <= table[j]) break;
      uint32_t t = table[j];
      table[j] = table[j - 1];
      table[j - 1] = t;
    }
  }
  uint32_t i = n & 31;
  while (i != 0) {
    i -= 1;
    if (i == 13) continue;
    if (i == 5) { uint32_t acc = 4; acc += i; next += acc; }
    acc += i;
  }
  do {
    acc ^= (uint32_t)k;
    k = k / 2;
  } while (k != 0);
  for (uint32_t a = 0, b = 9; a < b; a += 1, b -= 1) acc += a * b;
  return acc + fact(n % 13);
}

export bool parity<model *m>(uint32_t n) { return true; }
implements bool parity(uint32_t n) { return is_even(n % 1000); }

export uint32_t skips<model *m>(uint32_t n) { return n; }
implements uint32_t skips(uint32_t n) {
  uint32_t acc = n;
  n = n % 50;
  do {
    acc += n;
    if (n % 3 == 1) { n = n / 2; continue; }
    n = n / 3;
    acc ^= 5;
  } while (n > 2);
  return acc;
}

/-! `switch`, enums and calls with effects. -/
export uint32_t dispatch<model *m>(uint32_t x, int32_t y, uint32_t *out) { return x; }
implements uint32_t dispatch(uint32_t x, int32_t y, uint32_t *out) {
  enum color c = y > 3 ? BLUE : GREEN;
  uint32_t old = 0;
  switch (x) {
    case 0:
    case 1: return 5;
    case RED + 2: old = 4; break;
    case 3:
      if (y == 2) return 9;
      old = 8;
      break;
    default:
      if (put(x, 3, &old)) old += 1;
      break;
  }
  if (!put((uint32_t)y, x, &old)) return old;
  if (put(2, x, out) && STRICT) *out += 1;
  switch (y) {
    case -1: old += 1; break;
    case 'a': old += 2; break;
  }
  return sum() + (c == BLUE ? 1 : 0) + x / old + (uint32_t)total;
}

/-! Platform calls and handles. Calls in one expression are made left to right. -/
export uint32_t order<model *m>(dev *d, uint32_t x) { return x; }
implements uint32_t order(dev *d, uint32_t x) {
  uint32_t slot = x;
  uint32_t r = plat_read(x + 1) * 3 - plat_read(plat_read(7) + 2);
  if (plat_reserve(d, &slot) < (int32_t)plat_read(4)) r += slot;
  return r ^ plat_read(slot);
}

/-! Reads beside a call that writes something else, which is made before the statement: the
elaborator refuses to read beside a call what it writes. -/
export uint32_t beside<model *m>(uint32_t i, uint32_t *p, uint32_t *q) { return i; }
implements uint32_t beside(uint32_t i, uint32_t *p, uint32_t *q) {
  uint32_t r = jump(i & 3) + table[i & 7] + flags[i % 300];
  uint32_t got = 0;
  r += *p + (put(i & 7, *q, &got) ? got : 1) + flags[i & 255];
  *q += r;
  return r + sum();
}

export status claim<model *m>(dev *d, uint32_t *slot, dev **prev) { return 0; }
implements status claim(dev *d, uint32_t *slot, dev **prev) {
  if (d == NULL) return FULL;
  uint32_t got = 0;
  if (plat_reserve(d, &got) != 0) {
    if (plat_reserve(d, slot) < 0) return FULL;
  }
  while (plat_read(got) > 100) got += 1;
  *prev = last;
  last = d == last ? NULL : (dev *)((uintptr_t)d + 8);
  *slot = got;
  return OK;
}

export bool is_last<model *m>(const dev *d) { return false; }
implements bool is_last(const dev *d) {
  return last && d == last || !last && d == NULL;
}

/-! Structs, arrays of them, pointers to them and nested paths. An index that may be out of bounds
reads zero and writes nothing, anywhere in a path. -/
struct vec { int32_t x; int32_t y; };
struct seg { struct vec a; struct vec b; uint8_t tag; };
struct core { bool claimed; uint32_t owner; };
struct device { uint32_t num_cores; struct core cores[4]; };
typedef struct { uint32_t count; struct device devices[2]; } host;

static host h;
static struct vec origin = { .x = 1, .y = -2 };
static struct seg segs[2] = { { .a = { 1, 2 } }, { .tag = 3 } };

struct vec add(struct vec a, struct vec b) {
  struct vec r = { a.x + b.x, a.y + b.y };
  return r;
}

void bump_max(uint32_t *m, uint32_t v) {
  if (v > *m) *m = v;
}

void record(struct device *d, uint32_t i, uint32_t who) {
  d->num_cores += 1;
  d->cores[i].claimed = true;
  d->cores[i & 3].owner ^= who;
  bump_max(&d->cores[i & 3].owner, who);
  (*d).cores[0].owner += 1;
}

uint32_t claimed(const struct device *d) {
  uint32_t n = 0;
  for (uint32_t i = 0; i < 4; i += 1) {
    if (d->cores[i].claimed) n += 1;
  }
  return n + d->num_cores;
}

export uint32_t claim_core<model *m>(uint32_t d, uint32_t i, uint32_t who) { return d; }
implements uint32_t claim_core(uint32_t d, uint32_t i, uint32_t who) {
  if (h.devices[d].cores[i].claimed) return 0;
  h.devices[d].cores[i].claimed = true;
  h.devices[d].cores[i].owner = who;
  if (d < 2) record(&h.devices[d], i, who);
  h.count += 1;
  struct core c = h.devices[d & 1].cores[i & 3];
  struct device local = {0};
  record(&local, who, i);
  uint32_t n = claimed(&local);
  n += claimed(&h.devices[1]);
  return c.owner + h.count + (c.claimed ? 1 : 0) + n;
}

export int32_t geometry<model *m>(int32_t x, int32_t y, uint32_t k) { return x; }
implements int32_t geometry(int32_t x, int32_t y, uint32_t k) {
  struct vec p = { .x = x };
  struct vec q = add(p, (struct vec){ .y = y });
  p = add(q, origin);
  struct seg s = { .a = p, .b = { .x = y, .y = x } };
  s.b.x += s.a.y;
  segs[k & 1] = s;
  segs[k].a = add(segs[k].a, segs[k].b);
  struct vec vs[3];
  vs[k % 3] = k > 5 ? s.b : origin;
  origin.x ^= vs[1].x;
  return s.a.x - s.b.y + vs[0].y + vs[1].x + (int32_t)sizeof(struct seg) + segs[k & 1].a.x;
}

/-! A tagged union: structs that each start with the tag. -/
enum shape_tag { SHAPE_CIRCLE, SHAPE_RECT };
struct shape_circle { uint8_t tag; uint32_t r; };
struct shape_rect { uint8_t tag; uint32_t w; uint32_t h; };
union shape {
  uint8_t tag;
  struct shape_circle circle;
  struct shape_rect rect;
};

uint32_t area(union shape s) {
  switch (s.tag) {
    case SHAPE_CIRCLE: return 3 * s.circle.r * s.circle.r;
    case SHAPE_RECT: return s.rect.w * s.rect.h;
  }
  return 0;
}

export uint32_t shapes<model *m>(uint32_t v, uint32_t k) { return v; }
implements uint32_t shapes(uint32_t v, uint32_t k) {
  union shape s = { .circle = { .tag = SHAPE_CIRCLE, .r = v } };
  uint32_t a = area(s);
  union shape t = { .rect = { .tag = SHAPE_RECT, .w = v, .h = k } };
  if ((k & 1) != 0) t.tag = 7;
  a += area(t) + t.circle.r;
  union shape z;
  z.rect.h = k;
  return a + area(z) + z.circle.r + z.rect.h;
}

-- A store to a union member keeps the bytes outside it, which ISO C leaves unspecified and GCC and
-- Clang keep.
union word { uint8_t low; uint32_t all; };
export uint32_t punned<model *m>(uint32_t v, uint8_t b) { return v; }
implements uint32_t punned(uint32_t v, uint8_t b) {
  union word w = { .all = v };
  w.low = b;
  return w.all;
}

/-! Calls with effects on the right of `&&` and `||`, made only where the left side does not decide,
and in the steps of a `for`, made at the end of its body and before each `continue`. -/
bool take(uint32_t *budget, uint32_t cost) {
  if (*budget < cost) return false;
  *budget -= cost;
  total += 1;
  return true;
}

bool spend(uint32_t *b, uint32_t n) { return n > 4 && take(b, 1) || take(b, 2); }

export uint32_t guarded<model *m>(uint32_t n, uint32_t budget, uint32_t *out) { return n; }
implements uint32_t guarded(uint32_t n, uint32_t budget, uint32_t *out) {
  uint32_t got = 0;
  if (n > 2 && take(&budget, n) || n == 7 && plat_read(n) > 9) got += 1;
  bool both = (n & 1) != 0 || take(&budget, 3) && take(out, 2);
  while (got < 20 && take(&budget, got + 1)) got += 2;
  got += spend(&budget, n) ? 1 : 0;
  for (uint32_t i = 0; i < 6; i += (plat_read(i) & 3) + 1) {
    if (i == 2) { uint32_t ret = 100; got += ret; continue; }
    got ^= i;
  }
  return got * 3 + budget + (both ? 1 : 0) + (uint32_t)total;
}

-- Calls with effects in the condition of a `for` or `do`-`while`, made each time it is tested,
-- and in the value a `switch` tests, made before it.
uint32_t draw(uint32_t *b) { *b -= 1; return *b & 3; }

export uint32_t polled<model *m>(uint32_t n, uint32_t budget) { return n; }
implements uint32_t polled(uint32_t n, uint32_t budget) {
  uint32_t got = 0;
  for (uint32_t i = n & 7; i < 12 && take(&budget, i); i += 1) {
    if (i == 4) continue;
    got += i;
  }
  for (uint32_t i = 0; draw(&budget) != 0 && got < 40; i += plat_read(i) & 3) got += i & 5;
  uint32_t k = 0;
  do {
    k += 1;
    if (k == 2) continue;
    got += k;
  } while (k < 9 && take(&budget, k));
  do {
    uint32_t ret = got & 1;
    got += ret + 1;
  } while (plat_read(got) > 3 && got < 60);
  switch (draw(&budget)) {
    case 1: got += 7; break;
    case 2: return got + budget;
    default: got += 1; break;
  }
  return got * 3 + budget + (uint32_t)total;
}

-- A step writing an element whose index may be out of bounds.
export uint32_t stepped<model *m>(uint32_t n) { return n; }
implements uint32_t stepped(uint32_t n) {
  uint32_t got = n;
  for (uint32_t j = n & 3; j < 9; table[j] = j + got, j += 1) {
    if (j == 5) continue;
    got += table[j & 7];
  }
  return got;
}

/-! Array parameters: a pointer and the array's length, which bounds each index. -/
void scatter(uint32_t a[], int32_t i, uint32_t v) {
  a[i] += v;
  a[i + 2] = a[i] ^ v;
}

uint32_t total_of(const uint32_t a[], uint32_t n) {
  uint32_t s = 0;
  for (uint32_t i = 0; i < n; i += 1) s = s * 3 + a[i];
  return s;
}

void scatter_twice(uint32_t a[], int32_t i, uint32_t v) {
  scatter(a, i, v);
  scatter(a, i - 1, v + 1);
}

int32_t span(const struct vec vs[], uint32_t i) { return vs[i].x - vs[i + 1].y; }

-- `T *p` subscripted is an array, as `T p[]` is.
uint32_t pick_pair(const uint32_t *p, int32_t i) { return p[i] * 7 + p[i - 1]; }

struct regs { uint32_t r[4]; };
static struct regs regs_seen;

export uint32_t arrays<model *m>(int32_t i, uint32_t v, uint32_t n) { return v; }
implements uint32_t arrays(int32_t i, uint32_t v, uint32_t n) {
  uint32_t local[6] = {1, 2, 3};
  scatter(local, i, v);
  scatter_twice(table, i, v);
  scatter(regs_seen.r, i - 3, v);
  struct regs mine;
  scatter_twice(mine.r, i, v * 5);
  struct vec vs[3] = { { 1, 2 }, { .y = (int32_t)v } };
  uint32_t r = total_of(local, n % 9) + total_of(table, n % 12) + total_of(regs_seen.r, n % 7);
  r += total_of(mine.r, 4);
  r += pick_pair(local, i) + pick_pair(regs_seen.r, i - 2);
  return r + (uint32_t)span(vs, n % 4) + local[5];
}

/-! `char` in helpers, spelled `int8_t`, and the lengths of strings in arrays, which read no
element past the array's end: the core's `strlen` stops there. -/
uint32_t count_char(char c, const char s[]) {
  uint32_t k = 0;
  for (size_t i = 0; i < strlen(s); i += 1) {
    if (s[i] == c) k += 1;
  }
  return k;
}

char upper(char c) { return c >= 'a' && c <= 'z' ? (char)(c - 32) : c; }

void next_char(char *p) { *p += 1; }

struct label { int8_t text[6]; uint8_t tag; };

export uint64_t strings<model *m>(uint32_t a, uint32_t b, uint32_t n) { return a; }
implements uint64_t strings(uint32_t a, uint32_t b, uint32_t n) {
  char s[8] = { 'h', 'e', 'l', 'l', 'o' };
  s[a % 9] = (char)b;
  s[(a >> 4) % 8] = (char)(b >> 8);
  struct label l = { .tag = 7 };
  l.text[0] = 'a';
  l.text[1] = 'b';
  l.text[b % 7] = upper((char)a);
  next_char(&l.text[2]);
  uint16_t w[5] = { 1, 2, 3 };
  w[n % 5] = (uint16_t)a;
  uint64_t r = strlen(s) + strnlen(s, n) * 10 + strlen(l.text) * 100 + strnlen(l.text, 3) * 1000;
  r += strlen(w) * 10000 + (uint64_t)count_char(s[0], s) * 100000;
  return r + (uint64_t)count_char('l', s) * 1000000 + (uint64_t)(uint8_t)l.text[0];
}

/-! Bit fields: read as the type they promote to, written wrapping to their width, in a packed
struct, through a pointer and in a union. -/
struct dev_regs { uint32_t mode : 3; int32_t delta : 5; uint64_t addr : 40; bool on : 1;
                  uint64_t tiny : 4; int64_t offs : 33; };
struct __attribute__((packed)) packed_bits { uint8_t a : 6; uint16_t b : 9; int8_t c : 3; };
union bits_or_bytes { struct packed_bits p; uint8_t bytes[3]; };

static struct dev_regs saved = { .mode = 5, .delta = -3, .addr = 0xffffffffff };

void shift_addr(struct dev_regs *r, uint32_t k) {
  r->addr <<= k & 7;
  r->delta += 20;
  r->on = !r->on;
}

export uint64_t bit_regs<model *m>(uint32_t a, int32_t b, uint64_t c) { return c; }
implements uint64_t bit_regs(uint32_t a, int32_t b, uint64_t c) {
  struct dev_regs r = { .mode = a & 7, .delta = 21, .addr = c >> 24, .tiny = 9 };
  r.mode += a;
  r.delta -= (int32_t)(a & 15);
  r.addr += c;
  r.tiny = r.tiny * 3;
  r.offs = (int64_t)b * 1000;
  r.offs -= 1;
  shift_addr(&r, a);
  saved.mode ^= r.mode;
  struct packed_bits p = { .a = 63, .b = (uint16_t)(a & 511), .c = -4 };
  p.a += 1;
  p.c -= (int8_t)(b & 3);
  union bits_or_bytes u = { .p = p };
  u.p.c = (int8_t)(b & 3);
  u.bytes[0] ^= 0x55;
  u.p.b += 1;
  int32_t neg = r.delta - 16 + p.c;
  uint64_t sum = r.addr + (r.addr << 30) + (uint64_t)(r.tiny - 1) + (uint64_t)r.offs;
  return sum + (uint64_t)neg + r.mode + (r.on ? 7 : 0) + p.a + p.b + saved.mode +
    (uint64_t)(u.bytes[0] ^ u.bytes[1] ^ u.bytes[2]) + u.p.a;
}

-- An array of unions: the local's elements are written member by member, the static keeps its
-- braces, each union given through a member that holds all its bytes.
static union word wtable[3] = { { .all = 0x01020304 }, { .low = 5 } };
export uint32_t worded<model *m>(uint32_t v, uint8_t b) { return v; }
implements uint32_t worded(uint32_t v, uint8_t b) {
  union word ws[3] = { { .low = b }, wtable[1], { .all = v } };
  ws[2].low = b;
  return ws[0].all + ws[1].all + ws[2].all + wtable[0].all;
}

-- Arrays initialized from strings: printed as literals, which C pads with zeros, and as their bytes
-- where the zero does not fit.
static uint8_t motto[12] = "be\tkind\xffz";
static int8_t snug[3] = "a\xffz";
export uint64_t spelled<model *m>(uint32_t i, uint8_t b) { return i; }
implements uint64_t spelled(uint32_t i, uint8_t b) {
  char s[] = "the \"quick\" fox?";
  int8_t t[4] = "abcd";
  s[i % 17] = (char)b;
  t[i % 4] ^= (int8_t)motto[i % 12];
  uint64_t acc = 0;
  for (uint32_t k = 0; k < 17; k += 1) acc = acc * 31 + (uint64_t)s[k];
  for (uint32_t k = 0; k < 4; k += 1) acc = acc * 7 + (uint64_t)t[k];
  return acc + motto[i % 12] + (uint64_t)snug[i % 3];
}

-- Members and typedefs declared `char` are printed `int8_t`, as the core reads them: `char` is
-- unsigned in the kernel and on ARM64 Linux, and the test compiles the C with `-funsigned-char`.
typedef char letter;
struct caption { char text[6]; letter first; };
int32_t byte_sum(const int8_t a[], uint32_t n) {
  int32_t acc = 0;
  for (uint32_t k = 0; k < n; k += 1) acc += a[k];
  return acc;
}
export int32_t captioned<model *m>(uint32_t i, uint8_t b) { return 0; }
implements int32_t captioned(uint32_t i, uint8_t b) {
  struct caption l = { .first = (letter)b };
  l.text[0] = 'h';
  l.text[1] = '\xff';
  l.text[i % 6] = (char)(b ^ 0x80);
  letter c = l.first;
  int32_t sum = byte_sum(l.text, 6);
  return sum * 3 + l.text[i % 6] + c;
}
