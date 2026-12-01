module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Everyday C: integer type names, literal suffixes, character literals and brace initializers. -/

const int32_t WIDTH = 640;
const int32_t NEG = -3;
const int32_t LETTER = 'A';

struct Pixel {
  unsigned char r;
  unsigned char g;
  unsigned char b;
  unsigned short alpha : 12;
};

typedef struct {
  int x;
  int y;
} Pt;

lean struct Named {
  int id;
  long long score;
};

static unsigned long widen(unsigned int x) {
  unsigned long y = (unsigned long)x;
  return y * 2UL;
}

static int sum_sizes() {
  return (int)(sizeof(char) + sizeof(short) + sizeof(int) + sizeof(long) + sizeof(long long));
}

static long sum_mixed() {
  long a = 10L;
  signed char c = 'a';
  short s = -2;
  long long big = 1LL << 40;
  return a + (long)c + (long)s + (long)(big >> 40);
}

static int points() {
  Pt p = {1, 2};
  Pt q = { .y = 5 };
  struct Pixel px = {10, 20, 30, 4095};
  Named n = {7, 100};
  return p.x + p.y + q.x + q.y + (int)px.b + (int)px.alpha + n.id + (int)n.score;
}

static float scale(float x) {
  return x * 1.5f;
}

static int constants() {
  uint32_t w = (uint32_t)WIDTH;
  return (int)w + NEG + LETTER;
}

#guard widen 21 == 42
#guard sum_sizes == 1 + 2 + 4 + 8 + 8
#guard sum_mixed == 10 + 97 - 2 + 1
#guard points == 1 + 2 + 0 + 5 + 30 + 4095 + 7 + 100
#guard scale 2 == 3
#guard constants == 640 - 3 + 65

-- A member may be called `data`, and a cast gives a literal its type.
struct Buffer {
  uint8_t data[4];
  uint8_t used;
};

static struct Buffer put(struct Buffer b, uint8_t v) {
  b.data[b.used] = v;
  b.used += (uint8_t)1;
  return b;
}

#guard (put default 7).data == #[7, 0, 0, 0]
#guard (put default 7).used == 1
#guard c!((uint8_t)-1) == 255
