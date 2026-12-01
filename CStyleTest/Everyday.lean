module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Everyday C: integer type names, literal suffixes, character literals, `#define` and brace
initializers. -/

#define WIDTH 640
#define NEG -3
#define HALF 0.5
#define LETTER 'A'
#define MASK (WIDTH - 1)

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

static int defines() {
  uint32_t w = WIDTH;
  int n = NEG;
  int l = LETTER;
  return (int)w + n + l;
}

#guard widen 21 == 42
#guard sum_sizes == 1 + 2 + 4 + 8 + 8
#guard sum_mixed == 10 + 97 - 2 + 1
#guard points == 1 + 2 + 0 + 5 + 30 + 4095 + 7 + 100
#guard scale 2 == 3
#guard defines == 640 - 3 + 65
#guard (MASK : Nat) == 639
#guard (HALF : Float) == 0.5
