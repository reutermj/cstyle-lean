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
  struct Named n = {7, 100};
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

#guard ((put default 7).data : Array UInt8) == #[7, 0, 0, 0]
#guard (put default 7).used == 1

-- Writing one element changes that element as `Array.modify` would, and no other member.
theorem put_data (b : Buffer) (v : uint8_t) :
    ((put b v).data : Array UInt8) = (b.data : Array UInt8).modify b.used.toNat (fun _ => v) := by
  simp [put]
theorem put_used (b : Buffer) (v : uint8_t) : (put b v).used = b.used + 1 := by
  simp [put]

-- C's read of one element, bounds check and all, is that element of the array, whether the array
-- starts the struct or not.
struct Samples {
  uint16_t xs[8];
  uint32_t count;
  int32_t ys[4];
};

static uint16_t sample_at(struct Samples s, uint32_t i) {
  return s.xs[i];
}

static int32_t sample_y(struct Samples s, uint32_t i) {
  return s.ys[i];
}

#guard sample_at default 3 == 0
theorem sample_at_eq (s : Samples) (i : uint32_t) :
    sample_at s i = (s.xs : Array UInt16)[i.toNat]! := by
  simp [sample_at]
theorem sample_y_eq (s : Samples) (i : uint32_t) :
    sample_y s i = (s.ys : Array Int32)[i.toNat]! := by
  simp [sample_y]

#guard c!((uint8_t)-1) == 255

-- Every member type reads back what was written, so every struct gets extensionality and nests.
struct Sample {
  double value;
  float weight;
  size_t count;
  ssize_t delta;
  int8_t tag;
};

struct Batch {
  struct Sample first;
  uint8_t n;
};

open CStyle

theorem set_value (s : Sample) : (s.modify_value fun _ => 1.5).value = 1.5 := by simp
theorem set_weight (s : Sample) (w : float) : (s.modify_weight fun _ => w).weight = w := by simp
theorem set_count (s : Sample) : (s.modify_count (· + 1)).count = s.count + 1 := by simp
theorem set_delta (s : Sample) : (s.modify_delta fun _ => -1).delta = -1 := by simp
theorem set_first (b : Batch) (s : Sample) : (b.modify_first fun _ => s).first = s := by simp

theorem sample_eq_iff (a b : Sample) :
    a = b ↔ a.value = b.value ∧ a.weight = b.weight ∧ a.count = b.count ∧ a.delta = b.delta ∧
      a.tag = b.tag :=
  Sample.ext_iff

-- Array lengths can be expressions over constants.
const int32_t ROWS = 2;
const uint32_t COLS = 3;

struct Grid {
  uint8_t cells[ROWS * 3];
  uint16_t tags[COLS + 1];
};

static int grid_sum() {
  struct Grid g = {};
  g.cells[5] = 7;
  g.tags[3] = 9;
  return (int)g.cells[5] + (int)g.tags[3];
}

#guard grid_sum == 16

theorem grid_cells_size (g : Grid) : (g.cells : Array UInt8).size = 6 := by simp

-- A string literal is a `char` array with a terminating zero.
static size_t greet_len() {
  char s[] = "hello";
  return strlen(s);
}

static int8_t padded() {
  char s[8] = "abc";
  return s[1] + s[7];
}

static int count(char c, char s[]) {
  int n = 0;
  for (size_t i = 0; i < strlen(s); i++) {
    if (s[i] == c) n += 1;
  }
  return n;
}

static int count_l() {
  return count('l', "hello world");
}

struct Person {
  char name[8];
  uint8_t age;
};

static int8_t initial() {
  struct Person p = { "bob", 7 };
  return p.name[0];
}

#guard greet_len == 5
#guard padded == 98
#guard count_l == 3
#guard initial == 98
#guard c!("hi") == #[104, 105, 0]
#guard (c!("é") : Array uint8_t) == #[0xc3, 0xa9, 0]

-- Over 256 bytes a struct is stored in a `ByteArray`; up to 256, in words.
struct Huge {
  uint8_t head;
  uint8_t buf[300];
  uint32_t tail;
};

static uint32_t huge() {
  struct Huge h = {};
  h.buf[299] = 7;
  h.tail = 5;
  return (uint32_t)h.buf[299] + h.tail + (uint32_t)h.head;
}

#guard huge == 12

theorem huge_tail (h : Huge) (x : uint32_t) : (h.modify_tail fun _ => x).tail = x := by simp
