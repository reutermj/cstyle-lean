module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Everyday C: integer type names, literal suffixes, character literals and brace initializers. -/

-- For `lean struct`, `lean union` and `c!(...)`.
open CStyle.Ext.Lean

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

-- C reads a member of a nested struct, `s.a.b` or `s.xs[i].b`, from the outer struct's storage at
-- the sum of the offsets; proofs see it as the member of the member. Each way a struct is stored
-- nests: in a word (`Dot`), as a Lean structure (`Box`, `Pane`), in words (`Bins`, the union
-- `Cell`), and in bytes (`Blob`).
struct Dot { int32_t x; int32_t y; };
struct Box { int32_t x; int32_t y; int32_t w; int32_t h; };
struct Bins { uint16_t bins[8]; };
struct Mode { uint8_t kind : 3; bool on : 1; };
union Cell { uint64_t raw; uint32_t halves[2]; int32_t low; };
struct Pane { struct Box box; struct Dot dot; };
struct Blob { uint8_t data[300]; uint32_t tag; };

struct Layer {
  uint32_t count;
  struct Dot dots[4];
  struct Box boxes[2];
  struct Bins hist;
  struct Mode mode;
  union Cell cell;
  struct Pane holder;
  struct Bins hists[2];
};

struct Archive {
  uint8_t version;
  struct Blob blob;
};

static int32_t dot_x(struct Layer l, uint32_t i) { return l.dots[i].x; }
static int32_t box_h(struct Layer l, uint32_t i) { return l.boxes[i].h; }
static uint16_t hist_bin(struct Layer l, uint32_t i) { return l.hist.bins[i]; }
static bool mode_on(struct Layer l) { return l.mode.on; }
static uint8_t mode_kind(struct Layer l) { return l.mode.kind; }
static int32_t cell_low(struct Layer l) { return l.cell.low; }
static uint32_t cell_half(struct Layer l, uint32_t i) { return l.cell.halves[i]; }
static int32_t holder_w(struct Layer l) { return l.holder.box.w; }
static int32_t holder_y(struct Layer l) { return l.holder.dot.y; }
static struct Box holder_box(struct Layer l) { return l.holder.box; }
static uint16_t hists_bin(struct Layer l, uint32_t i, uint32_t j) { return l.hists[i].bins[j]; }
static uint32_t blob_tag(struct Archive a) { return a.blob.tag; }
static uint8_t blob_byte(struct Archive a, uint32_t i) { return a.blob.data[i]; }

theorem dot_x_eq (l : Layer) (i : uint32_t) : dot_x l i = ((l.dots : Array Dot)[i.toNat]!).x := by
  simp [dot_x]
theorem box_h_eq (l : Layer) (i : uint32_t) : box_h l i = ((l.boxes : Array Box)[i.toNat]!).h := by
  simp [box_h]
theorem hist_bin_eq (l : Layer) (i : uint32_t) :
    hist_bin l i = (l.hist.bins : Array UInt16)[i.toNat]! := by
  simp [hist_bin]
theorem mode_on_eq (l : Layer) : mode_on l = l.mode.on := by simp [mode_on]
theorem mode_kind_eq (l : Layer) : mode_kind l = l.mode.kind := by simp [mode_kind]
theorem cell_low_eq (l : Layer) : cell_low l = l.cell.low := by simp [cell_low]
theorem cell_half_eq (l : Layer) (i : uint32_t) :
    cell_half l i = (l.cell.halves : Array UInt32)[i.toNat]! := by
  simp [cell_half]
theorem holder_w_eq (l : Layer) : holder_w l = l.holder.box.w := by simp [holder_w]
theorem holder_y_eq (l : Layer) : holder_y l = l.holder.dot.y := by simp [holder_y]
theorem holder_box_eq (l : Layer) : holder_box l = l.holder.box := by simp [holder_box]
-- Two subscripts have no checked form: past the end of the outer array the inner read is not
-- `default`. With the bounds known, the read is the element of the element.
theorem hists_bin_eq (l : Layer) (i j : uint32_t) (hi : i.toNat < 2) (hj : j.toNat < 8) :
    hists_bin l i j = (((l.hists : Array Bins)[i.toNat]!).bins : Array UInt16)[j.toNat]! := by
  simp [hists_bin, hi, hj]
theorem blob_tag_eq (a : Archive) : blob_tag a = a.blob.tag := by simp [blob_tag]
theorem blob_byte_eq (a : Archive) (i : uint32_t) :
    blob_byte a i = (a.blob.data : Array UInt8)[i.toNat]! := by
  simp [blob_byte]

-- A literal subscript is a `Nat`: proofs see the element it names, past the end as well.
static uint16_t bin_three(struct Bins b) { return b.bins[3]; }
static uint16_t bin_past(struct Bins b) { return b.bins[9]; }
static int32_t dot_two_y(struct Layer l) { return l.dots[2].y; }
static uint16_t hist_five(struct Layer l) { return l.hist.bins[5]; }
static uint16_t hists_bin_one(struct Layer l, uint32_t j) { return l.hists[1].bins[j]; }
static struct Bins set_three(struct Bins b) { b.bins[3] = 7; return b; }

theorem bin_three_eq (b : Bins) : bin_three b = (b.bins : Array UInt16)[3]! := by
  simp [bin_three]
theorem bin_past_eq (b : Bins) : bin_past b = (b.bins : Array UInt16)[9]! := by
  simp [bin_past]
theorem dot_two_y_eq (l : Layer) : dot_two_y l = ((l.dots : Array Dot)[2]!).y := by
  simp [dot_two_y]
theorem hist_five_eq (l : Layer) : hist_five l = (l.hist.bins : Array UInt16)[5]! := by
  simp [hist_five]
theorem hists_bin_one_eq (l : Layer) (j : uint32_t) (hj : j.toNat < 8) :
    hists_bin_one l j = (((l.hists : Array Bins)[1]!).bins : Array UInt16)[j.toNat]! := by
  simp [hists_bin_one, hj]
theorem set_three_eq (b : Bins) :
    (set_three b).bins = (b.bins : Array UInt16).modify 3 (fun _ => 7) := by
  simp [set_three]

#guard c!((uint8_t)-1) == 255
-- Parentheses around the literal change nothing.
#guard c!((uint8_t)(-100)) == 156
#guard c!((int8_t)((-200))) == 56
-- A floating literal cast to an integer type converts, as C does.
#guard c!((int)(2.5)) == 2
#guard c!((int)2.5) == 2
#guard c!((uint8_t)(1e2)) == 100
#guard c!((double)(-2.5)) == -2.5

uint8_t neg_cast(uint8_t a) {
  a += ((uint8_t)(-100));
  return a;
}
#guard neg_cast 100 == 0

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
  for (size_t i = 0; i < strlen(s); i += 1) {
    if (s[i] == c) n += 1;
  }
  return n;
}

static int count_l() {
  return count('l', "hello world");
}

-- `strlen` and `strnlen` only read their array, which may be a `const` parameter.
static size_t lengths(const char s[]) {
  size_t n = strlen(s);
  return n * 10 + strnlen(s, 2);
}

static size_t lengths_hello() {
  return lengths("hello");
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
#guard lengths_hello == 52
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

-- A value written to an element or a nested member may be a variable called `x`, the name the
-- write binds the old value to: the variable is still the one in scope. `Heap` writes one through
-- a pointer.
struct Tri { uint8_t k[3]; uint8_t t; };
struct Duo { struct Dot a; struct Dot b; };

static uint8_t x_elem(uint8_t x) { struct Tri q = { .t = 1 }; q.k[0] = x; return q.k[0]; }
static int x_lean_member(int x) { struct Named n = {}; n.id = x; return n.id; }
static int32_t x_local_elem(int32_t x) { int32_t a[4] = {0}; a[1] = x; return a[1]; }
static int32_t x_nested(int32_t x) { struct Duo d = {}; d.b.y = x; return d.b.y; }

#guard x_elem 5 == 5
#guard x_lean_member 5 == 5
#guard x_local_elem 5 == 5
#guard x_nested 5 == 5
