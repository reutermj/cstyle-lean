module

public import CStyle
-- The `#guard`s below run CStyle's runtime functions while this module compiles.
meta import CStyle

-- For `lean struct`, `lean union` and `c!(...)`.
open CStyle.Ext.Lean

uint32_t add(uint32_t a, uint32_t b) {
  return a + b;
}

uint64_t factorial(uint32_t n) {
  uint64_t result = 1;
  for (uint32_t i = 2; i <= n; i += 1) {
    result *= (uint64_t)i;
  }
  return result;
}

uint32_t sum_odd(uint32_t n) {
  uint32_t total = 0;
  for (uint32_t i = 0; i < n; i += 1) {
    if (i % 2 == 0) continue;
    total += i;
  }
  return total;
}

-- Each loop with a `continue` has its own first-iteration flag, so several fit in one function.
uint32_t skip_two(uint32_t n) {
  uint32_t got = 0;
  for (uint32_t i = 0; i < 6; i += 1) {
    if (i == 2) continue;
    got ^= i;
  }
  for (uint32_t j = 0; j < n; j += 1) {
    if (j == 5) continue;
    got += j;
  }
  for (uint32_t i = 0; i < 3; i += 1) {
    for (uint32_t j = 0; j < 3; j += 1) {
      if (i == j) continue;
      got += 10;
    }
    if (i == 1) continue;
    got += 100;
  }
  uint32_t k = 0;
  do {
    k += 1;
    if (k == 2) continue;
    got += 1000;
  } while (k < 3);
  do {
    k += 1;
    if (k == 5) continue;
    got += 10000;
  } while (k < 6);
  return got;
}

int32_t collatz_steps(int32_t n) {
  int32_t steps = 0;
  while (n != 1) {
    if (n & 1) {
      n = 3 * n + 1;
    } else {
      n = n >> 1;
    }
    steps += 1;
  }
  return steps;
}

uint32_t digits(uint32_t n) {
  uint32_t count = 0;
  do {
    count += 1;
    n /= 10;
  } while (n != 0);
  return count;
}

enum Color { RED, GREEN = 5, BLUE };

uint32_t color_code(enum Color c) {
  switch (c) {
    case RED:
      return 0xFF0000;
    case GREEN:
    case BLUE: {
      uint32_t base = 0x00FF00;
      return c == BLUE ? 0x0000FF : base;
    }
    default:
      break;
  }
  return 0;
}

struct Point {
  int32_t x;
  int32_t y;
};

struct Point translate(struct Point p, int32_t dx, int32_t dy) {
  p.x += dx;
  p.y = p.y + dy;
  return p;
}

struct Point origin() {
  return (struct Point){ .x = 0, .y = 0 };
}

struct Polygon {
  struct Point points[4];
  uint32_t count;
};

struct Polygon triangle() {
  struct Polygon poly;
  poly.count = 3;
  poly.points[0].x = 1;
  poly.points[1].x = 2;
  poly.points[2].x = 3;
  return poly;
}

-- `poly.points[i].x += 1` is one 4-byte write into the polygon's storage.
struct Polygon shift_all(struct Polygon poly) {
  for (uint32_t i = 0; i < poly.count; i += 1) {
    poly.points[i].x += 1;
  }
  return poly;
}

uint32_t sum(uint32_t xs[], uint32_t n) {
  uint32_t total = 0;
  for (uint32_t i = 0; i < n; i += 1) total += xs[i];
  return total;
}

uint32_t squares_sum() {
  uint32_t squares[8];
  for (uint32_t i = 0; i < 8; i += 1) squares[i] = i * i;
  return sum(squares, 8);
}

struct __attribute__((packed)) Header {
  uint8_t version : 4;
  uint8_t kind : 3;
  bool urgent : 1;
  uint16_t length;
  int8_t delta : 5;
};

struct Word {
  uint64_t value;
} __attribute__((packed));

struct Header make_header(uint16_t length) {
  struct Header h;
  h.version = 2;
  h.kind = 5;
  h.urgent = true;
  h.length = length;
  h.delta = -3;
  return h;
}

uint32_t header_bits(uint16_t length) {
  return (uint32_t)make_header(length);
}

-- A packed struct: bit fields pack back to back and plain members start at the next byte, so
-- `id` is at byte 1, `offset` at byte 10 and `crc` at bit 112. 16 bytes, stored as a `ByteArray`.
struct __attribute__((packed)) Frame {
  uint8_t tag : 3;
  uint64_t id;
  bool last : 1;
  int32_t offset;
  uint16_t crc : 12;
};

struct Frame make_frame(uint64_t id, int32_t offset) {
  struct Frame f;
  f.tag = 5;
  f.id = id;
  f.last = true;
  f.offset = offset;
  f.crc = 0xABC;
  f.crc += 1;
  return f;
}

-- An ordinary struct with bit fields has the System V layout: a bit field that would cross a unit
-- of its type starts the next one, and the struct is aligned like its widest member.
struct Flags {
  uint8_t a : 3;
  uint8_t b : 6;
  uint32_t c : 30;
  uint16_t d;
};

struct Small {
  uint16_t x : 3;
  uint8_t y;
};

-- Arrays, nested structs and floating point members, aligned as C aligns them: `scale` at byte 4,
-- `samples` at 8, `origin` at 16, `weight` at 24; 32 bytes.
struct Packet {
  uint8_t kind;
  float scale;
  uint16_t samples[3];
  struct Point origin;
  double weight;
};

struct Packet make_packet(void) {
  struct Packet p;
  p.kind = 7;
  p.scale = 0.5;
  for (uint32_t i = 0; i < 3; i += 1) p.samples[i] = (uint16_t)(i + 1) * 100;
  p.origin = translate(origin(), 5, 6);
  p.origin.y -= 1;
  p.weight = 2.25;
  return p;
}

-- A `lean struct` is a Lean structure: its array can grow, and reading a member shares it.
lean struct Scene {
  struct Point points[];
  uint32_t frame;
};

struct Scene step(struct Scene scene) {
  scene.frame += 1;
  for (uint32_t i = 0; i < 2; i += 1) {
    scene.points[i].y = (int32_t)scene.frame;
  }
  return scene;
}

struct Frame stamp(struct Frame f, uint64_t id) {
  f.id = id;
  f.crc = 0;
  return f;
}

const uint32_t LIMIT = 100;

bool in_range(uint32_t x) {
  return x < LIMIT && !(x == 0);
}

#guard c!(add(2, 3)) == 5
#guard factorial 10 == 3628800
#guard sum_odd 10 == 25
#guard skip_two 9 == 22294
#guard collatz_steps 27 == 111
#guard digits 0 == 1 && digits 12345 == 5
#guard color_code RED == 0xFF0000 && color_code GREEN == 0x00FF00 && color_code BLUE == 0x0000FF
#guard color_code 9 == 0
#guard translate origin 3 (-4) == c!((struct Point){ .x = 3, .y = -4 })
#guard ((shift_all triangle).points : Array Point).map (·.x) == #[2, 3, 4, 0]
#guard squares_sum == 140
#guard (make_header 513).version == 2 && (make_header 513).kind == 5 && (make_header 513).urgent
#guard (make_header 513).length == 513 && (make_header 513).delta == -3
-- version 2 | kind 5 << 4 | urgent << 7 | length << 8 | (-3 & 0x1f) << 24
#guard header_bits 513 == 486670802
#guard c!((struct Word){ .value = 0xFFFFFFFFFFFFFFFF }).value == 0xFFFFFFFFFFFFFFFF
#guard in_range 5 && !in_range 0 && !in_range 100

#guard (make_frame 0xFEDCBA9876543210 (-2)).tag == 5
#guard (make_frame 0xFEDCBA9876543210 (-2)).id == 0xFEDCBA9876543210
#guard (make_frame 0xFEDCBA9876543210 (-2)).last
#guard (make_frame 0xFEDCBA9876543210 (-2)).offset == -2
#guard (make_frame 0xFEDCBA9876543210 (-2)).crc == 0xABD
-- The bytes C would have in memory: bit k of the struct is bit k % 8 of byte k / 8.
#guard (CStyle.CCast.cast c!((struct Frame){ .id = 1 }) : ByteArray).toList == [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard (CStyle.CCast.cast c!((struct Frame){ .crc = 0xFFF }) : ByteArray).toList == [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xFF, 0x0F]
#guard c!((struct Frame){ .tag = 7, .last = true }) == (CStyle.CCast.cast (ByteArray.mk #[0xFF, 0, 0, 0, 0, 0, 0, 0, 0, 1]) : Frame)
-- Casting raw bytes clears the padding bits, here the 5 after `tag`.

-- `b` moves to byte 1 rather than cross into it; `c` moves to bit 32; `d` is at byte 8; 12 bytes.
#guard (CStyle.CCast.cast c!((struct Flags){ .b = 0x3F }) : ByteArray).toList == [0, 0x3F, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard (CStyle.CCast.cast c!((struct Flags){ .c = 1 }) : ByteArray).toList == [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
#guard (CStyle.CCast.cast c!((struct Flags){ .d = 0x1234 }) : ByteArray).toList == [0, 0, 0, 0, 0, 0, 0, 0, 0x34, 0x12, 0, 0]
-- 2 bytes, aligned like `uint16_t`: `y` is at byte 1.
#guard Small.cBytes c!((struct Small){ .x = 7, .y = 9 }).storage == [7, 9]

#guard (make_packet).kind == 7 && (make_packet).scale == 0.5 && (make_packet).weight == 2.25
#guard ((make_packet).samples : Array UInt16) == #[100, 200, 300]
#guard (make_packet).origin == c!((struct Point){ .x = 5, .y = 5 })
#guard (CStyle.CCast.cast make_packet : ByteArray).size == 32
#guard ((CStyle.CCast.cast make_packet : ByteArray).toList.drop 8 |>.take 6) == [100, 0, 200, 0, 0x2C, 0x01]
#guard (step { points := #[default, default, default], frame := 4 }).points.map (·.y) == #[5, 5, 0]

/-! Proofs see ordinary Lean: `uint32_t` is `UInt32`, `c!(...)` is a plain application. -/

theorem add_comm' (a b : uint32_t) : c!(add(a, b)) = c!(add(b, a)) := by
  simp [add, UInt32.add_comm]

/-- Setting a bit field keeps the low bits of the value, like C. -/
theorem kind_roundtrip : ∀ v : uint8_t, (c!((struct Header){ .kind = v }) |>.kind) = v &&& 7 := by
  decide

/-- Setting `x` changes `x` and leaves `y` alone: generated lemmas make struct members behave like
fields of a Lean structure. -/
theorem translate_x (p : Point) (dx dy : int32_t) : (translate p dx dy).x = p.x + dx := by
  simp [translate]

theorem translate_y (p : Point) (dx dy : int32_t) : (translate p dx dy).y = p.y + dy := by
  simp [translate]

/-- A one-bit `bool` bit field reads back exactly; wider bit fields are truncated to their width. -/
theorem make_header_fields (n : uint16_t) :
    (make_header n).length = n ∧ (make_header n).urgent = true ∧ (make_header n).version = 2 := by
  simp [make_header]
  decide

/-- Structs larger than 8 bytes, stored as bytes, get the same lemmas. -/
theorem stamp_id (f : Frame) (id : uint64_t) : (stamp f id).id = id := by
  simp [stamp]

theorem stamp_keeps_tag (f : Frame) (id : uint64_t) : (stamp f id).tag = f.tag := by
  simp [stamp]

/-- Structs with equal members are equal. -/
theorem translate_zero (p : Point) : translate p 0 0 = p :=
  Point.ext _ _ (by simp [translate]) (by simp [translate])

/-- A nested struct member reads back what was written. -/
theorem set_origin (p : Packet) (q : Point) : (p.modify_origin fun _ => q).origin = q := by
  simp

/-- `ext_iff` turns struct equality into member equality, bit fields included. -/
theorem header_eq_iff (a b : Header) :
    a = b ↔ a.version = b.version ∧ a.kind = b.kind ∧ a.urgent = b.urgent ∧ a.length = b.length ∧
      a.delta = b.delta :=
  Header.ext_iff

theorem in_range_iff (x : uint32_t) : in_range x = true ↔ x < 100 ∧ x ≠ 0 := by
  simp [in_range, LIMIT]
  exact fun _ => decide_eq_true_iff

/-! Typed structs: over 8 bytes, a struct of whole, aligned members is a Lean structure of them,
so a member is a field and reading or writing it is no bit operation. `Particle` is 40 bytes:
`hits` at 16, `tag` at 20, `alive` at 22, `charge` at 24 and `pos` at 28. -/

struct Particle {
  double x;
  double v;
  uint32_t hits;
  struct Small tag;
  bool alive;
  int16_t charge;
  struct Point pos;
};

-- A typed struct inside another: `p` is an object, `count` a `size_t`.
struct Tracker {
  struct Particle p;
  size_t count;
  uint8_t id;
};

-- A typed struct inside a packed one, which stores its bytes.
struct Wrapped {
  uint8_t kind;
  struct Particle p;
} __attribute__((__packed__));

struct Particle make_particle(double v) {
  struct Particle p;
  p.v = v;
  p.alive = true;
  p.charge = -2;
  p.tag.y = 7;
  return p;
}

struct Particle advance(struct Particle p, double dt) {
  p.x += p.v * dt;
  p.hits += 1;
  p.pos.y = p.pos.y + 1;
  return p;
}

struct Tracker make_tracker(struct Particle p, uint8_t id) {
  struct Tracker t;
  t.p = p;
  t.id = id;
  t.count = 1;
  return t;
}

double wrapped_x(struct Particle p) {
  struct Wrapped w;
  w.kind = 1;
  w.p = p;
  w.p.x += 1.0;
  return w.p.x;
}

#guard (advance (make_particle 2.0) 0.5).x == 1.0
#guard (advance (make_particle 2.0) 0.5).pos.y == 1
#guard (make_tracker (make_particle 2.0) 3).p.charge == -2
#guard wrapped_x (advance (make_particle 2.0) 0.5) == 2.0
#guard make_particle 2.0 == make_particle 2.0
#guard make_particle 2.0 != make_particle 3.0
-- Through raw words and back, as when stored in other structs or memory.
#guard Particle.ofRaw (Particle.toRaw (advance (make_particle 2.0) 0.5)) == advance (make_particle 2.0) 0.5

/-- A typed struct's members are fields: what was written reads back by `rfl`. -/
theorem advance_x (p : Particle) (dt : double) : (advance p dt).x = p.x + p.v * dt := by
  simp [advance]

theorem advance_keeps_charge (p : Particle) (dt : double) : (advance p dt).charge = p.charge := by
  simp [advance]

theorem tracker_id (p : Particle) (id : uint8_t) : (make_tracker p id).id = id := by
  simp [make_tracker]

/-- Converting to raw words and back gives the struct back. -/
example (p : Particle) : Particle.ofRaw (Particle.toRaw p) = p := Particle.ofRaw_toRaw p
