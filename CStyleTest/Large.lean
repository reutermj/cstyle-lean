module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! A struct of 40 members, over 128 bytes: its proofs once exceeded Lean's recursion limit, and
their cost grew with the square of the member count. -/

struct Large {
  uint8_t m0;
  uint16_t m1;
  uint32_t m2;
  uint64_t m3;
  bool m4;
  int16_t m5;
  uint8_t m6;
  uint16_t m7;
  uint32_t m8;
  uint64_t m9;
  bool m10;
  int16_t m11;
  uint8_t m12;
  uint16_t m13;
  uint32_t m14;
  uint64_t m15;
  bool m16;
  int16_t m17;
  uint8_t m18;
  uint16_t m19;
  uint32_t m20;
  uint64_t m21;
  bool m22;
  int16_t m23;
  uint8_t m24;
  uint16_t m25;
  uint32_t m26;
  uint64_t m27;
  bool m28;
  int16_t m29;
  uint8_t m30;
  uint16_t m31;
  uint32_t m32;
  uint64_t m33;
  bool m34;
  int16_t m35;
  uint8_t flags : 3;
  uint8_t mode : 5;
  uint32_t samples[4];
  bool last;
};

-- `s` is used only through its members, which the unused-variable linter must still see.
#guard_msgs in
static uint64_t touch() {
  struct Large s;
  s.m3 = 7;
  s.m35 = 2;
  s.samples[2] = 5;
  s.mode = 31;
  s.m3 += 1;
  return s.m3 + (uint64_t)s.m35 + (uint64_t)s.samples[2] + (uint64_t)s.mode;
}

#guard touch == 8 + 2 + 5 + 31

#guard_msgs in
static uint32_t peek() {
  struct Large s;
  return s.m32 + s.samples[1];
}

#guard peek == 0

-- A member written last and never read again is no unused variable either.
#guard_msgs in
static uint32_t poke() {
  struct Large s;
  s.m32 = 3;
  return 1;
}

#guard poke == 1

example (s : Large) (f : uint64_t → uint64_t) : (s.modify_m3 f).m9 = s.m9 := by simp
example (s : Large) : (CStyle.CCast.cast s.storage : Large) = s := Large.cast_self _ s.wf
