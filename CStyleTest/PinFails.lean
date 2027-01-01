module

public import CStyle

/-! Properties that fail `#check_pins`, for `CStyleTest.Pins`. -/

open CStyle.Ext.Api

const uint32_t PF_LIMIT = 10;

uint32_t pf_clamp(uint32_t x) {
  return x > PF_LIMIT ? PF_LIMIT : x;
}

-- With the limit wrong, this holds as well: nothing says what it is.
bool prop_pf_clamp(uint32_t x) {
  return pf_clamp(x) == (x > PF_LIMIT ? PF_LIMIT : x);
}

#property prop_pf_clamp by
  intro x
  simp [prop_pf_clamp, pf_clamp]

#pins pf_clamp from prop_pf_clamp by
  intro g h x
  simpa [prop_pf_clamp, pf_clamp] using h x

-- Two functions, each right if the other is.
uint32_t pf_ping(uint32_t x) {
  return x + 1;
}

uint32_t pf_pong(uint32_t x) {
  return x + 1;
}

bool prop_pf_same(uint32_t x) {
  return pf_ping(x) == pf_pong(x);
}

#property prop_pf_same by
  intro x
  simp [prop_pf_same, pf_ping, pf_pong]

#pins pf_ping from prop_pf_same by
  intro g h x
  simpa [pf_ping, pf_pong] using h x

#pins pf_pong from prop_pf_same by
  intro g h x
  have h : pf_ping x = g x := by simpa using h x
  simp [← h, pf_ping, pf_pong]

/-! A function in a namespace with the name of a type is no member of the type: it has to be pinned. Reading
and setting a member, and a value with members given, are not. -/

typedef struct {
  uint32_t x;
  uint32_t y;
} PfPoint;

namespace PfPoint
bool is_origin(PfPoint p) { return p.x == 0 && p.y == 0; }
end PfPoint

-- Declarations of the names that `#pins` gives do not pin it.
public theorem PfPoint.is_origin.pinned : True := trivial
public def PfPoint.is_origin.cPins : String := ""

bool prop_pf_origin(PfPoint p) {
  PfPoint q = { .x = 0 };
  p.x = 0;
  p.y = q.y;
  return PfPoint.is_origin(p);
}
