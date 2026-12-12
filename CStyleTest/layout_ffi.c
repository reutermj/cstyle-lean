// C code sharing CStyle structs with Lean through the generated header.
#include "CStyleTest/basics_structs.h"

uint32_t c_bump_version(uint32_t raw) {
  struct Header h = Header_from_lean(raw);
  h.version++;
  return Header_to_lean(h);
}

lean_obj_res c_set_crc(b_lean_obj_arg bytes, uint16_t crc) {
  struct Frame f = Frame_from_lean(bytes);
  f.crc = crc;
  return Frame_to_lean(f);
}

// Typed structs: Lean passes them as constructor objects of their members.
lean_obj_res c_kick(b_lean_obj_arg raw) {
  struct Particle p = Particle_from_lean(raw);
  p.v += 1.5;
  p.hits += 1;
  p.pos.y = 9;
  return Particle_to_lean(p);
}

lean_obj_res c_track(b_lean_obj_arg raw) {
  struct Tracker t = Tracker_from_lean(raw);
  t.count = 42;
  t.p.x = -1.0;
  return Tracker_to_lean(t);
}

// A handle is its identity, as a C library's pointer to an incomplete struct is an address.
uint64_t c_next_core(uint64_t core) {
  return core + 1;
}
