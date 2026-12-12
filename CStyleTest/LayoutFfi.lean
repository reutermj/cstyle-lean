module

public import CStyle
import CStyleTest.Basics

/-! Structs with C's layout passed to C code that reads and writes them as C structs. -/

@[extern "c_bump_version"] opaque cBumpVersion : Header → Header
@[extern "c_set_crc"] opaque cSetCrc (f : @& Frame) (crc : uint16_t) : Frame
@[extern "c_kick"] opaque cKick (p : @& Particle) : Particle
@[extern "c_track"] opaque cTrack (t : @& Tracker) : Tracker

typedef struct ffi_core ffi_core;

-- A handle crosses as a pointer-sized integer, its identity.
@[extern "c_next_core"] opaque cNextCore : ffi_core.«*» → ffi_core.«*»

public def main : IO UInt32 := do
  let h := cBumpVersion (make_header 513)
  let f := cSetCrc (make_frame 0xFEDCBA9876543210 (-2)) 0x123
  let p := cKick (advance (make_particle 2.0) 0.5)
  let t := cTrack (make_tracker p 3)
  let c := cNextCore ⟨4⟩
  if h.version == 3 && h.kind == 5 && h.urgent && h.length == 513 && h.delta == -3 &&
      f.crc == 0x123 && f.tag == 5 && f.id == 0xFEDCBA9876543210 && f.last && f.offset == -2 &&
      p.x == 1.0 && p.v == 3.5 && p.hits == 2 && p.tag.y == 7 && p.alive && p.charge == -2 &&
      p.pos.x == 0 && p.pos.y == 9 &&
      t.p.x == -1.0 && t.p.v == 3.5 && t.p.pos.y == 9 && t.count == 42 && t.id == 3 &&
      c == ⟨5⟩ then
    return 0
  IO.eprintln s!"C changed more than one member: {repr h}, {repr f}, {repr p}, {repr t}, {repr c}"
  return 1
