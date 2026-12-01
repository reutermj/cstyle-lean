module

public import CStyle
import CStyleTest.Basics

/-! Structs with C's layout passed to C code that reads and writes them as C structs. -/

@[extern "c_bump_version"] opaque cBumpVersion : Header → Header
@[extern "c_set_crc"] opaque cSetCrc (f : @& Frame) (crc : uint16_t) : Frame

public def main : IO UInt32 := do
  let h := cBumpVersion (make_header 513)
  let f := cSetCrc (make_frame 0xFEDCBA9876543210 (-2)) 0x123
  if h.version == 3 && h.kind == 5 && h.urgent && h.length == 513 && h.delta == -3 &&
      f.crc == 0x123 && f.tag == 5 && f.id == 0xFEDCBA9876543210 && f.last && f.offset == -2 then
    return 0
  IO.eprintln s!"C changed more than one member: {repr h}, {repr f}"
  return 1
