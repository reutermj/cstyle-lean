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
