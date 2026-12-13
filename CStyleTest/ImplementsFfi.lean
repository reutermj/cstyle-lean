module

import CStyleTest.Implements

/-! C calling the implementations of `CStyleTest.Implements` through their C functions, which the
module's initialization has readied. -/

@[extern "run_implements_ffi"] opaque runImplementsFfi : UInt32 → BaseIO UInt32

public def main : IO UInt32 := do
  let failed ← runImplementsFfi 0
  if failed != 0 then IO.eprintln s!"check {failed} in implements_ffi.c failed"
  return failed
