
public def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000
  let t0 ← IO.monoNanosNow
  let r := run n.toUInt64
  IO.println s!"{r}"
  IO.println s!"ns {(← IO.monoNanosNow) - t0}"
