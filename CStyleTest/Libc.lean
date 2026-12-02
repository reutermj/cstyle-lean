module

public import CStyle

/-!
C library functions that calls compile to (`c_call`) against the definitions they stand for.
On a compiler with fixed arrays, `strnlen` of a local `char` array calls C's `strnlen`; this
compares it with `strnlenBy` over the same bytes. Elsewhere both sides are the same loop.
-/

/-- Byte `i` of the test string for `seed`: two bits of it, so a quarter of the bytes are zero,
and a seed whose pairs of bits are all nonzero has none. -/
def byteOf (seed : uint32_t) (i : Nat) : int8_t :=
  ((seed >>> (2 * i).toUInt32) &&& 3).toUInt8.toInt8

static size_t probe(uint32_t seed, size_t n) {
  char s[16];
  for (uint32_t i = 0; i < 16; i++) {
    s[i] = (char)((seed >> (2 * i)) & 3);
  }
  return strnlen(s, n);
}

/-- `strnlen` of the bytes for `seed`, by the definition. -/
def expected (seed : uint32_t) (n : size_t) : size_t :=
  strnlenBy (fun (a : Array int8_t) i => a[i.toNat]!) (·.size) ((List.range 16).map (byteOf seed)).toArray n

public def main : IO UInt32 := do
  -- Every zero position, none (all pairs `11`), and bounds below, at and past the size.
  let seeds := (List.range 4096).map (fun k => (k * 2654435761 % 4294967296).toUInt32) ++
    [0, 0xFFFFFFFF, 0xFFFFFFFC, 0x3FFFFFFF, 0xFFFF3FFF]
  let mut failures := 0
  for seed in seeds do
    for n in ([0, 1, 7, 15, 16, 17, 1000, 0 - 1] : List size_t) do
      if probe seed n != expected seed n then
        failures := failures + 1
        if failures ≤ 5 then
          IO.eprintln s!"strnlen differs for seed {seed}, n {n}: {probe seed n} ≠ {expected seed n}"
  return if failures == 0 then 0 else 1
