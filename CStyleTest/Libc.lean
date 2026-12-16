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
  for (uint32_t i = 0; i < 16; i += 1) {
    s[i] = (char)((seed >> (2 * i)) & 3);
  }
  return strnlen(s, n);
}

/-- Byte `i` of the second string for `seed` and `diff`: the first string's, with byte `diff`
changed to one of 0, 1, 127, 128 or 255, so the strings differ there in either direction and as
signed or unsigned bytes. -/
def byteOf2 (seed : uint32_t) (diff : Nat) (i : Nat) : int8_t :=
  if i == diff % 16 then [0, 1, 127, 128, 255][diff / 16 % 5]!.toUInt8.toInt8 else byteOf seed i

static int32_t probeCmp(uint32_t seed, uint32_t diff, size_t n, bool str) {
  char s[16];
  char t[16];
  for (uint32_t i = 0; i < 16; i += 1) {
    s[i] = (char)((seed >> (2 * i)) & 3);
    t[i] = s[i];
  }
  if (diff < 80) {
    uint8_t v = 0;
    switch (diff / 16) {
      case 0: v = 0; break;
      case 1: v = 1; break;
      case 2: v = 127; break;
      case 3: v = 128; break;
      default: v = 255; break;
    }
    t[diff % 16] = (char)v;
  }
  if (str) {
    return strncmp(s, t, n);
  }
  return memcmp(s, t, n);
}

/-- `memcmp` or `strncmp` of the strings for `seed` and `diff`, by the definition. -/
def expectedCmp (seed : uint32_t) (diff : Nat) (n : size_t) (str : Bool) : int32_t :=
  let s := ((List.range 16).map (byteOf seed)).toArray
  let t := if diff < 80 then ((List.range 16).map (byteOf2 seed diff)).toArray else s
  bytesCmpBy str (fun (a : Array int8_t) i => a[i.toNat]!) (·.size) s t n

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
  for seed in seeds.take 600 do
    for diff in List.range 81 do
      for n in ([0, 1, 7, 15, 16, 17, 0 - 1] : List size_t) do
        for str in [false, true] do
          let got := probeCmp seed diff.toUInt32 n str
          let want := expectedCmp seed diff n str
          if got != want then
            failures := failures + 1
            if failures ≤ 5 then
              IO.eprintln s!"{if str then "strncmp" else "memcmp"} differs for seed {seed}, diff {diff}, n {n}: {got} ≠ {want}"
  return if failures == 0 then 0 else 1
