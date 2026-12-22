module

public import CStyleTest.Printed
meta import CStyleTest.Printed

/-! The programs `CStyleTest/Printed.lean` prints, run by their semantics (`CStyle.CSem`), against
the Lean functions they were printed from, on every combination of a few values: the edges of each
type, small numbers and the bounds of the arrays. `docs/compilers/fuzz.py --printed` compares the
semantics with GCC. -/

open CStyle.Ext.Api CStyle.CAst

def P : Prog := c_ast% CStyleTest.Printed

def u32s : List UInt32 := [0, 1, 2, 3, 5, 7, 8, 13, 299, 300, 0x7fffffff, 0x80000000, 0xffffffff]
def i32s : List Int32 := [0, 1, -1, 2, 3, -7, 8, 97, 2147483647, -2147483648]
def u64s : List UInt64 := [0, 1, 3, 100, 0xffffffff, 0x8000000000000000, 0xffffffffffffffff]
def i64s : List Int64 := [0, 1, -1, 5, 70, -9223372036854775807 - 1, 9223372036854775807]

/-- An array whose reads out of bounds are `default` without a panic, whose message and backtrace
would take most of the test's time. -/
structure Arr (α : Type) where
  a : Array α

instance [Inhabited α] : CArray (Arr α) α where
  get x i := x.a.getD i default
  modify x i f := ⟨x.a.modify i f⟩
  getU x i := x.a.getD i.toNat default
  modifyU x i f := ⟨x.a.modify i.toNat f⟩
  toArray x := x.a
  size x := x.a.size

/-- The static variables as the semantics has them. -/
def G (table : Arr UInt32) (total : Int16) (next : UInt32) (flags : Arr UInt8) : Globals :=
  { vars := [("total", .i16, total.toInt), ("next", .u32, next.toNat), ("last", .ptr "dev", 0)],
    arrs := [("table", .u32, table.a.toList.map (·.toNat)),
      ("flags", .u8, flags.a.toList.map (·.toNat))] }

def tables : List (Arr UInt32) :=
  [⟨#[1, 2, 3, 0, 0, 0, 0, 0]⟩, ⟨#[9, 8, 7, 6, 5, 4, 3, 0xffffffff]⟩]
def flagss : List (Arr UInt8) := [⟨.replicate 300 0⟩, ⟨.ofFn (n := 300) fun i => i.val.toUInt8⟩]
def totals : List Int16 := [-3, 32767]

/-- The static variables, for a function that uses none. -/
def G0 : Globals := G ⟨#[]⟩ 0 0 ⟨#[]⟩

/-- Whether calling `f` with `args` from `g` returns `r`, writes `outs` and leaves `g'`. -/
def runs (f : String) (args : List Int) (g : Globals) (r : Option Int) (outs : List Int)
    (g' : Globals) : Bool :=
  P.call .wrapv 100000 f args g == .ok (r, outs, g')

/-- Whether `p` holds for every static state and every element of `xs`. -/
def everywhere (xs : List α) (p : Arr UInt32 → Int16 → UInt32 → Arr UInt8 → α → Bool) : Bool :=
  tables.all fun t => totals.all fun s => [7, 0xffffffff].all fun n => flagss.all fun f =>
    xs.all (p t s n f)

def pairs (xs : List α) (ys : List β) : List (α × β) := xs.flatMap fun x => ys.map (x, ·)

#guard everywhere [()] fun t s n f _ =>
  let r := ring_next.impl n
  runs "ring_next" [] (G t s n f) (some r.1.toNat) [] (G t s r.2 f)

#guard (pairs i32s (pairs i32s u32s)).all fun (a, b, n) =>
  runs "arith32" [a.toInt, b.toInt, n.toNat] G0 (some (arith32.impl a b n).toInt) [] G0

#guard (pairs i64s (pairs i64s i32s)).all fun (a, b, n) =>
  runs "arith64" [a.toInt, b.toInt, n.toInt] G0 (some (arith64.impl a b n).toInt) [] G0

#guard (pairs [0, 1, 200, 255] (pairs [0, -1, 127, -128] (pairs [0, 9, 65535]
    (pairs [0, -1, -32768, 32767] [true, false])))).all fun (a, b, c, d, e) =>
  runs "narrow" [a.toNat, b.toInt, c.toNat, d.toInt, if e then 1 else 0] G0
    (some (narrow.impl a b c d e).toNat) [] G0

#guard (pairs u32s (pairs u64s [0, 101, 0xffffffffffffffff])).all fun (a, b, c) =>
  runs "wide" [a.toNat, b.toNat, c.toNat] G0 (some (wide.impl a b c).toNat) [] G0

#guard (pairs u32s (pairs u32s u32s)).all fun (a, b, c) =>
  runs "group" [a.toNat, b.toNat, c.toNat] G0 (some (group.impl a b c).toNat) [] G0

#guard everywhere (pairs u32s (pairs i32s [0, 7, 255])) fun t s n f (i, j, k) =>
  runs "lookup" [i.toNat, j.toInt, k.toNat] (G t s n f) (some (lookup.impl t f i j k).toNat) []
    (G t s n f)

#guard everywhere (pairs u32s (pairs i32s [0, 7, 255])) fun t s n f (i, j, v) =>
  let (_, t', f') := update.impl t f i j v
  runs "update" [i.toNat, j.toInt, v.toNat] (G t s n f) none [] (G t' s n f')

-- `entry` reads `table` without a test, as its precondition lets it.
#guard everywhere (pairs u32s [0, 1, 2, 3, 4, 0xffffffff]) fun t s n f (i, j) =>
  runs "entries" [i.toNat, j.toNat] (G t s n f) (some (entries.impl t i j).toNat) [] (G t s n f)

#guard everywhere (pairs u32s (pairs [0, 1, 3, 9] [0, 5, 8, 0xffffffff])) fun t s n f (i, b, p) =>
  let (r, t', s', n', p') := stale.impl t s n i b p
  runs "stale" [i.toNat, b.toNat, p.toNat] (G t s n f) (some r.toNat) [p'.toNat] (G t' s' n' f)

#guard everywhere (pairs u32s i32s) fun t s n f (m, k) =>
  let (r, t', n') := loops.impl t n m k
  runs "loops" [m.toNat, k.toInt] (G t s n f) (some r.toNat) [] (G t' s n' f)

#guard u32s.all fun n =>
  runs "skips" [n.toNat] G0 (some (skips.impl n).toNat) [] G0

#guard everywhere (pairs u32s (pairs i32s [0, 1, 8])) fun t s n f (x, y, o) =>
  let (r, t', s', o') := dispatch.impl t s x y o
  runs "dispatch" [x.toNat, y.toInt, o.toNat] (G t s n f) (some r.toNat) [o'.toNat] (G t' s' n f)

#guard everywhere (pairs u32s (pairs u32s [0, 4])) fun t s n f (i, v, o) =>
  let (r, t', s', o') := put t s i v o
  runs "put" [i.toNat, v.toNat, o.toNat] (G t s n f) (some (if r then 1 else 0)) [o'.toNat]
    (G t' s' n f)

#guard [0, 1, 2, 5, 12, 13, 40].all fun n =>
  runs "fact" [n.toNat] G0 (some (fact n).toNat) [] G0

#guard u64s.all fun x => runs "mix" [x.toNat] G0 (some (mix x).toNat) [] G0

/-! What the semantics says is undefined. -/

/-- The program of one function `f`, with parameters `ps` and body `b`, returning `int32_t`. -/
def one (ps : List (String × Ty)) (b : S) (g : Globals := {}) : Prog :=
  ⟨[⟨"f", "", ps, [], some .i32, false, b, [], []⟩], g⟩

/-- What calling `p`'s `f` with `args` gives, the same in both dialects. -/
def both (p : Prog) (args : List Int) : Option (Res (Option Int × List Int × Globals)) :=
  let r := p.call .wrapv 10 "f" args
  if p.call .iso 10 "f" args = r then some r else none

-- An index the printer left unchecked, and the least `int` divided by -1.
#guard both (one [("i", .u32)] (.ret (some (.index .u32 "a" (.const 2) (.var .u32 "i"))))
  { arrs := [("a", .u32, [5, 6])] }) [2] == some .ub
#guard both (one [("a", .i32), ("b", .i32)]
  (.ret (some (.bin .div .i32 (.var .i32 "a") (.var .i32 "b"))))) [-2147483648, -1] == some .ub
-- A constant outside its type, which C would give another type.
#guard both (one [] (.ret (some (.lit .i32 3000000000)))) [] == some .ub
-- Arithmetic narrower than `int`, which C never does.
#guard both (one [("a", .u8)] (.ret (some (.bin .add .u8 (.var .u8 "a") (.lit .u8 1))))) [255] ==
  some .ub
-- A loop that does not end runs out of fuel.
#guard (one [] (.while (.lit .bool 1) .skip)).call .wrapv 1000 "f" [] == .fuel
-- What a block declares ends with it.
#guard both (one [] (.seq (.decl .i32 "int" "x" (.lit .i32 1)) (.seq (.ite (.lit .bool 1)
    (.decl .i32 "int" "x" (.lit .i32 2)) .skip) (.ret (some (.var .i32 "x")))))) [] ==
  some (.ok (some 1, [], {}))
-- A value stored to a variable, and one returned, are converted to the declared type.
#guard both (one [("a", .i32)] (.seq (.decl .u8 "uint8_t" "x" (.var .i32 "a"))
  (.ret (some (.var .u8 "x"))))) [300] == some (.ok (some 44, [], {}))
-- An operand whose type is not its operator's, which C would convert first: `a / 2u` divides
-- `(uint32_t)a`, which the program must say.
#guard both (one [("a", .i32)] (.ret (some (.bin .div .u32 (.var .i32 "a") (.lit .u32 2))))) [-1] ==
  some .ub
#guard both ⟨[⟨"f", "", [("a", .i32)], [], some .u32, false,
    .ret (some (.bin .div .u32 (.cast .u32 .i32 (.var .i32 "a")) (.lit .u32 2))), [], []⟩], {}⟩ [-1] ==
  some (.ok (some 2147483647, [], {}))
-- A variable read as another type than it is declared with.
#guard both (one [("a", .u8)] (.ret (some (.var .i32 "a")))) [1] == some .ub
#guard both (one [("a", .i64)] (.ret (some (.var .i64 "a")))) [-1] == some (.ok (some (-1), [], {}))
#guard both (one [("a", .u8)] (.ret (some (.var .u8 "a")))) [-1] == some (.ok (some 255, [], {}))
-- Two pointers to one variable.
#guard both ⟨[⟨"f", "", [("a", .i32)], [], some .i32, false,
    .seq (.call none "g" [.ref "a", .ref "a"]) (.ret (some (.var .i32 "a"))), [], []⟩,
  ⟨"g", "", [("*p", .i32), ("*q", .i32)], ["*p", "*q"], none, true, .skip, [], []⟩], {}⟩ [1] == some .ub

/-! A signed result outside its type: undefined under ISO C, wrapped with `-fwrapv`. -/

/-- `a op b` in `int32_t`, under ISO C and with `-fwrapv`. -/
def op32 (op : Op) (a b : Int) : Res (Option Int × List Int × Globals) ×
    Res (Option Int × List Int × Globals) :=
  let p := one [("a", .i32), ("b", .i32)] (.ret (some (.bin op .i32 (.var .i32 "a")
    (.var .i32 "b"))))
  (p.call .iso 10 "f" [a, b], p.call .wrapv 10 "f" [a, b])

#guard op32 .add 2147483647 1 == (.ub, .ok (some (-2147483648), [], {}))
#guard op32 .add 2147483646 1 == (.ok (some 2147483647, [], {}), .ok (some 2147483647, [], {}))
#guard op32 .sub (-2147483648) 1 == (.ub, .ok (some 2147483647, [], {}))
#guard op32 .mul 65536 32768 == (.ub, .ok (some (-2147483648), [], {}))
#guard op32 .mul (-65536) 32768 ==
  (.ok (some (-2147483648), [], {}), .ok (some (-2147483648), [], {}))
-- `<<` of a negative value, and into the sign bit.
#guard op32 .shl (-1) 1 == (.ub, .ok (some (-2), [], {}))
#guard op32 .shl 1 31 == (.ub, .ok (some (-2147483648), [], {}))
#guard op32 .shl 1 30 == (.ok (some 1073741824, [], {}), .ok (some 1073741824, [], {}))
-- A count outside `[0, 32)` is undefined in both.
#guard op32 .shl 1 32 == (.ub, .ub)
-- Unsigned arithmetic wraps in both.
#guard both (one [("a", .u32)] (.ret (some (.cast .i32 .u32 (.bin .add .u32 (.var .u32 "a")
  (.lit .u32 1)))))) [4294967295] == some (.ok (some 0, [], {}))
-- `-` of the least `int`.
#guard (one [("a", .i32)] (.ret (some (.neg .i32 (.var .i32 "a"))))).call .iso 10 "f"
  [-2147483648] == .ub
#guard (one [("a", .i32)] (.ret (some (.neg .i32 (.var .i32 "a"))))).call .wrapv 10 "f"
  [-2147483648] == .ok (some (-2147483648), [], {})
-- `~`, which does not overflow.
#guard both (one [("a", .i32)] (.ret (some (.compl .i32 (.var .i32 "a"))))) [-2147483648] ==
  some (.ok (some 2147483647, [], {}))

/-! A struct or union used as a whole value, which the semantics does not hold, is outside it:
neither an integer nor undefined. -/

typedef struct { int32_t x; int32_t y; } PP;
static PP gp;
static PP ps[2];

PP sr(PP p) { return p; }
int32_t sg(void) { PP q = gp; gp = q; return 1; }
PP se(void) { return ps[0]; }

#guard (c_ast% [sr]).call .wrapv 10 "sr" [123456789012] == .outside
#guard (c_ast% [sg]).call .wrapv 10 "sg" [] == .outside
#guard (c_ast% [se]).call .wrapv 10 "se" [] == .outside
