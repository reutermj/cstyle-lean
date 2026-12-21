module

public import CStyle
meta import CStyle

/-! Lean interop exists where `CStyle.Ext.Lean` is open: `lean struct`, `lean union` and
`c!(...)`. Elsewhere they are errors that say so. -/

uint32_t add(uint32_t a, uint32_t b) {
  return a + b;
}

section
open CStyle.Ext.Lean

lean struct Bag {
  uint32_t items[];
};

typedef lean struct {
  uint32_t n;
} counter_t;

lean union Light {
  On;
  Off;
};

typedef lean union {
  Empty;
  One { uint32_t x; };
} maybe_t;

uint32_t first(struct Bag b) {
  return b.items[0];
}

lean struct Node {
  uint32_t v;
  struct Node *next;
};

-- Lean's dot notation does not reach through a `lean struct`'s members either.
/-- error: an array has no members: `size` is not one -/
#guard_msgs in
uint32_t count(struct Bag b) {
  return b.items.size.toUInt32;
}

/-- error: a pointer has no members: the member it points to is reached with `->` -/
#guard_msgs in
uint32_t next_value(struct Node n) {
  return n.next.v;
}

#guard c!(add(2, 3)) = 5
#guard first { items := #[7, 2] } = 7
#guard (counter_t.mk 4).n = 4

uint32_t set_first(uint32_t a[]) { a[0] = 1; return 0; }

-- A Lean array passed to a call in `c!(...)` is a value, which a write cannot go back to.
/-- error: `set_first` writes through its parameter `a`, so a call of it cannot be in `c!(...)`,
which has nothing to write back to: make the call in a C function -/
#guard_msgs in
example (xs : Array uint32_t) : uint32_t := c!(set_first(xs))
#guard (Light.ofOn : Light) matches .ofOn
end

-- After the section: errors again.
/-- error: `c!(...)` is Lean interop, which needs `open CStyle.Ext.Lean` -/
#guard_msgs in
#check c!(add(2, 3))

/-- error: `lean struct` and `lean union` are Lean interop, which needs `open CStyle.Ext.Lean` -/
#guard_msgs in
lean struct Box {
  uint32_t n;
};

-- `open ... in` opens it for one command.
open CStyle.Ext.Lean in
#guard c!(add(1, 1)) = 2

/-! With the API pattern: the two open together, and each works. -/

section
open CStyle.Ext.Api CStyle.Ext.Lean

uint32_t scale<uint32_t *m>(uint32_t x) {
  return *m * x;
}

#guard c!(scale<3>(2)) = 6
-- Without the call, still C's comparisons.
#guard c!(1 < 2 > (false)) = true
end

/-! Opening the extension adds no names: C functions named after its rules stay unambiguous. -/

section
open CStyle.Ext.Lean

uint32_t cExpr(uint32_t x) {
  return x;
}
bool dLeanStruct(void) {
  return true;
}

example : cExpr 2 = 2 := rfl
#guard dLeanStruct
end

/-- The names opening `CStyle.Ext.Lean` adds: the first component of each name under it. -/
meta def extLeanNames (env : Lean.Environment) : List String :=
  (env.constants.toList.filterMap fun (n, _) =>
      if (`CStyle.Ext.Lean).isPrefixOf n && n != `CStyle.Ext.Lean then
        (n.componentsRev.reverse.drop 3).head?.map toString
      else none).eraseDups

#eval show Lean.CoreM Unit from do
  unless (extLeanNames (← Lean.getEnv)).isEmpty do
    throwError "opening `CStyle.Ext.Lean` adds {extLeanNames (← Lean.getEnv)}"
