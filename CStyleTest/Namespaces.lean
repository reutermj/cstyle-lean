import CStyle

/-! A function in a namespace, with the name of another outside it: each has its own model parameters,
references and place among the exports. -/

open CStyle.Ext.Api CStyle.Ext.Lean

export bool has<const uint32_t *m>(uint32_t d) { return *m == d; }

bool set(uint32_t *out) {
  *out = 1;
  return true;
}

uint32_t count<uint32_t step, uint32_t *total>(uint32_t n) {
  if (n == 0) return 0;
  *total += step;
  return count<step, total>(n - 1) + 1;
}

namespace Same

-- As many model parameters as the one outside.
export bool has<const uint32_t *m>(uint32_t d) { return *m + 1 == d; }

bool calls_it<const uint32_t *m>(uint32_t d) { return has<m>(d); }

-- The reference is another argument than outside.
bool set(uint32_t a, uint32_t *out) {
  *out = a;
  return true;
}

uint32_t calls_set(void) {
  uint32_t x = 0;
  set(7, &x);
  return x;
}

-- A recursive call, where the one outside has more model parameters, and a reference among them.
uint32_t count<uint32_t step>(uint32_t n) {
  if (n == 0) return 0;
  return count<step>(n - 1) + step;
}

end Same

namespace Other

-- Another number of model parameters than outside.
bool has<const uint32_t *m, const uint32_t *k>(uint32_t d) { return *m + *k == d; }

bool calls_it<const uint32_t *m>(uint32_t d) { return has<m, m>(d); }

-- None, where the one outside has some: called without, also by itself.
uint32_t count(uint32_t n) {
  if (n == 0) return 0;
  return count(n - 1) + 10;
}

end Other

bool from_outside(uint32_t m, uint32_t d) { return Same.has<&m>(d) && !has<&m>(d); }

#guard Same.calls_it 1 2
#guard !Same.calls_it 1 1
#guard Same.calls_set == 7
#guard Same.count 3 4 == 12
#guard Other.calls_it 2 4
#guard Other.count 3 == 30
#guard from_outside 1 2
