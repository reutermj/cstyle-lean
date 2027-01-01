module

public import CStyle
public import CStyleTest.Store.Table

/-! Headers in a namespace, functions of one name in several, and the other forms that a function about
any provider can have. -/

open CStyle.Ext.Api

namespace Net

-- Types and constants of a header are ordinary ones. Its struct has a tag of another name.
#header conn {
  typedef struct conn_state conn;
  typedef struct {
    uint32_t bytes;
  } Frame;
  const uint32_t MTU = 1500;

  conn open_conn(uint32_t limit);
  extern bool send(struct conn_state *c, Frame frame);
  uint32_t sent(const conn *c);
}

bool fits(Frame frame) {
  return frame.bytes <= MTU;
}

-- A frame that was sent counts.
bool prop_sent_counts(conn c, Frame frame) {
  uint32_t before = sent(&c);
  if (!fits(frame) || !send(&c, frame)) return true;
  return sent(&c) == before + frame.bytes;
}

end Net

/-! A provider's functions have the names of the calls, in the namespace of the `#provide`. -/

namespace Wire

typedef struct {
  uint32_t total;
} wire;

/--
warning: Variable name `limit` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _limit

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
wire open_conn(uint32_t limit) {
  wire w = {};
  return w;
}

bool send(wire *w, Net.Frame frame) {
  w->total += frame.bytes;
  return true;
}

uint32_t sent(const wire *w) {
  return w->total;
}

#provide Net.conn with wire

#property Net.prop_sent_counts of wire by
  intro w frame
  cases h : Net.fits frame <;> simp [Net.prop_sent_counts, send, sent, h]

end Wire

-- The names from outside.
theorem wire_counts (w : Wire.wire) (f : Net.Frame) : Net.prop_sent_counts w f = true :=
  Net.prop_sent_counts.holds.Wire.wire w f

/-! Both could be meant. -/

typedef struct {
  uint32_t n;
} both;

/--
warning: Variable name `limit` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _limit

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
both both.open_conn(uint32_t limit) {
  both b = {};
  return b;
}

namespace Both
/--
warning: Variable name `limit` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _limit

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
both open_conn(uint32_t limit) {
  both b = {};
  return b;
}

/--
error: both `both.open_conn` and `Both.open_conn` could be `open_conn`: say which, `#provide Net.conn with both { .open_conn = both.open_conn }`
-/
#guard_msgs in
#provide Net.conn with both
end Both

/-! Other forms of a function about any store: the store returned, as a model parameter, private,
calling itself, and by value. -/

kv_store with_word(kv_store store, uint32_t key, uint32_t word) {
  uint32_t words[1] = {word};
  kv_put(&store, key, words, 1);
  return store;
}

bool same_count<const kv_store *store>(kv_store other) {
  return kv_count(store) == kv_count(&other);
}

static uint32_t fill(kv_store *store, uint32_t n) {
  if (n == 0) return kv_count(store);
  *store = with_word(*store, n - 1, n);
  return fill(store, n - 1);
}

static bool witness_forms(void) {
  kv_store store = kv_new();
  kv_store copy = store;
  uint32_t n = fill(&store, 3);
  if (n != 3 || kv_count(&copy) != 0) return false;
  return same_count<&store>(with_word(with_word(with_word(copy, 1, 1), 2, 2), 3, 3));
}

#witness witness_forms of table

-- Calls within calls: elaborating one twice at each level would never end.
uint32_t words_of_many(kv_store s) {
  s = with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(with_word(s, 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1), 1, 1);
  return kv_count(&s);
}

uint32_t count_of(kv_store store) {
  return kv_count(&store);
}

-- A store passed on as it is made: of the same type as the function's others.
bool witness_new_is_empty(void) {
  kv_store store = kv_new();
  return count_of(kv_new()) == kv_count(&store);
}

#witness witness_new_is_empty of table

/-! A store that is an array of stores, as its functions take it: `table tables[]`. The type is Lean's,
as C has no name for an array of two. -/

public section

abbrev pair := Vector table 2

/--
warning: `@[expose]` has no effect; this declaration would be exposed by default
-/
#guard_msgs in
@[expose] instance : CArray pair table where
  get a i := a.toArray[i]!
  modify a i f := ⟨a.toArray.modify i f, by simp⟩
  getU a i := a.toArray[i.toNat]!
  modifyU a i f := ⟨a.toArray.modify i.toNat f, by simp⟩
  toArray a := a.toArray
  size _ := 2

@[expose] def pair.kv_new : pair := Vector.replicate 2 (table.kv_new)

end

enum kv_status pair.kv_put(table tables[], uint32_t key, const uint32_t words[], uint32_t n) {
  return table.kv_put(&tables[key % 2], key / 2, words, n);
}

enum kv_status pair.kv_get(const table tables[], uint32_t key, uint32_t *word) {
  return table.kv_get(&tables[key % 2], key / 2, word);
}

uint32_t pair.kv_count(const table tables[]) {
  return table.kv_count(&tables[0]) + table.kv_count(&tables[1]);
}

#provide kv_store with pair

#witness witness_forms of pair
#witness witness_put_succeeds of pair

-- Another name of it is the same provider.
public abbrev couple := Vector table 2

/--
error: `couple` is the same type as `pair`, which provides `kv_store` already
-/
#guard_msgs in
#provide kv_store with couple {
  .kv_new = pair.kv_new, .kv_put = pair.kv_put, .kv_get = pair.kv_get, .kv_count = pair.kv_count,
}
