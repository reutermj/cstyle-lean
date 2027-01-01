module

public import CStyle
public import CStyleTest.Store.Proofs

/-! What `#header`, `#provide` and `of` refuse. -/

/-! Without the extension. -/

/--
error: `#header` is the API pattern's, which needs `open CStyle.Ext.Api`
-/
#guard_msgs in
#header closed {
  typedef struct closed closed;
  closed closed_new(void);
}
/--
error: `#provide` is the API pattern's, which needs `open CStyle.Ext.Api`
-/
#guard_msgs in
#provide kv_store with uint32_t

open CStyle.Ext.Api

/-! ## Headers -/

/--
error: declare the header's struct first: `typedef struct h_none h_none;`
-/
#guard_msgs in
#header h_none {
  typedef struct other other;
  void f(other *o);
}

/--
error: this header has no prototypes
-/
#guard_msgs in
#header h_empty {
  typedef struct h_empty h_empty;
}

/--
error: declare the header's struct first: `typedef struct h_late h_late;`
-/
#guard_msgs in
#header h_late {
  h_late late_new(void);
  typedef struct h_late h_late;
}

/--
error: `h_twice` is declared twice
-/
#guard_msgs in
#header h_twice {
  typedef struct h_twice h_twice;
  struct h_twice;
  h_twice twice_new(void);
}

/--
error: `pt_new` is declared twice
-/
#guard_msgs in
#header h_proto_twice {
  typedef struct h_proto_twice h_proto_twice;
  h_proto_twice pt_new(void);
  h_proto_twice pt_new(void);
}

/--
error: a header has no bodies: `body_size` is a prototype here, `uint32_t body_size(const h_body *h);`, and each provider has its own. A function that is the same for every provider goes after the header
-/
#guard_msgs in
#header h_body {
  typedef struct h_body h_body;
  uint32_t body_size(const h_body *h) { return 0; }
}

/--
error: `static_new` is `static`, this file's own: a header has the calls that others make
-/
#guard_msgs in
#header h_static {
  typedef struct h_static h_static;
  static h_static static_new(void);
}

/--
error: a header has no variables: what a provider keeps is in its struct
-/
#guard_msgs in
#header h_variable {
  typedef struct h_variable h_variable;
  static uint32_t count;
}

/--
error: a header is plain C: its prototypes have no `export` and no model parameters, `f<...>`
-/
#guard_msgs in
#header h_model {
  typedef struct h_model h_model;
  uint32_t size<const h_model *h>(void);
}

/--
error: a header is plain C: its prototypes have no `export` and no model parameters, `f<...>`
-/
#guard_msgs in
#header h_export {
  typedef struct h_export h_export;
  export h_export export_new(void);
}

/--
error: `h_members` is declared already: a header's struct is incomplete, `typedef struct h_members h_members;`, or another header's, `typedef other_struct h_members;`
-/
#guard_msgs in
#header h_members {
  typedef struct { uint32_t x; } h_members;
  h_members members_new(void);
}

/--
error: `slot` is declared already
-/
#guard_msgs in
#header slot {
  typedef struct slot slot;
  slot s_new(void);
}

/--
error: `h_complete` is declared already: a header's struct is incomplete, `typedef struct h_complete h_complete;`, or another header's, `typedef other_struct h_complete;`
-/
#guard_msgs in
#header h_complete {
  typedef slot h_complete;
  h_complete complete_new(void);
}

/--
error: a header is about a struct, not a union
-/
#guard_msgs in
#header h_union {
  union h_union;
  struct h_union union_new(void);
}

/--
error: `limit` does not take or return `h_of_none`, so a call of it would not say of which one
-/
#guard_msgs in
#header h_of_none {
  typedef struct h_of_none h_of_none;
  uint32_t limit(void);
}

/--
error: `kv_store` is the struct of another header: a prototype here is about `h_other` alone. To build on that header, declare `typedef kv_store h_other;`
-/
#guard_msgs in
#header h_other {
  typedef struct h_other h_other;
  void copy(h_other *to, const kv_store *from);
}

/--
error: `slot_new` is defined already, and a header's prototype is the name of every provider's function: a provider's own goes in a namespace, such as its type's
-/
#guard_msgs in
#header h_defined {
  typedef struct h_defined h_defined;
  h_defined slot_new(void);
}

/--
error: a prototype takes the header's struct by value or by pointer: an array of them, or a pointer to a pointer, is not supported
-/
#guard_msgs in
#header h_array {
  typedef struct h_array h_array;
  void all(h_array hs[], uint32_t n);
}

/--
error: a prototype takes the header's struct by value or by pointer: an array of them, or a pointer to a pointer, is not supported
-/
#guard_msgs in
#header h_out {
  typedef struct h_out h_out;
  void find(h_out **out);
}

/--
error: a prototype returns the header's struct by value: a pointer to one is not supported
-/
#guard_msgs in
#header h_pointer {
  typedef struct h_pointer h_pointer;
  h_pointer *make(void);
}

/--
error: write `struct h_tag`: `h_tag` is a struct tag, not a `typedef` name
-/
#guard_msgs in
#header h_tag {
  struct h_tag;
  h_tag tag_new(void);
}

/--
error: a header's struct has no dots in its name: declare the header in `namespace a`
-/
#guard_msgs in
#header a.b {
  typedef struct b b;
}

/--
error: an array of pointers as a parameter is not supported
-/
#guard_msgs in
#header h_pointers {
  typedef struct h_pointers h_pointers;
  void names(h_pointers *h, const uint32_t *words[], uint32_t n);
}

-- Types alone: no struct, and no prototype that would need it first.
/--
error: this header does not declare `h_types`: it needs `typedef struct h_types h_types;`
-/
#guard_msgs in
#header h_types {
  const uint32_t H_LIMIT = 3;
}

/-! ## Functions about any provider -/

-- The struct is a function's alone to name.
/--
error: `kv_store` is the struct of a header, which each provider decides: only a function can name it
-/
#guard_msgs in
typedef struct {
  kv_store store;
} holder;

/--
error: `kv_store` is the struct of a header, which each provider decides: only a function can name it
-/
#guard_msgs in
typedef kv_store my_store;

struct kv_store *tagged(void);

/--
error: `kv_cache` is a `typedef` name: write `kv_cache` without `struct`
-/
#guard_msgs in
bool spelled(struct kv_cache *cache) {
  return true;
}

/--
error: `store` is of a header's struct, which each provider decides: nothing but its header's calls can make one: give it the result of a call, or another one
-/
#guard_msgs in
uint32_t no_value(void) {
  kv_store store;
  return kv_count(&store);
}

/--
error: `store` is of a header's struct, which each provider decides: nothing but its header's calls can make one: give it the result of a call, or another one
-/
#guard_msgs in
uint32_t zero_value(void) {
  kv_store store = {};
  return kv_count(&store);
}

/--
error: `stores` is of a header's struct, which each provider decides: an array of them is not supported
-/
#guard_msgs in
uint32_t array_of(void) {
  kv_store stores[2];
  return kv_count(&stores[0]);
}

/--
error: `exported` names the struct of the header `kv_store`, which each provider decides, so C cannot call it: it cannot be `export`
-/
#guard_msgs in
export uint32_t exported(const kv_store *store) {
  return kv_count(store);
}

bool is_odd_store(const kv_store *store, uint32_t n);
/--
error: functions calling each other, declared by a prototype, cannot be about a header's struct: `is_even_store` names `kv_store`
-/
#guard_msgs in
bool is_even_store(const kv_store *store, uint32_t n) {
  if (n == 0) return true;
  return is_odd_store(store, n - 1);
}

-- A slot where a store is meant: C takes no pointer to another struct.
/--
error: this function is about any `kv_store`, so what it passes to `has_key` here has to be its own `kv_store`, not a `slot`
-/
#guard_msgs in
bool mixed(const kv_store *store) {
  slot s = slot_new();
  return has_key(&s, 1);
}

-- Nor one where it is written, or another header's.
#header h_mixed {
  typedef struct h_mixed h_mixed;
  h_mixed mixed_new(void);
}
/--
error: this function is about any `kv_store`, so what it passes to `kv_put` here has to be its own `kv_store`, not a `slot`
---
error: Type mismatch
  r✝.snd
has type
  __kv_store
but is expected to have type
  slot
-/
#guard_msgs in
bool mixed_put(const kv_store *store, const uint32_t words[]) {
  slot s = slot_new();
  return kv_put(&s, 1, words, 1) == KV_OK;
}
/--
error: this function is about any `kv_store`, so what it passes to `kv_count` here has to be its own `kv_store`, not a `h_mixed`
-/
#guard_msgs in
bool mixed_headers(const kv_store *store, h_mixed other) {
  return kv_count(&other) == kv_count(store);
}

uint32_t count_by_value(kv_store store) {
  return kv_count(&store);
}

-- What no call says of a store.
/--
error: `store` is of a header's struct, which each provider decides: neither it nor a pointer to it can be compared or be a condition: use what its header's calls say of it
-/
#guard_msgs in
bool compared(kv_store store, kv_store other) {
  return store == other;
}
/--
error: `store` is of a header's struct, which each provider decides: neither it nor a pointer to it can be compared or be a condition: use what its header's calls say of it
-/
#guard_msgs in
bool compared_pointer(const kv_store *store) {
  return store != NULL;
}
/--
error: `used` is no member: each provider decides what is in a `kv_store`, and only the header's calls say of it
-/
#guard_msgs in
bool member(kv_store store) {
  return store.used;
}
/--
error: `used` is no member: each provider decides what is in a `kv_store`, and only the header's calls say of it
-/
#guard_msgs in
bool pointed_member(const kv_store *store) {
  return store->used;
}

/--
error: `store` is of a header's struct, which each provider decides: neither it nor a pointer to it can be compared or be a condition: use what its header's calls say of it
-/
#guard_msgs in
bool as_condition(const kv_store *store) {
  if (store) return true;
  return false;
}
/--
error: `store` is of a header's struct, which each provider decides: neither it nor a pointer to it can be compared or be a condition: use what its header's calls say of it
-/
#guard_msgs in
bool not_it(const kv_store *store) {
  return !store;
}
/--
error: `store` is of a header's struct, which each provider decides: neither it nor a pointer to it can be compared or be a condition: use what its header's calls say of it
-/
#guard_msgs in
bool pointed_compared(const kv_store *store, const kv_store *other) {
  return *store == *other;
}
/--
error: `kv_count` uses its parameter `arg1` only for what it points to, so the argument for it cannot be `NULL`
-/
#guard_msgs in
bool no_store(void) {
  return kv_count(NULL) == 0;
}
/--
error: `count_by_value` takes a `kv_store` here, not a number
-/
#guard_msgs in
bool a_number(void) {
  return count_by_value(3) == 0;
}
/--
error: another name for a header's struct is not supported: write `h_renamed` for `h_again`
-/
#guard_msgs in
#header h_renamed {
  typedef struct h_renamed h_renamed;
  typedef h_renamed h_again;
  h_again again_new(void);
}

-- Nothing says which store.
/--
error: `prop_new_is_empty` is about any `kv_store`, and neither its parameters nor its result say which: only a function that names `kv_store` itself can call it
-/
#guard_msgs in
bool which_store(void) {
  return prop_new_is_empty(1);
}

-- A type that provides nothing.
/--
error: `has_key` is about any `kv_store`, and `uint32_t` does not provide that: it needs `#provide kv_store with uint32_t`
-/
#guard_msgs in
bool not_a_store(uint32_t x) {
  return has_key(&x, 1);
}

/-! ## Providers -/

/--
error: `slot` is not declared by a `#header`
-/
#guard_msgs in
#provide slot with table

/--
error: `kv_cache` is a header's struct, not a type that provides one
-/
#guard_msgs in
#provide kv_store with kv_cache

/--
error: `slot_new` is not a type
-/
#guard_msgs in
#provide kv_store with slot_new

/--
error: `slot` provides `kv_store` already
-/
#guard_msgs in
#provide kv_store with slot

typedef struct {
  uint32_t kv_count;
  uint32_t word;
} cell;

-- Calls are missing, and a member is no call.
/--
error: `cell` lacks calls of `kv_store`. Define each as `cell.<call>`, or say which function it is, `#provide kv_store with cell { .<call> = <function> }`:
  `kv_new`, `kv_store kv_new(void);`
  `kv_put`, `enum kv_status kv_put(kv_store *store, uint32_t key, const uint32_t words[], uint32_t n);`
  `kv_get`, `enum kv_status kv_get(const kv_store *store, uint32_t key, uint32_t *word);`
  `kv_count`, `uint32_t kv_count(const kv_store *);`
-/
#guard_msgs in
#provide kv_store with cell

/--
error: `cell` does not provide `kv_store`, which every `kv_cache` is too: it needs `#provide kv_store with cell` before this
-/
#guard_msgs in
#provide kv_cache with cell

cell cell_new(void) {
  cell c = {};
  return c;
}
/--
warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `n` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _n

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
enum kv_status cell_put(cell *c, uint32_t key, const uint32_t words[], uint32_t n) {
  c->word = words[0];
  return KV_OK;
}
-- It compares the pointer, so that it takes one.
/--
warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
enum kv_status cell_get(const cell *c, uint32_t key, uint32_t *word) {
  if (word == NULL) return KV_MISSING;
  *word = c->word;
  return KV_OK;
}
/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
uint32_t cell_count(const cell *c) {
  return 1;
}

-- What does not fit its prototype.
/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `words` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _words

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
enum kv_status cell_put3(cell *c, uint32_t key, const uint32_t words[]) {
  return KV_OK;
}
/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `words` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _words

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `n` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _n

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
enum kv_status cell_put_bytes(cell *c, uint32_t key, const uint8_t words[], uint32_t n) {
  return KV_OK;
}
/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `word` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _word

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `n` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _n

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
enum kv_status cell_put_word(cell *c, uint32_t key, uint32_t word, uint32_t n) {
  return KV_OK;
}
/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `words` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _words

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `n` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _n

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
bool cell_put_bool(cell *c, uint32_t key, const uint32_t words[], uint32_t n) {
  return true;
}
/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `words` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _words

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `n` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _n

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
enum kv_status cell_put_wide(cell *c, uint64_t key, const uint32_t words[], uint32_t n) {
  return KV_OK;
}
uint32_t cell_count_writes(cell *c) {
  c->word += 1;
  return c->word;
}
/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
static uint32_t cell_count_static(const cell *c) {
  return 1;
}
static uint32_t calls = 0;
/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
uint32_t cell_count_calls(const cell *c) {
  calls += 1;
  return calls;
}

/--
error: `cell_put3` cannot be `kv_put`, `enum kv_status kv_put(kv_store *store, uint32_t key, const uint32_t words[], uint32_t n);`: it takes 3 parameters, not 4
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put3, .kv_get = cell_get, .kv_count = cell_count }
/--
error: `cell_put_bytes` cannot be `kv_put`, `enum kv_status kv_put(kv_store *store, uint32_t key, const uint32_t words[], uint32_t n);`: its parameter `words` is an array of `uint8_t`, not an array of `uint32_t`
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put_bytes, .kv_get = cell_get, .kv_count = cell_count }
/--
error: `cell_put_word` cannot be `kv_put`, `enum kv_status kv_put(kv_store *store, uint32_t key, const uint32_t words[], uint32_t n);`: its parameter `word` is `uint32_t`, not an array of `uint32_t`
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put_word, .kv_get = cell_get, .kv_count = cell_count }
/--
error: `cell_put_bool` cannot be `kv_put`, `enum kv_status kv_put(kv_store *store, uint32_t key, const uint32_t words[], uint32_t n);`: it returns `Bool`, not `kv_status`
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put_bool, .kv_get = cell_get, .kv_count = cell_count }
/--
error: `cell_put_wide` cannot be `kv_put`, `enum kv_status kv_put(kv_store *store, uint32_t key, const uint32_t words[], uint32_t n);`: its parameter `key` is `uint64_t`, not `uint32_t`
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put_wide, .kv_get = cell_get, .kv_count = cell_count }
/--
error: `cell_count_writes` cannot be `kv_count`, `uint32_t kv_count(const kv_store *);`: it writes through its parameter `c`, which the prototype does not let it
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put, .kv_get = cell_get, .kv_count = cell_count_writes }
/--
error: `cell_count_static` cannot be `kv_count`, `uint32_t kv_count(const kv_store *);`: it is `static`, so that only its own file can call it
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put, .kv_get = cell_get, .kv_count = cell_count_static }
/--
error: `cell_count_calls` cannot be `kv_count`, `uint32_t kv_count(const kv_store *);`: it uses static variables: what it keeps has to be in its own struct
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put, .kv_get = cell_get, .kv_count = cell_count_calls }
/--
error: `kv_store` has no call `kv_make`: it has `kv_new`, `kv_put`, `kv_get`, `kv_count`
-/
#guard_msgs in
#provide kv_store with cell { .kv_make = cell_new }
/--
error: `kv_new` is given twice
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_new = cell_new }
/--
error: Unknown constant `cell_neu`
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_neu, .kv_put = cell_put, .kv_get = cell_get, .kv_count = cell_count }

-- Two functions of a call's name.
/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
uint32_t cell.kv_drop(const cell *c, uint32_t key) {
  return 0;
}
namespace Drops
/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
void kv_drop(const cell *c, uint32_t key) {
}
end Drops

/-! ### Conditions -/

/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
bool cell_never(const cell *c) {
  return false;
}
bool cell_is_one(const cell *c) {
  return c->word <= 1;
}
/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `n` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _n

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
bool cell_two(const cell *c, uint32_t n) {
  return true;
}

-- True of no cell: a new one is none of them.
/--
error: Tactic `decide` proved that the proposition
  cell_never kv_new = true
is false
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put, .kv_get = cell_get, .kv_count = cell_count }
    where cell_never by
  refine ⟨by decide, ?_⟩
  simp [cell_never]

-- True of a new one, and not kept.
/--
error: unsolved goals
c : cell
key : uint32_t
S : Type
inst✝ : CArray S uint32_t
words : S
n : uint32_t
possible : cell_is_one c = true
⊢ CArray.get words 0 ≤ 1
---
error: the proof that the calls keep `cell_is_one` true did not finish
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put, .kv_get = cell_get, .kv_count = cell_count }
    where cell_is_one by
  refine ⟨by decide, ?_⟩
  intro c key S _ words n possible
  simp [cell_put, cell_is_one]

/--
error: the proof that the calls keep `cell_is_one` true did not finish
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put, .kv_get = cell_get, .kv_count = cell_count }
    where cell_is_one by
  sorry

/--
error: `cell_two` has to take a `cell` alone, without writing it or comparing its pointer, and return `bool`: `bool cell_two(const cell *x)`
-/
#guard_msgs in
#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put, .kv_get = cell_get, .kv_count = cell_count }
    where cell_two by
  simp

#provide kv_store with cell { .kv_new = cell_new, .kv_put = cell_put, .kv_get = cell_get, .kv_count = cell_count }

-- `cell_get` takes a pointer and writes it; what a function does not write is as it was.
/--
info: cell.provides.kv_store.kv_get (store : cell) (key word : uint32_t) :
  kv_get store key word = ((cell_get store key (some word)).fst, CStyle.CPtr.get (cell_get store key (some word)).snd)
-/
#guard_msgs in
#check cell.provides.kv_store.kv_get

namespace Drops
/--
error: both `cell.kv_drop` and `Drops.kv_drop` could be `kv_drop`: say which, `#provide kv_cache with cell { .kv_drop = cell.kv_drop }`
-/
#guard_msgs in
#provide kv_cache with cell
end Drops

/--
error: `cell` provides `kv_store` without this condition: both are about the same struct, so `#provide kv_store with cell` has to have it too
-/
#guard_msgs in
#provide kv_cache with cell { .kv_drop = Drops.kv_drop } where cell_is_one by
  simp

#provide kv_cache with cell { .kv_drop = Drops.kv_drop }

-- It writes nothing, though the prototype lets it.
/--
info: cell.provides.kv_cache.kv_drop (cache : cell) (key : uint32_t) : kv_drop cache key = (Drops.kv_drop cache key, cache)
-/
#guard_msgs in
#check cell.provides.kv_cache.kv_drop

-- Nothing makes one, so nothing would show that a condition is ever true.
#header h_found {
  typedef struct h_found h_found;
  uint32_t found_size(const h_found *h);
}
/--
warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
uint32_t cell_size(const cell *c) {
  return 1;
}
/--
error: `h_found` has no call that makes one, `h_found f(void)`, so nothing would show that any is possible: rules could be true of none
-/
#guard_msgs in
#provide h_found with cell { .found_size = cell_size } where cell_never by
  simp

-- A condition that a second header's calls have to keep.
typedef struct {
  uint32_t word;
} even;
even even_new(void) {
  even e = {};
  return e;
}
/--
warning: Variable name `e` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _e

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `words` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _words

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `n` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _n

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
enum kv_status even_put(even *e, uint32_t key, const uint32_t words[], uint32_t n) {
  return KV_REFUSED;
}
/--
warning: Variable name `e` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _e

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `key` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _key

Note: This linter can be disabled with `set_option linter.unusedVariables false`
---
warning: Variable name `word` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _word

Note: This linter can be disabled with `set_option linter.unusedVariables false`
-/
#guard_msgs in
enum kv_status even_get(const even *e, uint32_t key, uint32_t *word) {
  return KV_MISSING;
}
uint32_t even_count(const even *e) {
  return e->word;
}
void even_drop(even *e, uint32_t key) {
  e->word = key;
}
bool is_zero(const even *e) {
  return e->word == 0;
}
#provide kv_store with even { .kv_new = even_new, .kv_put = even_put, .kv_get = even_get, .kv_count = even_count }
    where is_zero by
  refine ⟨by decide, ?_⟩
  intro e key S _ words n possible
  simpa [even_put] using possible
/--
error: `even` provides `kv_store` where `is_zero`, so the calls of `kv_cache` have to keep that true: add `where is_zero by ...`
-/
#guard_msgs in
#provide kv_cache with even { .kv_drop = even_drop }
/--
error: unsolved goals
e : even
key : uint32_t
possible : is_zero e = true
⊢ key = 0
---
error: the proof that the calls keep `is_zero` true did not finish
-/
#guard_msgs in
#provide kv_cache with even { .kv_drop = even_drop } where is_zero by
  intro e key possible
  simp [even_drop, is_zero]

-- A condition that `#check_api` could not name, one about any provider, and a call that is no function.
typedef struct {
  uint32_t word;
} box;
box box_new(void) {
  box b = {};
  return b;
}
uint32_t box_size(const box *b) {
  return b->word;
}
static bool box_is_zero(const box *b) {
  return b->word == 0;
}
#header h_box {
  typedef struct h_box h_box;
  h_box h_box_new(void);
  uint32_t h_box_size(const h_box *b);
}
bool h_box_is_zero(const h_box *b) {
  return h_box_size(b) == 0;
}
/--
error: `box_is_zero` is `static`: the condition is a part of what the rules say, and `#check_api` has to name it
-/
#guard_msgs in
#provide h_box with box { .h_box_new = box_new, .h_box_size = box_size } where box_is_zero by decide
/--
error: `h_box_is_zero` is about any `h_box`: a condition is about `box`, `bool h_box_is_zero(const box *x)`
-/
#guard_msgs in
#provide h_box with box { .h_box_new = box_new, .h_box_size = box_size } where h_box_is_zero by decide
/--
error: `h_box_new` cannot be `h_box_new`, `h_box h_box_new(void);`: it is itself about any `h_box`, and no one provider's
-/
#guard_msgs in
#provide h_box with box { .h_box_new = h_box_new, .h_box_size = box_size }

/-! ## Rules -/

-- False of a slot: the word under 2 goes when one is stored under 1. So no proof is one.
example : prop_put_keeps_others (slot_put slot_new 2 (#[7] : Array uint32_t) 1).2 1 2 (#[8] : Array uint32_t) 1 = false := by decide
/--
error: unsolved goals
s : slot
key other : uint32_t
S : Type
inst✝ : CArray S uint32_t
words : S
n : uint32_t
possible : slot_is_possible s = true
⊢ (if key = other then pure true else pure (has_key (slot_put s key words n).snd other == has_key s other)).run = true
---
error: the proof of `prop_put_keeps_others` did not finish
-/
#guard_msgs in
#property prop_put_keeps_others of slot by
  intro s key other S _ words n possible
  simp [prop_put_keeps_others]

/--
error: the proof of `prop_put_keeps_others` did not finish
-/
#guard_msgs in
#property prop_put_keeps_others of slot by
  sorry

-- The condition is the one the slot was provided with, and no other can be assumed.
/--
error: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce

t : table
key : uint32_t
⊢ prop_count_is_not_zero t key = true
-/
#guard_msgs in
#property prop_count_is_not_zero of table by
  intro t key possible
  simp

/--
error: `prop_get_after_put` is about any `kv_store`, and may be true of one and false of another: say of which type, `#property prop_get_after_put of T`
-/
#guard_msgs in
#property prop_get_after_put by simp
/--
error: `prop_ok_is_zero` names no header's struct, so it is not about `slot`: leave out `of slot`
-/
#guard_msgs in
#property prop_ok_is_zero of slot by simp
/--
error: `prop_get_after_put` is about any `kv_store`, and `uint32_t` does not provide that: it needs `#provide kv_store with uint32_t`
-/
#guard_msgs in
#property prop_get_after_put of uint32_t by simp
/--
error: `prop_dropped_is_missing` is about any `kv_cache`, and `even` does not provide that: it needs `#provide kv_cache with even`
-/
#guard_msgs in
#property prop_dropped_is_missing of even by simp
/--
error: `kv_store` is a header's struct, not a type that provides one
-/
#guard_msgs in
#property prop_get_after_put of kv_store by simp
/--
error: `prop_get_after_put` is proved of `slot` already
-/
#guard_msgs in
#property prop_get_after_put of slot by
  intro s key S _ words n possible
  by_cases h : n = 1 <;> simp [prop_get_after_put, slot_put, slot_get, h, KV_OK, KV_REFUSED]
/--
error: `witness_put_succeeds` is about any `kv_store`, and may be true of one and false of another: say of which type, `#witness witness_put_succeeds of T`
-/
#guard_msgs in
#witness witness_put_succeeds
#witness witness_put_succeeds of slot
#witness witness_put_succeeds of cell

bool prop_writes(kv_store *store) {
  uint32_t words[1] = {1};
  return kv_put(store, 1, words, 1) == KV_OK;
}
/--
error: `prop_writes` returns `store` as well as its `bool`, as it writes through it or passes it on, but a property returns a plain `bool`: take a model by value, `T x` rather than `<T *x>`, and pass its address to calls, `&x`
-/
#guard_msgs in
#property prop_writes of slot by simp

-- Two structs in one function: it is about two types, and no one provider is both.
/--
error: a rule is about the providers of one struct, and `prop_two` names two, `kv_store` and `h_found`: it could be proved of no type
-/
#guard_msgs in
bool prop_two(kv_store store, h_found h) {
  return kv_count(&store) == found_size(&h);
}
uint32_t sum_two(kv_store store, h_found h) {
  return kv_count(&store) + found_size(&h);
}
/--
error: `sum_two` is about two structs, `kv_store` and `h_found`: it could be proved of no type
-/
#guard_msgs in
#property sum_two of cell by simp

/--
error: `has_key` is about any `kv_store`: `#pins` is for a function with one definition
-/
#guard_msgs in
#pins has_key from prop_ok_is_zero by simp

