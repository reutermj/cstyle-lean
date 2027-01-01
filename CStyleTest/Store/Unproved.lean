module

public import CStyle
public import CStyleTest.Store.Slot

/-! Stores that are provided by something unproved, for `CStyleTest.Store.Check`. The rules proved of
them use the standard axioms alone, so that only the check of the `#provide` can tell. -/

open CStyle.Ext.Api

/-! ## The condition, kept by an axiom -/

typedef struct {
  slot s;
} trusting;

namespace trusting

trusting kv_new(void) {
  trusting t = {};
  return t;
}
enum kv_status kv_put(trusting *t, uint32_t key, const uint32_t words[], uint32_t n) {
  enum kv_status status = slot_put<&t->s>(key, words, n);
  t->s.count = 2;
  return status;
}
enum kv_status kv_get(const trusting *t, uint32_t key, uint32_t *word) {
  return slot_get(&t->s, key, word);
}
uint32_t kv_count(const trusting *t) {
  return t->s.count;
}

bool is_possible(const trusting *t) {
  return slot_is_possible(&t->s);
}

end trusting

-- False: a word makes the count 2.
public axiom trusting_put (t : trusting) (key : uint32_t) {S : Type} [CArray S uint32_t] (words : S)
  (n : uint32_t) : trusting.is_possible (trusting.kv_put t key words n).2 = true

#provide kv_store with trusting where trusting.is_possible by
  refine ⟨by decide, ?_⟩
  intro t key S _ words n _
  exact trusting_put t key words n

/-! ## The same, by a lemma that is not finished -/

typedef struct {
  uint32_t word;
} hoping;

namespace hoping

hoping kv_new(void) {
  hoping h = {};
  return h;
}
enum kv_status kv_put(hoping *h, uint32_t key, const uint32_t words[], uint32_t n) {
  if (n != 1 || key != 0) return KV_REFUSED;
  h->word = words[0];
  return KV_OK;
}
enum kv_status kv_get(const hoping *h, uint32_t key, uint32_t *word) {
  if (key != 0 || h->word == 0) return KV_MISSING;
  *word = h->word;
  return KV_OK;
}
uint32_t kv_count(const hoping *h) {
  return h->word == 0 ? 0 : 1;
}

bool is_zero(const hoping *h) {
  return h->word == 0;
}

end hoping

/-- warning: declaration uses `sorry` -/
#guard_msgs in
public theorem hoping_put (h : hoping) (key : uint32_t) {S : Type} [CArray S uint32_t] (words : S)
    (n : uint32_t) : hoping.is_zero (hoping.kv_put h key words n).2 = true := by
  sorry

#provide kv_store with hoping where hoping.is_zero by
  refine ⟨by decide, ?_⟩
  intro h key S _ words n _
  exact hoping_put h key words n

/-! ## A call that uses an axiom -/

typedef struct {
  uint32_t word;
} guessing;

public axiom guess (word : uint32_t) : 1 < #[word].size

@[expose] public def guess_count (g : guessing) : uint32_t := #[g.word][1]'(guess g.word)

guessing guess_new(void) {
  guessing g = {};
  return g;
}
enum kv_status guess_put(guessing *g, uint32_t key, const uint32_t words[], uint32_t n) {
  if (n != 1 || key != 0) return KV_REFUSED;
  g->word = words[0];
  return KV_OK;
}
enum kv_status guess_get(const guessing *g, uint32_t key, uint32_t *word) {
  if (key != 0) return KV_MISSING;
  *word = g->word;
  return KV_OK;
}

#provide kv_store with guessing {
  .kv_new = guess_new, .kv_put = guess_put, .kv_get = guess_get, .kv_count = guess_count,
}
