module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Doc comments: `/** ... */` before a declaration, a member or an enumerator is its Lean doc
comment. -/

open Lean Elab Command in
/-- `#doc_is x "text"`: `x`'s doc comment is `text`. -/
elab "#doc_is " x:ident text:str : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload x
  let some doc ← findDocString? (← getEnv) n | throwErrorAt x "`{n}` has no doc comment"
  unless doc == text.getString do throwErrorAt x "`{n}`'s doc comment is {repr doc}"

/** A point on the grid. */
struct GridPoint {
  /** Across. */
  int32_t x;
  /**
   * Down: grows toward the bottom.
   *
   * Never negative.
   */
  int32_t y;
  uint8_t layer;
};

#doc_is GridPoint "A point on the grid."
#doc_is GridPoint.x "Across."
#doc_is GridPoint.y "Down: grows toward the bottom.\n\nNever negative."

-- The C declaration carries them too, for the header.
#guard GridPoint.cDecl.startsWith "/** A point on the grid. */
struct GridPoint {
  /** Across. */
  int32_t x;
  /**
   * Down: grows toward the bottom.
   *
   * Never negative.
   */
  int32_t y;
  uint8_t layer;
};"

/**
 * A run of samples.
 */
lean struct Samples {
  /** The samples, oldest first. */
  int32_t xs[];
};

#doc_is Samples "A run of samples."
#doc_is Samples.xs "The samples, oldest first."

/** Light levels. */
typedef enum {
  /** Off. */
  DARK,
  DIM = 3,
  /** Full. */
  BRIGHT
} Level;

#doc_is Level "Light levels."
#doc_is DARK "Off."
#doc_is BRIGHT "Full."
#guard BRIGHT == 4

/** Kinds of fruit. */
enum Fruit { /** Red. */ APPLE, PEAR };

#doc_is Fruit "Kinds of fruit."
#doc_is APPLE "Red."

/** A count. */
typedef uint32_t count_t;

#doc_is count_t "A count."

/** The most there can be. */
const count_t MAX_COUNT = 100;

#doc_is MAX_COUNT "The most there can be."

/** A shape, by kind. */
tagged union Blob {
  Round { /** The radius. */ uint32_t r; };
  Flat;
};

#doc_is Blob "A shape, by kind."
#doc_is Blob.Round.Payload.r "The radius."

/**
 * The sum of `a` and `b`.
 *
 * Wraps around, as C's unsigned arithmetic does.
 */
uint32_t add_counts(uint32_t a, uint32_t b) {
  return a + b;
}

#doc_is add_counts "The sum of `a` and `b`.\n\nWraps around, as C's unsigned arithmetic does."

/-! A prototype's doc comment documents the function once it is defined, as does the doc comment of
a function held back until the functions it calls are. -/

/** Whether `n` is even. */
bool doc_even(uint32_t n);
/** Whether `n` is odd. */
bool doc_odd(uint32_t n) { if (n == 0) return false; return doc_even(n - 1); }
bool doc_even(uint32_t n) { if (n == 0) return true; return doc_odd(n - 1); }

#doc_is doc_even "Whether `n` is even."
#doc_is doc_odd "Whether `n` is odd."
#guard doc_even 10
