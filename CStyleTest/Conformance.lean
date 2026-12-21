module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Plain C with no extension open, each `#guard` giving the value a C compiler gives. Everything
here must keep compiling with C's meaning: see `docs/core.md` for what the core accepts and the
choices it makes where C leaves one. Only C's defined behaviour is checked in the first sections;
the choices the core makes where C leaves the result to the implementation, or undefined, are
checked at the end. -/

/-! ## Names

Words the extensions give a meaning to are ordinary names in the core. -/

struct words {
  uint32_t property;
  uint32_t refines;
  uint32_t implements;
  uint32_t initially;
  uint32_t lean;
  uint32_t tag;
};

uint32_t property(uint32_t refines) {
  return refines + 1;
}

uint32_t refines(uint32_t implements, uint32_t initially) {
  return implements * initially;
}

uint32_t initially(uint32_t property_of) {
  uint32_t export = property_of;
  uint32_t implements = export + 1;
  struct words w = { .property = implements, .refines = 2 };
  return w.property;
}

uint32_t implements(struct words w) {
  return w.property + w.refines + w.implements + w.initially + w.lean + w.tag;
}

uint32_t named(void) {
  struct words w = { 1, 2, 3, 4, 5, 6 };
  uint32_t lean = implements(w);
  uint32_t tag = property(lean);
  return refines(tag, 2);
}
#guard named == 44

enum words_e { property_e, refines_e = 4, implements_e };
int32_t enum_words(void) {
  enum words_e e = implements_e;
  return (int32_t)e + property_e;
}
#guard enum_words == 5

/-! ## `a < b > (c)` is two comparisons -/

bool between(uint32_t a, uint32_t b, bool c) {
  return a < b > (c);
}
#guard between 1 2 false
#guard !between 2 1 false

bool compare_chain(uint32_t f, uint32_t a, uint32_t b) {
  bool lt = f < a;
  return lt > (b > 0);
}
#guard compare_chain 1 2 0
#guard !compare_chain 1 2 1

/-! ## Operators and precedence -/

uint32_t precedence(uint32_t a, uint32_t b, uint32_t c) {
  uint32_t r = 0;
  r += a + b * c;
  r += a << 1 + 1;
  r += a & b | c;
  r += a ^ b & c;
  r += a - b - c;
  r += a / b / c;
  r += a % b * c;
  return r;
}
-- 7 + 6*1 = 13; 7 << 2 = 28; (7 & 6) | 1 = 7; 7 ^ (6 & 1) = 7; 7 - 6 - 1 = 0; 7 / 6 / 1 = 1;
-- (7 % 6) * 1 = 1
#guard precedence 7 6 1 == 13 + 28 + 7 + 7 + 0 + 1 + 1

bool logic(uint32_t a, uint32_t b, uint32_t c) {
  return a == b && b != c || !(a < c);
}
#guard logic 1 1 2
#guard logic 3 1 2
#guard !logic 1 2 3

int32_t ternary(int32_t x) {
  return x < 0 ? -1 : x == 0 ? 0 : 1;
}
#guard ternary (-5) == -1 && ternary 0 == 0 && ternary 9 == 1

int32_t unary(int32_t x, int32_t y) {
  int32_t r = -x * y;
  r += ~x;
  r += (int32_t)-y;
  return r;
}
-- -(3) * 4 = -12; ~3 = -4; -4
#guard unary 3 4 == -20

-- `(x) - y` is a subtraction when `x` is a variable.
int32_t paren_minus(int32_t x, int32_t y) {
  return (x) - y;
}
#guard paren_minus 5 3 == 2

/-! ## Integer arithmetic C defines -/

int32_t div_trunc(int32_t a, int32_t b) {
  return a / b;
}
int32_t mod_sign(int32_t a, int32_t b) {
  return a % b;
}
-- Division truncates toward zero, and `%` takes the dividend's sign.
#guard div_trunc (-7) 2 == -3 && div_trunc 7 (-2) == -3
#guard mod_sign (-7) 2 == -1 && mod_sign 7 (-2) == 1

-- Unsigned arithmetic wraps modulo 2^N.
uint32_t unsigned_wrap(uint32_t x) {
  uint32_t y = x - 2;
  y += 0xFFFFFFFF;
  return -y;
}
#guard unsigned_wrap 1 == 2

uint64_t unsigned_shift(uint64_t x) {
  return x >> 63;
}
#guard unsigned_shift 0xFFFFFFFFFFFFFFFF == 1

uint32_t compound(uint32_t x) {
  x <<= 3;
  x |= 1;
  x ^= 2;
  x %= 5;
  x *= 7;
  x /= 2;
  x &= 0xFF;
  x >>= 1;
  x -= 1;
  x += 1;
  return x;
}
-- 1 << 3 = 8; 9; 11; 1; 7; 3; 3; 1; 0; 1
#guard compound 1 == 1

/-! ## Integer promotions

Operands narrower than `int` are promoted to `int` before arithmetic, comparison, shifts and `~`. -/

bool promoted_sum(void) {
  uint8_t a = 200, b = 56;
  if (a + b) return a + b > 255;
  return false;
}
#guard promoted_sum

bool promoted_compl(void) {
  uint8_t x = 0;
  return ~x == 255;
}
#guard !promoted_compl

-- `x << 4` is an `int`, so `>> 4` gets back the bits a `uint8_t` would lose.
uint8_t promoted_shifts(uint8_t x) {
  return x << 4 >> 4;
}
#guard promoted_shifts 0xFF == 0xFF

int32_t promoted_product(int16_t a) {
  return a * a;
}
#guard promoted_product 300 == 90000

uint8_t shift_assign(void) {
  uint8_t x = 1;
  x <<= 8;
  return x;
}
#guard shift_assign == 0

-- Stored back to the narrow type, the `int` result keeps its low bits.
uint8_t narrow_store(uint8_t a, uint8_t b) {
  uint8_t c = a + b;
  return c;
}
uint8_t narrow_average(uint8_t a, uint8_t b) {
  return (a + b) / 2;
}
char to_upper(char c) {
  return c - 'a' + 'A';
}
#guard narrow_store 200 100 == 44
#guard narrow_average 200 100 == 150
#guard to_upper 98 == 66

struct small_bits {
  uint32_t a : 3;
  uint64_t b : 3;
};

-- A bit field narrower than `int` is promoted to `int` too, whatever its type.
bool bit_field_promoted(void) {
  struct small_bits s = { 0, 0 };
  return s.a - 1 < 0 && s.b - 1 < 0;
}
#guard bit_field_promoted

-- Stored to a bit field narrower than `int`, the `int` result keeps the field's bits.
uint32_t bit_field_store(void) {
  struct small_bits s = { 5, 0 };
  s.a = s.a - 7;
  s.a += 6;
  return s.a;
}
#guard bit_field_store == 4

int32_t switch_promoted(uint8_t x) {
  switch (x) {
    case 256:
      return 1;
    default:
      return 0;
  }
}
#guard switch_promoted 0 == 0

-- Parentheses keep a bit field's width: `(b.a) - 3` is a subtraction in `int`.
bool bit_field_parenthesized(void) {
  struct small_bits s = { 2, 0 };
  return (s.a) - 3 < 0 && ((s.a)) - 3 < 0;
}
#guard bit_field_parenthesized

/-! ## `?:`

The arms convert to their common type, promoted, whichever is taken. -/

int32_t cond_common(uint8_t a) {
  return ((a < a) ? a : 0xFFFF) / 10;
}
#guard cond_common 3 == 6553

uint64_t cond_unsigned(uint8_t a) {
  return (uint32_t)(a ^ a) + ((a <= 0) ? a : 0x80000000);
}
#guard cond_unsigned 4 == 2147483648

bool cond_compare(int8_t a) {
  return (a / 3) > ((-100 <= 300) ? 255 : a);
}
#guard !cond_compare 127

bool cond_promoted(uint8_t a, uint8_t b) {
  return (((b & a) > b) ? a : (b - 127)) < (b % 3);
}
#guard cond_promoted 98 0

double cond_double(bool k) {
  return (k ? 1 : 2.5) / 2;
}
#guard cond_double true == 0.5

bool cond_bit_field(bool k) {
  struct small_bits s = { 0, 0 };
  return (k ? s.a : s.a) - 1 < 0;
}
#guard cond_bit_field true

/-! Constant arms keep their own types: a cast or a suffix gives one its type, and the other
converts to the common type, not to it. -/

bool cond_const_cast(bool k) {
  return (k ? ((int8_t)3) : 247) < 1;
}
#guard !cond_const_cast false
#guard !cond_const_cast true

int32_t cond_const_cast_sum(bool k) {
  return (k ? ((uint8_t)3) : (200 + 100)) + 1;
}
#guard cond_const_cast_sum false == 301
#guard cond_const_cast_sum true == 4

int32_t cond_const_cast_return(bool k) {
  return k ? ((int8_t)3) : 247;
}
#guard cond_const_cast_return false == 247
#guard cond_const_cast_return true == 3

uint64_t cond_const_suffix(uint8_t z) {
  return (((0 - 127) > (z * (-100))) ? (0xFFFF + 0xFFFF) : (65536 * 1ull)) * 0x10000;
}
#guard cond_const_suffix 255 == 8589803520

uint64_t cond_const_suffix_arm(bool k) {
  return (k ? 1ull : -1) + 1;
}
#guard cond_const_suffix_arm false == 0

int64_t cond_const_nested(bool k, bool j) {
  return (k ? (j ? ((int8_t)3) : 200) : 100000000000) - 1;
}
#guard cond_const_nested true false == 199
#guard cond_const_nested false false == 99999999999

/-! ## Usual arithmetic conversions -/

uint32_t mixed_unsigned(uint8_t a, uint32_t b) {
  return a + b;
}
#guard mixed_unsigned 255 1 == 256

int64_t mixed_signed(int64_t a, int32_t b) {
  return a + b;
}
#guard mixed_signed 1 (-2) == -1

-- `f` is widened to `double`, and 0.1 as a `double` is not 0.1f.
bool float_widened(void) {
  float f = 0.1f;
  return f == 0.1;
}
#guard !float_widened

-- `-1` converts to `unsigned int`, 4294967295.
bool unsigned_minus_one(uint32_t x) {
  return x < -1;
}
#guard unsigned_minus_one 5

/-! ## Literals -/

-- An unsuffixed literal has its own type: `1 / 2` is integer division.
double literal_division(void) {
  double d = 1 / 2;
  return d;
}
float literal_division_float(void) {
  float f = 3 / 2;
  return f;
}
const double HALF_OF_THREE = 3 / 2;
#guard literal_division == 0.0
#guard literal_division_float == 1.0
#guard HALF_OF_THREE == 1.0

-- `0xFFFFFFFF` is an `unsigned int`, so adding 1 wraps.
uint64_t literal_unsigned(void) {
  uint64_t x = 0xFFFFFFFF + 1;
  return x;
}
#guard literal_unsigned == 0

-- Negating an `unsigned int` literal gives an `unsigned int`: `-0x80000000` is 2147483648.
int64_t negated_unsigned(void) {
  return -0x80000000;
}
bool negated_unsigned_compare(int16_t a) {
  return (int64_t)(-2 - a) > (-0x80000000);
}
-- An `uint16_t` converts to `unsigned int` unchanged, so comparing it with 1 is C's answer.
bool negated_unsigned_narrow(uint16_t a) {
  return (-0xFFFFFFFF) < a;
}
#guard negated_unsigned == 2147483648
#guard !negated_unsigned_compare (-32768)
#guard negated_unsigned_narrow 2
#guard !negated_unsigned_narrow 1

-- In parentheses, or negated twice, it is still negated as an `unsigned int`, and then converted.
uint64_t negated_unsigned_paren(void) {
  uint64_t x = -(0x80000000);
  return x;
}
uint64_t negated_unsigned_twice(void) {
  uint64_t x = -(-0x80000000);
  return x;
}
uint64_t negated_unsigned_max(void) {
  uint64_t x = -(0xFFFFFFFF);
  return x;
}
int64_t negated_unsigned_wide(void) {
  int64_t x = -(0x80000000);
  return x;
}
uint8_t negated_unsigned_byte(void) {
  uint8_t x = -(0xFFFFFFFF);
  return x;
}
-- A signed literal negates as it would at the wider type.
uint64_t negated_signed_paren(void) {
  uint64_t x = -(5);
  return x;
}
#guard negated_unsigned_paren == 2147483648
#guard negated_unsigned_twice == 2147483648
#guard negated_unsigned_max == 1
#guard negated_unsigned_wide == 2147483648
#guard negated_unsigned_byte == 1
#guard negated_signed_paren == 18446744073709551611

-- `-0` is the `int` 0, which converts to `0.0`: dividing by it gives +infinity. `-0.0` is
-- negative zero.
double negated_int_zero(void) {
  double d = -0;
  return 1.0 / d;
}
double negated_int_zero_paren(void) {
  double d = -(0);
  return 1.0 / d;
}
double negated_int_zero_twice(void) {
  double d = -(-0);
  return 1.0 / d;
}
double negated_int_zero_arm(double u) {
  double d = (u > 1.0) ? (-0) : u;
  return 1.0 / d;
}
float negated_int_zero_float(void) {
  float f = -0;
  return 1.0f / f;
}
double negated_double_zero(void) {
  double d = -0.0;
  return 1.0 / d;
}
#guard negated_int_zero == Float.inf
#guard negated_int_zero_paren == Float.inf
#guard negated_int_zero_twice == Float.inf
#guard negated_int_zero_arm 2.0 == Float.inf
#guard negated_int_zero_float == Float32.inf
#guard negated_double_zero == -Float.inf

-- 256 is an `int`, which no `uint8_t` equals.
bool literal_int(void) {
  uint8_t x = 0;
  return x == 256;
}
#guard !literal_int


uint64_t literals(void) {
  uint64_t r = 0;
  r += 0xff;
  r += 0XFF;
  r += (uint64_t)10u;
  r += 10UL;
  r += 10ull;
  r += 'a';
  return r;
}
#guard literals == 255 + 255 + 10 + 10 + 10 + 97

uint32_t escapes(void) {
  return '\n' + '\t' + '\\' + '\'' + '"' + '\x41' + '\r';
}
#guard escapes == 10 + 9 + 92 + 39 + 34 + 65 + 13

double floats(void) {
  double r = 1.5 + 1e3 + 2.5E-1 + 1.;
  float f = 0.5f;
  return r + (double)f;
}
#guard floats == 1003.25

int8_t strings(void) {
  char s[] = "hi";
  char t[2] = "hi";
  char u[5] = "ab";
  return s[2] + t[1] + u[4];
}
-- `s` ends in its zero; `t` has no room for one, which C allows; `u` is padded with zeros.
#guard strings == 0 + 105 + 0

-- A `\x` escape is one byte, in a string and in a character constant. A character constant has
-- the value of its `char`, which is signed, so `'\xff'` is -1.
int32_t high_char(void) {
  return '\xff';
}
#guard high_char == -1

int32_t high_char_sum(void) {
  return '\x80' + '\x7f' + 'A';
}
#guard high_char_sum == -128 + 127 + 65

uint8_t high_char_cast(void) {
  return (uint8_t)'\xff';
}
#guard high_char_cast == 255

bool high_char_compare(char c) {
  return c == '\xff';
}
#guard high_char_compare (-1)

int8_t high_string(void) {
  char s[] = "\xff\x80g";
  return s[0];
}
#guard high_string == -1

int8_t high_string_next(void) {
  char s[] = "\xffg";
  return s[1] + s[2];
}
#guard high_string_next == 103 + 0

uint8_t high_string_unsigned(void) {
  uint8_t s[] = "\xff";
  return s[0];
}
#guard high_string_unsigned == 255

int32_t split_hex_escape(void) {
  char s[] = "\x41\x34g";
  return s[0] + s[1] + s[2] + s[3];
}
#guard split_hex_escape == 0x41 + 0x34 + 103 + 0

-- Other characters are stored as UTF-8, in a string and through `\u`.
int32_t utf8_string(void) {
  uint8_t s[] = "é\u00e9";
  return s[0] + s[1] + s[2] + s[3] + s[4];
}
#guard utf8_string == 0xc3 + 0xa9 + 0xc3 + 0xa9 + 0

/-! ## Conversions -/

uint8_t narrow(uint32_t x) {
  return (uint8_t)x;
}
#guard narrow 0x1234 == 0x34

int64_t sign_extend(int32_t x) {
  return (int64_t)x;
}
uint64_t to_unsigned(int32_t x) {
  return (uint64_t)x;
}
#guard sign_extend (-1) == -1
#guard to_unsigned (-1) == 0xFFFFFFFFFFFFFFFF

int32_t float_trunc(double d) {
  return (int32_t)d;
}
#guard float_trunc (-1.7) == -1 && float_trunc 2.9 == 2

bool to_bool(int32_t x) {
  return (bool)x;
}
uint8_t from_bool(bool b) {
  return (uint8_t)b;
}
#guard to_bool 2 && !to_bool 0 && from_bool true == 1

uint32_t word_types(void) {
  unsigned char c = 255;
  unsigned short s = 65535;
  unsigned int i = 7;
  long long l = 1;
  unsigned u = 1;
  return (uint32_t)c + (uint32_t)s + i + (uint32_t)l + u;
}
#guard word_types == 255 + 65535 + 7 + 1 + 1

/-! A value stored (an initializer, an assignment, an argument, a `return`, a member, an element)
to a type that holds every value of its own converts, as in C: an unsigned type to a wider one, a
signed type to a wider signed one, an integer to a `float` or `double` that holds it exactly, a
`float` to a `double`. Each value here is GCC's. -/

uint8_t byte_of(uint8_t x) {
  return x;
}
int32_t int_of(int32_t x) {
  return x;
}
double double_of(double x) {
  return x;
}
uint8_t byte_out(int32_t *p) {
  *p = 1;
  return 250;
}
int64_t stored_variable(uint8_t m, int8_t c, uint32_t u) {
  int32_t r = m;
  int64_t x = 0;
  x = u;
  int16_t s = c;
  int64_t w = c;
  return r + x + s + w;
}
#guard stored_variable 200 (-3) 4000000000 == 200 + 4000000000 - 3 - 3

int64_t returned_widened(uint32_t u) {
  return u;
}
int32_t returned_byte(uint8_t *p) {
  return *p;
}
#guard returned_widened 4000000000 == 4000000000 && returned_byte 250 == 250

int64_t passed_widened(uint8_t m, uint16_t h, uint32_t u) {
  return int_of(m) + int_of(h) + (int64_t)double_of(u);
}
#guard passed_widened 200 60000 4000000000 == 200 + 60000 + 4000000000

int32_t call_results(void) {
  int32_t n = 0;
  int32_t got = byte_out(&n);
  int32_t b = byte_of(200);
  int64_t sum = byte_of(1) + 0;
  return got + n + b + (int32_t)sum;
}
#guard call_results == 250 + 1 + 200 + 1

double floats_widened(uint8_t m, int32_t i, uint32_t u, float f) {
  double d = f;
  float g = m;
  double e = i;
  double v = u;
  return d + g + e + v;
}
#guard floats_widened 200 (-7) 4000000000 1.5 == 1.5 + 200 - 7 + 4000000000

struct widened {
  int64_t w;
  double d;
  int32_t a[2];
  uint32_t low : 3;
  int32_t sbits : 5;
  uint16_t h;
};
int64_t members_widened(uint8_t m, int8_t c, uint32_t u) {
  struct widened s = { .w = u, .d = c };
  struct widened t = { m, m };
  int32_t xs[3] = { m, c };
  s.a[1] = m;
  t.w = s.a[1];
  return s.w + (int64_t)s.d + t.w + (int64_t)t.d + xs[0] + xs[1] + s.a[1];
}
#guard members_widened 200 (-3) 4000000000 == 4000000000 - 3 + 200 + 200 + 200 - 3 + 200

-- A bit field holds the values of its width: a 3-bit `uint32_t` converts as an `int` would.
int64_t bit_fields_widened(void) {
  struct widened s = { 0 };
  s.low = 5;
  s.sbits = -2;
  int32_t lo = s.low;
  int64_t sb = s.sbits;
  s.h = s.low;
  return lo + sb + s.h;
}
#guard bit_fields_widened == 5 - 2 + 5

void store_through(int64_t *p, uint8_t *q, struct widened *s) {
  *p = *q;
  s->w = *q;
  s->a[1] = *q;
  s->h = s->low;
}
int64_t through_pointers(void) {
  int64_t y = 0;
  uint8_t m = 250;
  struct widened s = { 0 };
  s.low = 6;
  store_through(&y, &m, &s);
  return y + s.w + s.a[1] + s.h;
}
#guard through_pointers == 250 * 3 + 6

-- A cast's result and a suffixed literal convert as a variable of their type does; `?:` gives
-- its arms' common type, which converts as an operator's result does.
int64_t others_widened(int8_t c, uint8_t m, bool ok) {
  int64_t a = (uint32_t)c;
  int64_t b = 7u;
  int64_t d = ok ? m : 4000000000u;
  uint8_t e = (int32_t)300;
  return a + b + d + e;
}
#guard others_widened (-1) 200 true == 4294967295 + 7 + 200 + 44

const uint8_t WIDE_BYTE = 200;
const int32_t WIDE_INT = WIDE_BYTE;
static int64_t wide_static = 0;
int64_t static_widened(uint32_t u) {
  wide_static = u;
  return wide_static + WIDE_INT;
}
#guard static_widened 0 4000000000 == (4000000000 + 200, 4000000000)

enum wide_e { WIDE_A, WIDE_B = 7 };
int64_t enum_variable_widened(enum wide_e e) {
  int64_t n = e;
  uint32_t u = e;
  return n + u;
}
#guard enum_variable_widened WIDE_B == 14

/-! ## Statements -/

int32_t dangling_else(int32_t x) {
  if (x > 0) if (x > 5) return 1; else return 2;
  return 3;
}
#guard dangling_else 1 == 2 && dangling_else 6 == 1 && dangling_else 0 == 3

-- `break` in a `switch` leaves the `switch`, not the loop around it.
int32_t break_in_switch(void) {
  int32_t n = 0;
  for (int32_t i = 0; i < 3; i += 1) {
    switch (i) {
      case 1:
        break;
      default:
        n += 1;
        break;
    }
  }
  return n;
}
#guard break_in_switch == 2

-- `continue` in a `for` runs the increment; in a `do`, it tests the condition.
int32_t continue_for(void) {
  int32_t s = 0;
  for (int32_t i = 0; i < 4; i += 1) {
    if (i == 1) continue;
    s += i;
  }
  return s;
}
int32_t continue_do(void) {
  int32_t n = 0;
  int32_t i = 0;
  do {
    i += 1;
    if (i < 3) continue;
    n += i;
  } while (i < 5);
  return n;
}
#guard continue_for == 5
#guard continue_do == 3 + 4 + 5

int32_t switch_labels(int32_t x) {
  switch (x) {
    default:
      return 9;
    case 1:
    case 2:
      return 1;
    case 3: {
      x += 1;
      return x;
    }
  }
}
#guard switch_labels 1 == 1 && switch_labels 2 == 1 && switch_labels 3 == 4
#guard switch_labels 7 == 9

int32_t shadowing(void) {
  int32_t x = 1;
  {
    int32_t x = 2;
    x += 1;
  }
  return x;
}
#guard shadowing == 1

int32_t two_counters(void) {
  int32_t n = 0;
  for (int32_t i = 0, j = 5; i < j; i += 1, j -= 1) n += 1;
  return n;
}
#guard two_counters == 3

int32_t while_break(void) {
  int32_t i = 0;
  while (true) {
    i += 1;
    if (i == 3) break;
  }
  return i;
}
#guard while_break == 3

-- `&&` and `||` evaluate their right side only when needed.
static uint32_t evaluated;

bool count_true(void) {
  evaluated += 1;
  return true;
}

uint32_t short_circuit(void) {
  bool a = false && count_true();
  bool b = true || count_true();
  bool c = true && count_true();
  if (a || !b || !c) return 0;
  return evaluated;
}
-- A function using a static variable takes it and hands back its new value.
#guard short_circuit 0 == (1, 1)

/-! ## Declarations -/

uint32_t declarators(void) {
  uint32_t a = 1, b = 2, c;
  c = a + b;
  return c;
}
#guard declarators == 3

static uint32_t first = 1, second = 2;
uint32_t statics(void) {
  return first + second;
}
#guard statics 1 2 == 3

-- Function specifiers C allows in this order.
static inline uint32_t si(uint32_t x) {
  return x + 1;
}
inline uint32_t in_only(uint32_t x) {
  return x + 2;
}
static uint32_t declared_static(uint32_t);
static uint32_t declared_static(uint32_t x) {
  return x + 3;
}
uint32_t empty_params();
uint32_t empty_params() {
  return 4;
}
-- `static` too: a public function cannot call a `static` one (docs/core.md).
static uint32_t specifiers(void) {
  return si(0) + in_only(0) + declared_static(0) + empty_params();
}
#guard specifiers == 10

enum level { LOW, MID = 5, HIGH };
int32_t enums(void) {
  enum level l = HIGH;
  int32_t n = (int32_t)l;
  enum level any = 9;
  if (l != HIGH || l == LOW) {
    return 0;
  }
  switch (l) {
    case LOW: return 1;
    case MID: return 2;
    default: break;
  }
  return n + LOW + MID + (int32_t)any;
}
#guard enums == 6 + 0 + 5 + 9

/-! An enumerator is an `int` constant: stored alone, returned or passed, it converts to the type
expected as a literal does, whatever its enum's type. A local variable of the same name hides it. -/

enum status_e { STATUS_OK, STATUS_BAD = 5 };
enum colors_e { C_RED, C_GREEN, C_BLUE, C_COUNT };
enum below_e { BELOW_A = -3, BELOW_B };
int32_t status_of(int32_t x) {
  if (x > 0) {
    return STATUS_OK;
  }
  return STATUS_BAD;
}
#guard status_of 1 == 0 && status_of 0 == 5

int32_t plus_one(int32_t x) {
  return x + 1;
}
const int32_t STATUS_K = STATUS_BAD;
struct mixed {
  int32_t c;
  uint8_t d;
};
int32_t enumerators_stored(void) {
  int32_t r = STATUS_BAD;
  uint8_t b = STATUS_BAD;
  int32_t n = 0;
  for (int32_t i = C_RED; i < C_COUNT; i += 1) {
    n += i;
  }
  struct mixed p = { .c = STATUS_BAD, .d = STATUS_BAD };
  return r + b + plus_one(STATUS_BAD) + n + p.c + p.d + STATUS_K;
}
#guard enumerators_stored == 5 + 5 + 6 + 3 + 10 + 5

int64_t below_wide(void) {
  int64_t w = BELOW_A;
  return w;
}
uint32_t below_unsigned(void) {
  uint32_t u = BELOW_A;
  return u;
}
uint8_t below_byte(void) {
  uint8_t b = BELOW_A;
  return b;
}
#guard below_wide == -3 && below_unsigned == 4294967293 && below_byte == 253

int32_t hidden_enumerator(void) {
  int32_t STATUS_BAD = 7;
  return STATUS_BAD;
}
#guard hidden_enumerator == 7

-- Constant expressions of enumerators are constants, as expressions of literals are: `~F_W` is the
-- `int` -3, which converts to `unsigned int` as C converts it.
enum flags_e { F_R = 1, F_W = 2, F_X = 4 };
uint32_t flags(void) {
  uint32_t m = F_R | F_W;
  m |= F_X;
  m &= ~F_W;
  if (m & F_R) {
    return m;
  }
  return 0;
}
#guard flags == 5

-- Stored through a pointer, a member, an element, or to a static variable, and parenthesized.
struct inner_s {
  int32_t m;
};
struct outer_s {
  int32_t m;
  int32_t a[2];
  struct inner_s in;
};
void status_out(int32_t *p) {
  *p = STATUS_BAD;
}
void status_members(struct outer_s *p) {
  (*p).m = STATUS_BAD;
  p->a[1] = STATUS_BAD;
}
void status_arrow(struct outer_s *p) {
  p->m = STATUS_BAD;
  p->in.m = STATUS_BAD;
}
void status_out2(int32_t **out) {
  **out = STATUS_BAD;
}
int32_t enumerators_through(void) {
  int32_t x = 0;
  status_out(&x);
  struct outer_s o = { 0 };
  status_members(&o);
  struct outer_s q = { 0 };
  status_arrow(&q);
  struct outer_s xs[2];
  xs[1].m = STATUS_BAD;
  xs[1].in.m = STATUS_BAD;
  struct outer_s w;
  w.in.m = STATUS_BAD;
  w.a[0] = STATUS_BAD;
  int32_t r = (STATUS_BAD);
  return x + o.m + o.a[1] + q.m + q.in.m + xs[1].m + xs[1].in.m + w.in.m + w.a[0] + r;
}
#guard enumerators_through == 5 + 10 + 10 + 20 + 5

static int32_t status_static = 0;
static struct outer_s status_static_s;
int32_t enumerators_static(void) {
  status_static = STATUS_BAD;
  status_static_s.m = STATUS_BAD;
  status_static_s.in.m = (STATUS_BAD);
  return status_static + status_static_s.m + status_static_s.in.m;
}
#guard (enumerators_static 0 default).1 == 15

-- Only C code converts an enumerator: in Lean it is a value of its enum's type, as any constant
-- is of its own.
/--
error: Type mismatch
  STATUS_BAD
has type
  status_e
but is expected to have type
  Int32
-/
#guard_msgs in
def lean_enumerator : Int32 := STATUS_BAD

-- The struct members' types, and a positional initializer's and an assignment's.
int32_t enumerator_members(void) {
  struct mixed p = { STATUS_BAD, STATUS_BAD };
  struct mixed q;
  q.c = STATUS_BAD;
  q.d = STATUS_BAD;
  int32_t xs[2] = { STATUS_BAD, STATUS_OK };
  return p.c + p.d + q.c + q.d + xs[0];
}
#guard enumerator_members == 25

/-! ## Structs and arrays are values -/

struct point {
  int32_t x;
  int32_t y;
};

void move_by_value(struct point p) {
  p.x = 9;
}

void move_through(struct point *p) {
  p->x = 9;
}

struct point make_point(int32_t x) {
  struct point p = { .x = x };
  return p;
}

int32_t struct_values(void) {
  struct point p = { 1, 2 };
  struct point q = p;
  q.x = 5;
  move_by_value(p);
  int32_t r = p.x;
  move_through(&q);
  r += q.x;
  r += make_point(4).y;
  r += (int32_t)sizeof(struct point);
  return r;
}
-- `q` is a copy; a struct passed by value is the callee's own; `.y` not given is zero.
#guard struct_values == 1 + 9 + 0 + 8

-- Only a struct or union has members: not Lean's dot notation on a scalar or an array.
/-- error: `int32_t` is not a struct or union: it has no member `toInt64` -/
#guard_msgs in
int64_t member_of_scalar(int32_t x) {
  return x.toInt64;
}

/-- error: `int32_t` is not a struct or union: it has no member `toInt64` -/
#guard_msgs in
int64_t member_of_member(struct point p) {
  return p.x.toInt64;
}

/-- error: `bool` is not a struct or union: it has no member `toUInt32` -/
#guard_msgs in
uint32_t member_of_bool(bool b) {
  return b.toUInt32;
}

/-- error: an array has no members: `size` is not one -/
#guard_msgs in
uint32_t member_of_array_param(uint32_t a[]) {
  return a.size.toUInt32;
}

/-- error: an array has no members: `size` is not one -/
#guard_msgs in
uint32_t member_of_array(void) {
  uint32_t a[2] = { 1, 2 };
  return a.size.toUInt32;
}

/-- error: an array has no members: `x` is not one -/
#guard_msgs in
int32_t member_of_struct_array(void) {
  struct point a[2];
  return a.x;
}

/-- error: `int32_t` is not a struct or union: it has no member `toInt64` -/
#guard_msgs in
void member_of_scalar_write(int32_t x) {
  x.toInt64 = 3;
}

static int32_t member_static = 1;

/-- error: `int32_t` is not a struct or union: it has no member `toInt64` -/
#guard_msgs in
int64_t member_of_static(void) {
  return member_static.toInt64;
}

/-- error: `int32_t` is not a struct or union: it has no member `toInt64` -/
#guard_msgs in
int64_t member_of_call(void) {
  return make_point(1).x.toInt64;
}

/-- error: `uint32_t` is not a struct or union: it has no member `toUInt64` -/
#guard_msgs in
uint64_t member_of_scalar_call(void) {
  return compound(1).toUInt64;
}

void set_first(uint32_t a[]) {
  a[0] = 7;
}

uint32_t array_parameter(void) {
  uint32_t a[3] = { 1, 2 };
  set_first(a);
  return a[0] + a[1] + a[2];
}
-- An array parameter is the caller's array.
#guard array_parameter == 7 + 2 + 0

int32_t sum_both(int32_t *a, int32_t *b) {
  return *a + *b;
}

void bump_both(int32_t *a, int32_t *b) {
  *a += 1;
  *b += 10;
}

int32_t shared_arguments(void) {
  int32_t x = 3;
  int32_t xs[2] = { 1, 2 };
  int32_t r = sum_both(&x, &x);
  bump_both(&xs[0], &xs[1]);
  return r + xs[0] + xs[1];
}
-- One object may be passed twice where nothing is written through it, and the elements at two
-- literal indices are two objects.
#guard shared_arguments == 6 + 2 + 12

static int32_t counted = 4;

static int32_t plus_counted(int32_t *p) {
  return *p + counted;
}

static int32_t read_static_twice(void) {
  return plus_counted(&counted);
}
-- A function may read a static variable that it is also passed a pointer to.
#guard read_static_twice 4 == (8, 4)

void swap(int32_t *a, int32_t *b) {
  int32_t t = *a;
  *a = *b;
  *b = t;
}

struct counts {
  int32_t v[2];
  int32_t n;
};

void set_first_count(int32_t v[]) {
  v[0] = 9;
}

int32_t set_n(struct counts *c, int32_t n) {
  c->n = n + 1;
  return c->n;
}

int32_t neighbours(uint32_t i) {
  int32_t xs[4] = { 1, 2, 3, 4 };
  struct counts c = { .n = 4 };
  swap(&xs[i], &xs[i + 1]);
  swap(&xs[i + 2], &xs[1 + i]);
  set_first_count(c.v);
  int32_t r = set_n(&c, c.n);
  return xs[0] * 1000 + xs[1] * 100 + xs[2] * 10 + xs[3] + c.v[0] + r;
}
-- `i` plus two different literals are two elements, as two literals are. A scalar member is
-- passed by value, as in C, and an array member is the struct's own array.
#guard neighbours 0 == 2314 + 9 + 5

/-! Every argument is computed before the call, so one that reads a variable passed by pointer
reads its value before the callee writes it. -/

int32_t bump_return(int32_t *a, int32_t b) {
  *a += 1;
  return b;
}

int32_t plus_ten(int32_t v) {
  return v + 10;
}

int32_t value_after(int32_t *a, int32_t b) {
  return bump_return(a, *a + b);
}

struct inner_m {
  int32_t m;
};

struct outer_m {
  struct inner_m in;
  int32_t k;
};

int32_t through_member(struct inner_m *p) {
  int32_t r = bump_return(&p->m, p->m);
  return r * 100 + p->m;
}

int32_t bump_struct(struct inner_m *a, struct inner_m b) {
  a->m += 1;
  return b.m;
}

int32_t two_out(int32_t *a, int32_t *b, int32_t c, int32_t d) {
  *a += c;
  *b += d;
  return c * d;
}

int32_t arguments_first(void) {
  int32_t x = 5;
  int32_t r = bump_return(&x, x);
  r = r * 100 + bump_return(&x, x * 2);
  r = r * 100 + bump_return(&x, plus_ten(x));
  r = r * 100 + bump_return(&x, x > 7 ? 1 : 2);
  return r * 100 + x;
}
-- 5, then 6 * 2, then 7 + 10, then 8 > 7, and `x` bumped four times.
#guard arguments_first == 512170109

int64_t arguments_first_parts(void) {
  struct inner_m s = { 5 };
  struct outer_m o = { { 5 }, 1 };
  int32_t xs[3] = { 4, 5, 6 };
  int64_t r = (int64_t)bump_return(&s.m, s.m);
  r = r * 100 + bump_return(&o.in.m, o.in.m + o.k);
  r = r * 100 + bump_return(&xs[1], xs[1] + xs[0]);
  r = r * 100 + bump_struct(&s, s);
  return r * 1000 + s.m * 100 + o.in.m * 10 + xs[1];
}
-- `s.m` is 5, then 6 passed by value in `s`; `o.in.m` and `xs[1]` are bumped once each.
#guard arguments_first_parts == 5060906766

int64_t arguments_first_calls(void) {
  int32_t x = 5;
  int32_t y = 3;
  struct inner_m s = { 5 };
  int64_t r = (int64_t)value_after(&x, x);
  r = r * 1000 + through_member(&s);
  r = r * 100 + two_out(&x, &y, y, x);
  int32_t z = 1;
  if (bump_return(&z, z) == 1) {
    r = r * 10 + z;
  }
  return r * 100 + x * 10 + y;
}
-- `value_after` passes 5 + 5 while `x` is 5, then `x` is 6; `two_out` gets 3 and 6, which leave
-- `x` and `y` 9 and 9; the condition compares the 1 that `z` held.
#guard arguments_first_calls == 1050618299

int32_t read_m(const struct inner_m *p) {
  return p->m;
}

void set_m(struct inner_m *p, int32_t v) {
  p->m = v;
}

int64_t calls_in_arguments(void) {
  int32_t x = 5;
  int32_t y = 3;
  struct inner_m s = { 5 };
  int64_t r = (int64_t)bump_return(&x, bump_return(&y, y));
  r = r * 100 + bump_return(&x, bump_return(&x, x) + bump_return(&s.m, 1));
  set_m(&s, read_m(&s) * 2);
  r = r * 100 + plus_ten(bump_return(&y, y));
  return r * 10000 + x * 1000 + y * 100 + s.m;
}
-- C makes a call in an argument before the call it is an argument of: `bump_return(&x, x)` passes
-- 6 and leaves `x` 7, which the outer call then bumps to 8; `s.m` is 6, then doubled.
#guard calls_in_arguments == 307148512

int32_t address_in_parentheses(void) {
  int32_t x = 5;
  struct inner_m s = { 1 };
  int32_t r = bump_return((&x), 2);
  r = r * 10 + bump_return(&(x), 3);
  r = r * 10 + bump_return(&(s.m), 4);
  r = r * 10 + bump_return(((&(s).m)), 0);
  return r * 100 + x * 10 + s.m;
}
#guard address_in_parentheses == 234073

/-! ## Choices the core makes where C leaves one

Implementation-defined in C, made as Clang and GCC make them on the supported targets. -/

int32_t shift_negative(int32_t x) {
  return x >> 1;
}
-- `>>` of a negative value is arithmetic.
#guard shift_negative (-8) == -4

int8_t narrow_signed(void) {
  int8_t x = 200;
  char c = 200;
  return x + c;
}
-- Out-of-range conversions to a signed type keep the low bits; `char` is signed.
#guard narrow_signed == -112

int32_t wide_to_int(void) {
  return (int32_t)3000000000u;
}
#guard wide_to_int == -1294967296

-- An enum is an `unsigned int` when no enumerator is negative, and an `int` otherwise. Its
-- enumerators are `int`s either way: `GROWS - 1` is -1.
enum grows { GROWS, SHRINKS };
enum signed_e { BELOW = -1, AT };
bool enum_types(void) {
  enum grows g = -1;
  enum signed_e s = -1;
  return g > 0 && s < 0 && GROWS - 1 < 0;
}
#guard enum_types

-- A bit field of enum type has the enum's signedness.
struct enum_bits {
  enum grows g : 2;
  enum signed_e s : 2;
};
int32_t enum_bit_fields(void) {
  struct enum_bits b = { .g = 3, .s = 3 };
  return (int32_t)b.g * 10 + b.s;
}
#guard enum_bit_fields == 30 - 1

size_t sizes(void) {
  return sizeof(long) + sizeof(int) + sizeof(short) + sizeof(size_t) + sizeof(bool);
}
#guard sizes == 8 + 4 + 2 + 8 + 1

/-! Unspecified in C. -/

-- A variable read beside a call that writes it through a pointer, in another operand or argument:
-- C leaves open whether it is read before or after the call. GCC and Clang read `x` first in
-- `x * 1000 + f(&x, 1)`, and differ on `x + f(&x, 1)`, `x < f(&x, 1)` and `x = x + f(&x, 1)`.
/--
error: `x` is read beside the call of `bump_return`, which writes through `&x`: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs in
int32_t read_beside_call(void) {
  int32_t x = 1;
  return x * 1000 + bump_return(&x, 1);
}

-- With the call first too: GCC and Clang agree here, but C leaves it as open.
/--
error: `x` is read beside the call of `bump_return`, which writes through `&x`: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs in
int32_t call_beside_read(void) {
  int32_t x = 1;
  return bump_return(&x, 1) * 1000 + x;
}

int32_t sum_of(int32_t a, int32_t b) {
  return a + b;
}

-- In another argument of a call, another value of a brace initializer, an arm of `?:`, the
-- argument of another call, and an index of the target of an assignment.
/--
error: `x` is read beside the call of `bump_return`, which writes through `&x`: C leaves open which comes first. Make the call, or the read, in a statement of its own
---
error: `s.m` is read beside the call of `bump_return`, which writes through `&s.m`: C leaves open which comes first. Make the call, or the read, in a statement of its own
---
error: `x` is read beside the call of `bump_return`, which writes through `&x`: C leaves open which comes first. Make the call, or the read, in a statement of its own
---
error: `o.in.m` is read beside the call of `bump_return`, which writes through `&o.in.m`: C leaves open which comes first. Make the call, or the read, in a statement of its own
---
error: `i` is read beside the call of `bump_return`, which writes through `&i`: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs in
int32_t reads_beside_calls(bool c) {
  int32_t x = 1;
  int32_t r = sum_of(x, bump_return(&x, 1));
  struct inner_m s = { 1 };
  struct outer_m t = { { s.m }, bump_return(&s.m, 1) };
  r = (c ? x : 0) + bump_return(&x, 1);
  struct outer_m o = { { 1 }, 2 };
  r = bump_return(&o.k, o.in.m) + bump_return(&o.in.m, 7);
  int32_t xs[2] = { 0, 0 };
  int32_t i = 0;
  xs[i] = bump_return(&i, 1);
  return r + t.k;
}

-- A compound assignment reads its target.
/--
error: `y` is read beside the call of `bump_return`, which writes through `&y`: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs in
int32_t compound_beside_call(void) {
  int32_t y = 5;
  y += bump_return(&y, y);
  return y;
}

int32_t bump_first(int32_t v[]) {
  v[0] = v[0] + 1;
  return v[1];
}

-- An element of a member array, read beside a call that writes through the array, in an operand
-- or in an index of the target of an assignment.
/--
error: `c.v[0]` is read beside the call of `bump_first`, which writes through `c.v`: C leaves open which comes first. Make the call, or the read, in a statement of its own
---
error: `p->v[0]` is read beside the call of `bump_first`, which writes through `p->v`: C leaves open which comes first. Make the call, or the read, in a statement of its own
---
error: `c.v[1]` is read beside the call of `bump_first`, which writes through `c.v`: C leaves open which comes first. Make the call, or the read, in a statement of its own
---
error: `p->v[1]` is read beside the call of `bump_first`, which writes through `p->v`: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs in
int32_t elements_beside_calls(struct counts *p) {
  struct counts c = { .n = 1 };
  int32_t r = c.v[0] + bump_first(c.v);
  r = r + p->v[0] * bump_first(p->v);
  int32_t xs[2] = { 0, 0 };
  xs[c.v[1] & 1] = bump_first(c.v);
  xs[p->v[1] & 1] = bump_first(p->v);
  return r + xs[0];
}

int32_t first_of(int32_t v[]) {
  return v[0];
}

int32_t bump0(int32_t *p) {
  *p = *p + 1;
  return 0;
}

-- An element of an array of pointers passed to a call is a pointer it writes through; another
-- element is another pointer.
/--
error: `*ps[0]` is read beside the call of `bump0`, which writes through `ps[0]`: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs in
int32_t pointer_elements_beside_calls(void) {
  int32_t *ps[2];
  ps[0] = calloc(1, sizeof(int32_t));
  ps[1] = calloc(1, sizeof(int32_t));
  int32_t r = *ps[0] + bump0(ps[0]);
  return r + *ps[1] + bump0(ps[0]);
}

-- A member array passed to two calls in different arguments of one call, one writing through it.
/--
error: `c.v`, passed to `bump_first`, and `c.v`, passed to `first_of`, in different arguments of one call, reach the same object, which one of the calls writes through: C leaves open which argument is computed first, and GCC and Clang differ. Make the calls in separate statements
-/
#guard_msgs in
int32_t member_in_two_arguments(void) {
  struct counts c = { .n = 1 };
  return sum_of(bump_first(c.v), first_of(c.v));
}

-- The member array passed itself, or another member, is not what the call writes through it.
int32_t members_beside_calls(void) {
  struct counts c = { .n = 4 };
  c.v[0] = 3;
  c.v[1] = 5;
  int32_t r = first_of(c.v) + bump_first(c.v);
  return r * 10 + c.n + bump_first(c.v);
}
-- `first_of` is called first, as GCC and Clang call it, and reads 3.
#guard members_beside_calls == (3 + 5) * 10 + 4 + 5

-- C orders these: a call's arguments before the call, the call in an argument before the call
-- it is passed to, the left of `&&` before the right, the condition of `?:` before its arms, and
-- the right of `=` before the target is written. A call that only reads is never refused.
int32_t ordered_reads(void) {
  int32_t x = 5;
  int32_t r = bump_return(&x, x);
  r = r * 10 + bump_return(&x, bump_return(&x, 1));
  bool b = x > 6 && bump_return(&x, 1) > 0;
  r = r * 10 + (bump_return(&x, 9) > 5 ? x : 0);
  x = bump_return(&x, 1) + 1;
  struct inner_m s = { 3 };
  s.m = bump_return(&s.m, 4);
  return r * 1000 + x * 100 + (s.m + read_m(&s)) * 10 + (b ? 1 : 0);
}
-- 5, then 1, then 10 after `x` is bumped to 10; `x` is 2 and `s.m` 4.
#guard ordered_reads == 520000 + 200 + 80 + 1

int32_t next_value(int32_t *s) {
  *s = *s * 5 + 1;
  return *s;
}

struct lexer {
  int32_t pos;
};

int32_t next_pos(struct lexer *l) {
  l->pos += 1;
  return l->pos;
}

struct pair_v {
  int32_t a;
  int32_t b;
};

int32_t operands_in_order(void) {
  int32_t s = 1;
  int32_t r = next_value(&s) * 1000 + next_value(&s);
  bool less = next_value(&s) < next_value(&s);
  struct lexer l = { 0 };
  struct pair_v p = { next_value(&s), next_pos(&l) + next_pos(&l) * 10 };
  return (r - p.a) * 10 + (less ? 1 : 0) + p.b * 100;
}
-- The operands of an operator, and the values of a brace initializer, are computed left to right,
-- calls included, as GCC and Clang compute them: 6 then 31, 156 < 781, then 3906 and 1 + 2 * 10.
#guard operands_in_order == 2125 * 10 + 1 + 2100

int32_t next_two(struct lexer *l) {
  return next_pos(l) + next_pos(l) * 10;
}

int32_t operands_through_pointer(void) {
  struct lexer *l = malloc(sizeof(struct lexer));
  return next_two(l);
}
#guard operands_through_pointer == 1 + 2 * 10

/-! Undefined in C, defined by the core. -/

int32_t signed_overflow(int32_t x) {
  return x + 1;
}
-- Signed overflow wraps.
#guard signed_overflow 2147483647 == -2147483648

uint32_t divide(uint32_t a, uint32_t b) {
  return a / b;
}
-- Division by zero gives 0.
#guard divide 5 0 == 0

int32_t remainder_signed(int32_t a, int32_t b) {
  return a % b;
}
uint32_t remainder_unsigned(uint32_t a, uint32_t b) {
  return a % b;
}
-- Remainder by zero gives the dividend, as ARM64's divide and multiply-subtract do.
#guard remainder_signed 5 0 == 5 && remainder_signed (-5) 0 == -5
#guard remainder_unsigned 5 0 == 5

uint32_t shift_wide(uint32_t x, uint32_t s) {
  return x << s;
}
-- A shift by the width or more is taken modulo the width.
#guard shift_wide 1 33 == 2

-- `1` is an `int`: `1 << 40` is `1 << 8`.
uint64_t literal_shift(void) {
  uint64_t x = 1 << 40;
  return x;
}
#guard literal_shift == 256

int32_t saturate(double d) {
  return (int32_t)d;
}
-- A float out of range converts to the nearest value, and NaN to 0.
#guard saturate 1e20 == 2147483647 && saturate (-1e20) == -2147483648

int32_t uninitialized(void) {
  int32_t x;
  return x;
}
-- A local read before it is assigned is zero.
#guard uninitialized == 0

/-! ## Valid C the core rejects

A restriction is an error, never a different meaning. -/

-- C leaves a character constant outside one byte to the implementation; Clang rejects it.
/-- error: the character constant 'é' does not fit a `char`, which holds one byte: write a character outside ASCII in a string literal -/
#guard_msgs in
int32_t wide_char(void) {
  return 'é';
}

/-- error: the character constant '\u00e9' does not fit a `char`, which holds one byte: write a character outside ASCII in a string literal -/
#guard_msgs in
int32_t wide_char_escape(void) {
  return '\u00e9';
}

-- C reads every hex digit after `\x`, so `"\x414"` is one escape, where Lean reads `\x41` and `4`.
/-- error: C reads every hex digit after `\x` as part of the escape, so `\x414` is one escape, not `\x41` and `4`: write the next character as an escape too, `\x41\x34` -/
#guard_msgs in
int8_t long_hex_escape(void) {
  char s[] = "\x414";
  return s[0];
}

/-- error: C reads every hex digit after `\x` as part of the escape, so `\x41b` is one escape, not `\x41` and `b`: write the next character as an escape too, `\x41\x62` -/
#guard_msgs in
int8_t long_hex_escape_sized(void) {
  char s[8] = "\x41bc";
  return s[0];
}

-- A variable of enum type converts by its enum's type, as any variable does: an `int32_t` does not
-- hold every `unsigned int`.
/-- error: C converts this `uint32_t` to `int32_t`, which changes some of its values: cast it, `(int32_t)g` -/
#guard_msgs in
int32_t enum_variable_to_int(enum grows g) {
  int32_t n = g;
  return n;
}

-- Stored where C would change some of its values, a value needs a cast: an `int32_t` to a
-- `uint32_t`, a wider integer to a narrower one, an `int32_t` to a `float`, a `double` to a `float`.
/-- error: C converts this `int32_t` to `uint32_t`, which changes some of its values: cast it, `(uint32_t)i` -/
#guard_msgs in
uint32_t store_signed(int32_t i) {
  uint32_t u = i;
  return u;
}

/-- error: C converts this `int64_t` to `int32_t`, which changes some of its values: cast it, `(int32_t)n` -/
#guard_msgs in
int32_t pass_narrower(int64_t n) {
  return int_of(n);
}

/-- error: C converts this `int32_t` to `float`, which changes some of its values: cast it, `(float)(...)` -/
#guard_msgs in
float return_inexact(int32_t *p) {
  return *p;
}

/-- error: C converts this `double` to `float`, which changes some of its values: cast it, `(float)(...)` -/
#guard_msgs in
void assign_narrower(struct widened *s, float f) {
  f = s->d;
}

/-- error: C converts this `uint8_t` to a 3-bit `uint32_t` bit field, which changes some of its values: cast it, `(uint32_t)m` -/
#guard_msgs in
void store_to_bit_field(struct widened *s, uint8_t m) {
  s->low = m;
}

-- A pointer does not convert, and neither does a variable passed by `&`: the callee would write an
-- `int32_t` where the variable holds a `uint8_t`.
/--
error: Type mismatch
  q
has type
  Option uint8_t
but is expected to have type
  Option int32_t
-/
#guard_msgs in
int32_t pointer_to_wider(uint8_t *q) {
  int32_t *p = q;
  return *p;
}

void set_int(int32_t *p) {
  *p = 4;
}

/--
error: Type mismatch
  part✝
has type
  uint8_t
but is expected to have type
  int32_t
---
error: Type mismatch
  r✝.snd
has type
  int32_t
but is expected to have type
  uint8_t
-/
#guard_msgs in
int32_t address_of_narrower(void) {
  uint8_t m = 1;
  set_int(&m);
  return m;
}

/-- error: falling through to the next case is not supported; end the case with `break` -/
#guard_msgs in
int32_t falls_through(int32_t x) {
  switch (x) {
    case 0:
      x = 1;
    case 1:
      x = 2;
      break;
  }
  return x;
}

-- `--` starts a Lean comment, so the core has neither `--` nor `++`.
/-- error: `++` is not supported: write `x += 1` -/
#guard_msgs in
int32_t post_increment(int32_t x) {
  x++;
  return x;
}

/-- error: `++` is not supported: write `i += 1` -/
#guard_msgs in
int32_t pre_increment_step(int32_t n) {
  int32_t s = 0;
  for (int32_t i = 0; i < n; ++i) s += i;
  return s;
}

-- A space after `--` makes an ordinary comment.
int32_t spaced_comment(int32_t x) {
  -- x stays as it is, and x--; here is part of the comment
  --TODO: none
  return x;
}
#guard spaced_comment 1 == 1

-- `--x;` parses, as nothing: without the error, the function would return `x` unchanged.
/-- error: `--` starts a Lean comment, so this is not a decrement: write `x -= 1` -/
#guard_msgs in
int32_t pre_decrement(int32_t x) {
  --x;
  return x;
}

/-- error: `--` starts a Lean comment, so this is not a decrement: write `p->x -= 1` -/
#guard_msgs in
int32_t pre_decrement_member(struct point *p) {
  --p->x;
  return p->x;
}

-- `x--;` followed by `y = x;` parses as `x y = x;`, a declaration of `y` of type `x`.
/-- error: `--` starts a Lean comment, so this is not a decrement: write `x -= 1` -/
#guard_msgs in
int32_t post_decrement_then_assign(int32_t x) {
  int32_t y = 0;
  x--;
  y = x;
  return y;
}

/-- The error parsing each C declaration in `srcs`, or `parsed`. -/
meta def parseErrors (srcs : List String) : Lean.Elab.Command.CommandElabM Unit := do
  for src in srcs do
    match Lean.Parser.runParserCategory (← Lean.getEnv) `command src with
    | .ok _ => Lean.logInfo "parsed"
    | .error e => Lean.logInfo e

-- A decrement is an error wherever it is, at its `--`. Lean reads the rest of the line as a
-- comment, so without the check `--x;` would compile to nothing, and the others would fail to
-- parse further on, or as `{ x--; }`, parse as something else.
/--
info: <input>:2:3: `--` starts a Lean comment, so this is not a decrement: write `x -= 1`
---
info: <input>:2:30: `--` starts a Lean comment, so this is not a decrement: write `i -= 1`
---
info: <input>:2:29: `--` starts a Lean comment, so this is not a decrement: write `i -= 1`
---
info: <input>:2:19: `--` starts a Lean comment, so this is not a decrement: write `x -= 1`
---
info: <input>:3:5: `--` starts a Lean comment, so this is not a decrement: write `x -= 1`
---
info: <input>:2:16: `--` starts a Lean comment, so this is not a decrement: write `x -= 1`
---
info: <input>:2:14: `--` starts a Lean comment, so this is not a decrement: write `x -= 1`
---
info: <input>:2:10: `--` starts a Lean comment, so this is not a decrement: write `x -= 1`
---
info: <input>:2:9: `--` starts a Lean comment, so this is not a decrement: write `x -= 1`
---
info: <input>:2:7: `--` starts a Lean comment, so this is not a decrement: write `x -= 1`
---
info: <input>:2:15: `--` starts a Lean comment, so this is not a decrement: write `x -= 1`
-/
#guard_msgs in
#eval parseErrors [
  "int32_t f(int32_t x) {\n  x--;\n  return x;\n}",
  "int32_t f(int32_t n) {\n  for (int32_t i = n; i > 0; i--) n += 1;\n  return n;\n}",
  "int32_t f(int32_t n) {\n  for (int32_t i = n; i > 0; --i) n += 1;\n  return n;\n}",
  "int32_t f(int32_t x) {\n  while (x > 0) { x--; }\n  return x;\n}",
  "int32_t f(int32_t x) {\n  while (x > 0) {\n    x--;\n  }\n  return x;\n}",
  "int32_t f(int32_t x) {\n  if (x > 0) { x--; }\n  return x;\n}",
  "int32_t f(int32_t x) {\n  if (x > 0) x--;\n  return x;\n}",
  "int32_t f(int32_t x) {\n  while (x--) { }\n  return x;\n}",
  "int32_t f(int32_t x) {\n  while (--x) { }\n  return x;\n}",
  "int32_t f(int32_t x) {\n  y = x--;\n  return y;\n}",
  "int32_t f(int32_t x) {\n  int32_t y = x--;\n  return y;\n}"]

/-- error: `extern` variables are not supported: a module's variables are its own, `static` -/
#guard_msgs in
extern uint32_t shared_counter;

/-- error: a `static const` never changes: declare it `const` -/
#guard_msgs in
static const uint32_t LIMIT = 4;

int32_t pair_of(int32_t a, int32_t b) {
  return a * 1000 + b;
}

/--
error: `&x`, passed to `bump_return`, and `&x`, passed to `bump_return`, in different arguments of one call, reach the same object, which one of the calls writes through: C leaves open which argument is computed first, and GCC and Clang differ. Make the calls in separate statements
-/
#guard_msgs in
int32_t two_calls_one_object(void) {
  int32_t x = 5;
  return pair_of(bump_return(&x, 1), bump_return(&x, 2));
}

-- Through the argument of a third call too, and where one of them only reads.
/--
error: `&s`, passed to `read_m`, and `&(s.m)`, passed to `bump_return`, in different arguments of one call, reach the same object, which one of the calls writes through: C leaves open which argument is computed first, and GCC and Clang differ. Make the calls in separate statements
-/
#guard_msgs in
int32_t read_and_write_in_arguments(void) {
  struct inner_m s = { 5 };
  return pair_of(plus_ten(read_m(&s)), bump_return(&(s.m), 0));
}

-- Two calls that only read may be made in either order, and the operands of one argument are
-- computed left to right, as elsewhere.
int32_t calls_in_one_argument(void) {
  struct inner_m s = { 5 };
  int32_t x = 5;
  return pair_of(read_m(&s), read_m(&(s))) * 100000 + pair_of(value_after(&x, 0) + value_after(&x, 0) * 10, 1);
}
#guard calls_in_one_argument == 500500000 + 65001

/-- error: `&` is supported only on the argument of a call -/
#guard_msgs in
int32_t address_of_local(void) {
  int32_t x = 1;
  int32_t *p = &x;
  return x;
}

-- C converts `a` to `unsigned int`, where -1 is 4294967295.
/--
error: `int32_t` and `uint32_t` operands: C converts the `int32_t` to `uint32_t`, which changes some of its values. Cast one of them
-/
#guard_msgs in
bool signed_unsigned(int32_t a, uint32_t b) {
  return a < b;
}

-- `-0xFFFFFFFF` is the `unsigned int` 1, so C converts `a` to `unsigned int` too.
/--
error: `int32_t` and `uint32_t` operands: C converts the `int32_t` to `uint32_t`, which changes some of its values. Cast one of them
-/
#guard_msgs in
bool negated_unsigned_signed(int32_t a) {
  return (-0xFFFFFFFF) < a;
}

/--
error: C converts this `int32_t` to `uint32_t`, which changes some of its values: cast it, `(uint32_t)(...)`
-/
#guard_msgs in
uint32_t store_converted(int32_t a) {
  uint32_t r = a + 1;
  return r;
}

/-- error: `18446744073709551615` does not fit a `long`; write it in hex, or with `ull` -/
#guard_msgs in
uint64_t too_large(uint64_t x) {
  return x + 18446744073709551615;
}

-- A floating constant computes in `double`, as `a * 0.5` does, which C then converts to the
-- `uint8_t`: an error, as for any `double` stored to an integer.
/--
error: C converts this `double` to `uint8_t`, which changes some of its values: cast it, `(uint8_t)(...)`
-/
#guard_msgs in
uint8_t floating_constant(uint8_t a) {
  uint8_t r = a * (1.0 / 2.0);
  return r;
}

/--
error: C converts this `double` to `uint8_t`, which changes some of its values: cast it, `(uint8_t)(...)`
-/
#guard_msgs in
uint8_t floating_compound(uint8_t x) {
  x *= 1.0 / 2.0;
  return x;
}

/--
error: C converts this `double` to `uint32_t`, which changes some of its values: cast it, `(uint32_t)(...)`
-/
#guard_msgs in
uint32_t floating_bit_field(void) {
  struct small_bits s = { 5, 0 };
  s.a *= 1.0 / 2.0;
  return s.a;
}

-- Arguments passed by pointer are each passed as their own value, so two that reach the same
-- object, where the callee writes through either, would not see each other's writes.
int32_t write_b_read_a(int32_t *a, int32_t *b) {
  *b = 2;
  return *a;
}

/--
error: `&x` is passed to `write_b_read_a` twice, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
-/
#guard_msgs in
int32_t same_variable_twice(void) {
  int32_t x = 0;
  return write_b_read_a(&x, &x);
}

void copy_first(int32_t a[], int32_t b[]) {
  a[0] = b[1];
}

/--
error: `xs` is passed to `copy_first` twice, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
-/
#guard_msgs in
void same_array_twice(void) {
  int32_t xs[2] = { 1, 2 };
  copy_first(xs, xs);
}

void set_x_from(struct point *p, int32_t *v) {
  p->x = *v;
}

/--
error: `&p.y` overlaps `&p`, both passed to `set_x_from`, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
-/
#guard_msgs in
void struct_and_member(void) {
  struct point p = { 1, 2 };
  set_x_from(&p, &p.y);
}

-- An index that is not a literal may be the other one.
/--
error: `&xs[1]` and `&xs[i]`, both passed to `write_b_read_a`, which writes through one of them, may be the same element: their indexes may be equal, and a write through one would not be seen through the other. Copy the elements to locals, pass those, and store them back
-/
#guard_msgs in
int32_t element_and_element(uint32_t i) {
  int32_t xs[2] = { 1, 2 };
  return write_b_read_a(&xs[i], &xs[1]);
}

void count_from(struct counts *c, int32_t v[]) {
  v[0] = 9;
  c->n = c->v[0];
}

void count_into(int32_t v[], struct counts *c) {
  v[0] = 9;
  c->n = c->v[0];
}

struct count_pair {
  struct counts p[2];
};

-- An array member reaches its struct's object without `&`, before the struct or after it.
/--
error: `c.v` overlaps `&c`, both passed to `count_from`, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
---
error: `&c` overlaps `c.v`, both passed to `count_into`, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
-/
#guard_msgs in
void array_member_local(void) {
  struct counts c = { .n = 0 };
  count_from(&c, c.v);
  count_into(c.v, &c);
}

/--
error: `p->v` overlaps `p`, both passed to `count_from`, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
---
error: `p` overlaps `p->v`, both passed to `count_into`, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
-/
#guard_msgs in
void array_member_pointer(struct counts *p) {
  count_from(p, p->v);
  count_into(p->v, p);
}

/--
error: `q->p[1].v` overlaps `&q->p[1]`, both passed to `count_from`, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
---
error: `&q->p[1]` overlaps `q->p[1].v`, both passed to `count_into`, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
-/
#guard_msgs in
void array_member_nested(struct count_pair *q) {
  count_from(&q->p[1], q->p[1].v);
  count_into(q->p[1].v, &q->p[1]);
}

-- Elements at two literal indices are two objects.
void array_member_apart(struct count_pair *q) {
  count_from(&q->p[0], q->p[1].v);
}

static struct counts totals;

/--
error: `totals.v` overlaps `&totals`, both passed to `count_from`, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
---
error: `&totals` overlaps `totals.v`, both passed to `count_into`, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
-/
#guard_msgs in
static void array_member_static(void) {
  count_from(&totals, totals.v);
  count_into(totals.v, &totals);
}

-- Indexes that may be equal, `i` and `j`, may be one element.
/--
error: `&xs[j]` and `&xs[i]`, both passed to `swap`, which writes through one of them, may be the same element: their indexes may be equal, and a write through one would not be seen through the other. Copy the elements to locals, pass those, and store them back
---
error: `&xs[1 + i]` overlaps `&xs[i + 1]`, both passed to `swap`, which writes through one of them: arguments passed by pointer must not overlap, since a write through one would not be seen through the other
-/
#guard_msgs in
void may_be_equal(int32_t xs[], uint32_t i, uint32_t j) {
  swap(&xs[i], &xs[j]);
  swap(&xs[i + 1], &xs[1 + i]);
}

-- The members of a union share its storage: two of them are one object.
union word {
  uint32_t u;
  int32_t i;
  uint32_t parts[2];
  struct point p;
};

int32_t write_u_read_i(uint32_t *u, int32_t *i) {
  *u = 7;
  return *i;
}

int32_t write_parts_read_i(int32_t *i, uint32_t parts[]) {
  parts[0] = 7;
  return *i;
}

int32_t read_u_and_i(uint32_t *u, int32_t *i) {
  return (int32_t)*u + *i;
}

struct tagged_word {
  uint32_t tag;
  union word w;
};

/--
error: `&w.i` and `&w.u`, both passed to `write_u_read_i`, which writes through one of them, are members of one union, which share its storage: a write through one would not be seen through the other
---
error: `w.parts` and `&w.i`, both passed to `write_parts_read_i`, which writes through one of them, are members of one union, which share its storage: a write through one would not be seen through the other
---
error: `&t.w.i` and `&t.w.u`, both passed to `write_u_read_i`, which writes through one of them, are members of one union, which share its storage: a write through one would not be seen through the other
---
error: `&p->i` and `&p->u`, both passed to `write_u_read_i`, which writes through one of them, are members of one union, which share its storage: a write through one would not be seen through the other
-/
#guard_msgs in
int32_t union_members(union word *p) {
  union word w = {};
  struct tagged_word t = {};
  int32_t r = write_u_read_i(&w.u, &w.i);
  r += write_parts_read_i(&w.i, w.parts);
  return r + write_u_read_i(&t.w.u, &t.w.i) + write_u_read_i(&p->u, &p->i);
}

int32_t union_members_apart(void) {
  union word w = {};
  union word ws[2] = {};
  int32_t r = read_u_and_i(&w.u, &w.i);
  bump_both(&w.p.x, &w.p.y);
  r += write_u_read_i(&ws[0].u, &ws[1].i);
  return r + w.p.x + w.p.y;
}
-- Reading two members is reading one object; the members of a struct in a union are apart, as
-- are members of two elements.
#guard union_members_apart == 0 + 1 + 10

-- A member of a union read beside a call that writes another member; members of a struct are apart.
/--
error: `w.i` is read beside the call of `write_u_read_i`, which writes through `&w.u`, in the same union: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs in
int32_t union_read_beside_call(void) {
  union word w = {};
  union word v = {};
  struct outer_m o = { { 1 }, 2 };
  return w.i + write_u_read_i(&w.u, &v.i) + o.k + bump_return(&o.in.m, 1);
}

-- Through a member array of the union too.
/--
error: `w.i` is read beside the call of `write_parts_read_i`, which writes through `w.parts`, in the same union: C leaves open which comes first. Make the call, or the read, in a statement of its own
---
error: `p->i` is read beside the call of `write_parts_read_i`, which writes through `p->parts`, in the same union: C leaves open which comes first. Make the call, or the read, in a statement of its own
-/
#guard_msgs in
int32_t union_read_beside_member_call(union word *p) {
  union word w = {};
  union word v = {};
  int32_t r = w.i + write_parts_read_i(&v.i, w.parts);
  return r + p->i + write_parts_read_i(&v.i, p->parts);
}

-- A function takes the static variables it uses as arguments too, those its callees use included.
static int32_t tally = 0;

static int32_t set_tally_read_p(int32_t *p) {
  tally = 5;
  return *p;
}

static int32_t via_callee(int32_t *p) {
  return set_tally_read_p(p);
}

/--
error: `set_tally_read_p` uses the static variable `tally`, so it cannot also be passed a pointer to it where it writes either: the two would be separate, and a write through one would not be seen through the other
---
error: `via_callee` uses the static variable `tally`, so it cannot also be passed a pointer to it where it writes either: the two would be separate, and a write through one would not be seen through the other
-/
#guard_msgs in
static int32_t static_and_pointer(void) {
  return set_tally_read_p(&tally) + via_callee(&tally);
}
