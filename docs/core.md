# The core

The core is the C a file is written in when it opens nothing: what `import CStyle` gives. It is
meant to be a subset of C (C17, and C23 where CStyle already follows it, as for `bool`):

- Valid C the core does not support is a compile error, never a different program. That is a
  **restriction**.
- Where C leaves a result to the implementation, or undefined, the core picks one, and only one a
  C compiler or a C engineer would find reasonable. That is a **choice**.
- Anything else the core accepts means what C means: **same**.

Code the core accepts with another meaning than C's, or code C rejects that the core accepts, is a
bug. The ones known are listed in [Known differences](#known-differences), and each is being
fixed separately.

Opinions beyond C are extensions, each enabled by an `open`:

- `open CStyle.Ext.Api`: the four-part API pattern (model parameters and `f<m>(x)` calls,
  `export`, `extern` with a body as a platform model, `implements`, `refines`, `#property`,
  `#witness`, `#pins`, `#check_api`, `#check_pins`, `c_header%`, `c_glue%`), and rules for any
  implementation (`#header`, `#provide`). See [writing-an-api.md](writing-an-api.md).
- `open CStyle.Ext.Lean`: Lean interop (`lean struct`, `lean union`, `c!(...)`).

`c_path%`, `c_update%` and `c_first%` need no `open`: the translation of the core produces them.

Without the `open`, an extension's forms are an error naming it, and its words are ordinary names.
`CStyleTest/Conformance.lean` checks the core's answers against C's; `CStyleTest/PlainC.lean`
checks that the extensions stay out of the way.

The supported targets are x86-64 and ARM64, Linux and macOS: LP64, little-endian, IEEE 754 floats,
two's complement. "As C" below means as Clang and GCC compile C for these targets;
[GCC and Clang](#gcc-and-clang) records where the two compilers disagree, and which one the core
follows.

## Lexical

| C | Core | Status |
|---|---|---|
| Identifiers | C's, plus words Lean reserves (`end`, `in`, `export`, ...) as names of variables, parameters and members | Same. As function, type and enumerator names, and as a callee, a Lean keyword is a parse error: restriction |
| `property`, `refines`, `implements`, `initially`, `lean`, `tag`, `export` | Names (the extensions' words) | Same |
| `// ...`, `/* ... */` | Not comments | Restriction: comments are Lean's, `--` and `/- -/` |
| `x--`, `--x` | `--` starts a Lean comment | An error that says to write `x -= 1`: restriction. So is `--x;` alone on a line, which Lean reads as a comment: in a function's body, a comment that reads as a decrement (`--` and, with no space, a variable and `;`, `)` or `,`) is an error. `-- text` is an ordinary comment |
| `a /-b` | `/-` starts a Lean block comment | Parse error (an unterminated comment): restriction |
| `a<-b` | `<-` is a Lean token | Parse error: restriction; write `a < -b` |
| Decimal and hex literals, `0x`/`0X` | As C | Same |
| `0b101` | 5 | Same (C23) |
| Octal literals, `010` | **Decimal, 10** | **Bug**: C reads 8 |
| Suffixes `u`, `l`, `ll`, `ul`, `ull`, `f`, any case | `u` is `uint32_t`, `l`/`ll` `int64_t`, `ul`/`ull` `uint64_t`, `f` `float` | Same |
| Unsuffixed integer and float literals | C's type: `int`, then `long`, by the value; a hex or binary literal also `unsigned int` and `unsigned long`; `1.5` is a `double`. So `1 / 2` is 0, and `0xFFFFFFFF + 1` is 0. A literal standing alone, `x = 300` or `f(1)`, converts to the type expected, as C converts it | Same. A decimal literal above `long`'s range in an expression is an error: restriction (write it in hex, or with `ull`) |
| `1.5`, `1e3`, `2.5E-1`, `1.` | As C | Same. `.5`, hex floats `0x1p3`: restriction |
| `'a'` | Its code, 97, an `int` | Same |
| Escapes `\n`, `\t`, `\r`, `\\`, `\'`, `\"`, `\x41` | As C | Same |
| `\x80` to `\xff` | One byte: `'\xff'` is -1, the value of a signed `char`, and `"\xff"` is one byte, `ff` | Same where `char` is signed (see [GCC and Clang](#gcc-and-clang)) |
| A `\x` escape followed by another hex digit, `"\x414"` | An error | Restriction: C reads every hex digit after `\x` (`"\x414"` is one escape, which Clang rejects and GCC truncates to `\x14`), where Lean reads two. Write the next character as an escape too, `"\x41\x34"` |
| Escapes `\0`, octal `\101`, `\a`, `\b`, `\f`, `\v`, `\?` | Not accepted (Lean's escapes) | Restriction |
| `'é'`, `'\u00e9'` | An error: the character does not fit a `char` | Restriction, as Clang: C leaves a character constant outside one byte to the implementation, and GCC gives 50089 with a warning |
| Multi-character constants, `'ab'` | Not accepted | Restriction |
| `"hi"`, `"é"`, `"\u00e9"` | A `char` (or `uint8_t`) array of the bytes and a zero: a character as its UTF-8 bytes, a `\x` escape as one byte | Same, for UTF-8 source |
| Adjacent string literals, `"a" "b"` | Not accepted | Restriction |
| Preprocessor | None | Restriction: use `const` for constants |

## Types

| C | Core | Status |
|---|---|---|
| `uint8_t` ... `uint64_t`, `int8_t` ... `int64_t`, `size_t`, `ssize_t`, `uintptr_t` | `UInt8` ... `Int64`, `USize`, `ISize` | Same |
| `char` | `int8_t` | Choice: `char` is signed, as on x86-64 and Apple ARM64; it is unsigned on Linux for ARM64. The generated C header says `int8_t` |
| `short`, `int`, `long`, `long long`, with `signed` or `unsigned`; `unsigned` alone | 16, 32, 64, 64 bits | Choice: LP64, as the targets |
| `bool`, `true`, `false` | `Bool` | Same (C23) |
| `float`, `double` | IEEE single and double | Same, with NaN payloads not kept (see choices) |
| `void` | `Unit` | Same |
| `enum E` | `uint32_t` when no enumerator is negative, `int32_t` otherwise; its enumerators constants of that type, which are `int`s in arithmetic: `A - 1` is -1 | Choice, as GCC and Clang: `enum E e = -1; e < 0` is false (MSVC makes every enum `int`). An enumerator is an `int` constant, as in C: stored alone to another type, `int32_t n = A;`, it converts as a literal does, and expressions of enumerators, `R | W`, are constants. An enum and its own enumerators need no casts. A variable of enum type stored to another type converts by its enum's type, as any variable does: `int64_t n = e;` converts, and `int32_t n = e;` for an `unsigned int` enum is an error naming the cast: restriction |
| `struct T`, `union T` | C's layout; see the README's "Structs" | Same |
| `struct __attribute__((packed)) T { ... }`, `struct T { ... } __attribute__((packed))` | GCC's packed layout | Same. After a typedef's name, where GCC and Clang ignore it, `packed` is an error; any other attribute is an error |
| `struct T;` | An incomplete struct, whose pointers are handles | Same; `T v;` and `malloc(sizeof(T))` are errors, as in C |
| `T *` | A heap object or `NULL`; see [Pointers](#pointers) | Restriction where C's pointers do more |
| `T a[N]` | A fixed array | Same. Arrays of arrays: restriction |
| `const T` | A variable that cannot be assigned | Same. `T const`: restriction |
| `volatile`, `restrict`, `register`, `_Atomic`, `_Complex`, `long double`, function pointers, variable-length arrays | Not accepted | Restriction |
| Type names | A struct, union or enum with its keyword unless a `typedef` named it | Same |

## Expressions

Every operator has C's precedence and associativity: `a << 1 + 1` is `a << 2`, `a & b | c` is
`(a & b) | c`, `a ? b : c ? d : e` nests to the right, `if (x) if (y) s; else t;` gives the `else`
to the inner `if`. `(x) - y` is a subtraction when `x` is a variable and a cast of `-y` when `x`
names a type, as in C.

| C | Core | Status |
|---|---|---|
| `a < b > (c)` | Two comparisons, `(a < b) > (c)` | Same. With `CStyle.Ext.Api` open it is a model call |
| `+`, `-`, `*` on unsigned | Wrap modulo 2^N | Same |
| `/`, `%` on signed | Truncate toward zero; `%` has the dividend's sign | Same |
| `&&`, `\|\|` | Evaluate the right side only when needed | Same |
| `?:` | Evaluates one branch, of the arms' common type, promoted: `(k ? a : 0xFFFF) / 10` for a `uint8_t a` divides an `int`, and `k ? 1 : 2.5` is a `double` | Same |
| `==`, `<`, ... , `!`, `&&`, `\|\|` | `bool` | Restriction: C's result is an `int`; the core's `bool` is not converted implicitly, so `(a < b) + 1` is an error |
| An integer condition, `if (n)` | True when nonzero | Same. A bare literal, `while (1)`, and a floating condition, `if (d)`: restriction (`while (true)` works) |
| Operands narrower than `int` (`uint8_t`, `int16_t`, `char`, a bit field narrower than `int`) | Promoted to `int`: for `uint8_t a = 200, b = 56`, `a + b` is 256, and `~a` is -201 | Same |
| Operands of different types, `u8 + u32`, `i64 + i32`, `f == 0.1` for a `float f` | Converted to a common type by C's usual arithmetic conversions: `uint32_t`, `int64_t`, `double` | Same where the conversion keeps the operand's value. Where C would change it, `i32 < u32` (`-1` becomes 4294967295) or `i64 + d`, an error: restriction, which keeps C's surprising signed/unsigned comparisons out. A constant converts as C converts it: `u32 < -1` compares with 4294967295, as C does |
| `-x` on unsigned, `~x` | As C, after promotion | Same |
| An arithmetic result stored (an initializer, an assignment, an argument, `return`) to another type | Converted as C converts it, from `int` to a type narrower than it (`uint8_t c = a + b`), from `double` to `float`, where the value is kept (`int64_t n = i + 1`), and for a constant (`double d = 1 / 2` is 0.0) | Same. Any other, `uint32_t u = i + 1` for an `int32_t i`, an error naming the cast: restriction |
| Any other value stored to another type: a variable, a member, an element, `*p`, a call's result, a cast's (`int32_t r = m;`, `return p->m;`, `g(a[i])`, `int64_t n = f();`) | Converted where the type stored to holds every value of the value's type: an unsigned type to a wider one, a signed type to a wider signed one, an integer to a `float` or `double` that holds it exactly (`uint8_t` or `int16_t` to `float`, `int32_t` or `uint32_t` to `double`), `float` to `double`. A bit field holds the values of its width, so a 3-bit `uint32_t` converts to a `uint16_t`. A constant, `int64_t n = 5u;` or `uint8_t b = (int32_t)300;`, converts as C converts it | Same. Any other, `uint32_t u = i;` for an `int32_t i`, `int32_t n = l;` for an `int64_t l`, `float f = i;`, `float f = d;`, an error naming the cast: restriction. A pointer does not convert, nor does a variable passed by `&` |
| `=`, `+=` and the other compound assignments | Statements | Same. As expressions (`a = b = 0`, `while ((c = f()))`): restriction |
| `x++`, `++x` | An error | Restriction, since `--` cannot be supported (see [Lexical](#lexical)); write `x += 1` |
| `x--`, `--x` | See [Lexical](#lexical) | |
| `&v` | Only as an argument of a call, `f(&x)`, `f((&x))` or `f(&(x))`, also of a call that is another call's argument, `f(&x, g(&y))` | Restriction |
| `*p`, `p->x`, `p[i]` | See [Pointers](#pointers) | |
| `sizeof(T)` | `T`'s C size, a `size_t` | Same. `sizeof x`, `sizeof(expr)`: restriction |
| `(T)x` | See [Conversions](#conversions) | |
| `(struct T){ .x = 1 }`, `{ .x = 1 }` in context | The struct, unnamed members zero | Same |
| Comma operator, unary `+`, `_Generic`, `alignof` | Not accepted | Restriction |
| `==`, `!=` on structs | **Compared member by member** | **Bug**: C rejects comparing structs |
| `f(&x, &x)`, `g(xs, xs)`, `f(&s, &s.x)`, `f(&s, s.v)`, `f(&u.a, &u.b)` for a union `u`: one object reached by two pointer or array arguments | One object | Same where `f` writes through neither. Where it writes through either, an error: restriction, since each is passed as its own value. Elements at two different literal indices, `&xs[0]` and `&xs[1]`, or at one variable plus two different literals, `&xs[i]` and `&xs[i + 1]`, are two objects; at other indexes, `&xs[i]` and `&xs[j]`, they may be one, an error |
| `h(f(&x), g(&x))`: calls in different arguments of one call passed one object, where either writes through it | The calls in an order C leaves open | An error: restriction, since GCC makes them right to left and Clang left to right (see [GCC and Clang](#gcc-and-clang)). Calls in one argument, `h(f(&x) + g(&x), 1)`, are operands, made left to right (see [Choices](#choices)); the same object passed to a call and to a call in its arguments, `f(&x, g(&x))`, is not an error either, since C makes the inner call first |
| `x + f(&x, 1)`, `f(&x, 1) * 1000 + x`, `g(x, f(&x, 1))`, `{ x, f(&x, 1) }`, `f(&s.y, s.x) + f(&s.x, 7)`, `a[x] = f(&x, 1)`, `x += f(&x, 1)`: a variable, or an object overlapping it, read in another operand, argument or initializer value than a call that writes it through a pointer, or in the index or pointer reaching an assignment's target, or as the target of a compound assignment | Read before or after the call, as C leaves open | An error: restriction, since GCC and Clang differ on some of them (see [GCC and Clang](#gcc-and-clang)). Accepted where C fixes the order: `f(&x, x)` (the arguments before the call), `f(&x, g(&x))`, the two sides of `&&` and `\|\|`, the condition of `?:` against its arms, and `x = f(&x, 1)`, whose target is only written. A call that only reads is never an error |
| `c ? f(&x) : 0`, `T a[f(&x)]`, `a[f(&x)] = 1`: a call that writes through a pointer or array, or a static variable, or that passes an address `&x`, even to a callee that only reads, in an arm of `?:`, an array's length or an index of an assignment's target | The call where C makes it | An error: restriction. The core makes such a call before the expression it is in, so only where C makes it once; a condition of an `if` or a loop, the value a `switch` tests and the two sides of `&&` and `\|\|` are accepted, a loop's condition making its calls each time it is tested |

## Conversions

Casts convert. Implicitly, operands convert to their common type and arithmetic results to the
type they are stored to, as [Expressions](#expressions) says, and a literal converts to the type its
context expects. Any other value converts where it is stored to a type that holds every value of
its own, `int32_t r = m;` for a `uint8_t m` or `double d = f;` for a `float f`; where C's conversion
would change some value, `uint32_t u = i;` for an `int32_t i`, it is an error that names the cast, a
restriction.

| C | Core | Status |
|---|---|---|
| Widening an integer | Sign- or zero-extends by the source's signedness | Same |
| Narrowing to an unsigned type | Keeps the low bits | Same |
| Narrowing to a signed type, out of range: `(int8_t)200`, `(int32_t)3000000000u` | Keeps the low bits: -56, -1294967296 | Choice, as GCC and Clang |
| A float to an integer | Truncates toward zero | Same |
| A `float` operand with a `double` one | Widened to `double`: `float f = 0.1f; f == 0.1` is false | Same |
| A float out of the integer's range, or NaN | Saturates, NaN to 0 | Choice: undefined in C |
| `(bool)x` for an integer `x` | `x != 0` | Same. `(bool)d` for a `double` or `float`: restriction |
| `(T *)(uintptr_t)n`, `(uintptr_t)h` | A handle from its identity, and back | Choice: implementation-defined in C, and this is what it does on the targets |
| A struct to and from its raw integer or bytes, `(uint32_t)s`, `(struct Frame)bytes` | **Its bytes, padding cleared** | **Bug**: C rejects casting a struct; it copies the bytes with `memcpy` |

## Statements

| C | Core | Status |
|---|---|---|
| Blocks, declarations in blocks, shadowing in an inner scope | As C | Same |
| A variable declared twice in one scope, or a parameter declared again at the top of the body | **Accepted**: the second hides the first | **Bug**: C rejects both |
| `if`/`else`, `while`, `do ... while`, `for`, `break`, `continue`, `return` | As C: `continue` in a `for` runs the increment, in a `do` tests the condition | Same |
| `for (int i = 0, j = 5; ...; i += 1, j -= 1)` | As C | Same. `for (i = 0; ...)` with an existing `i`: restriction |
| `switch`, `case`, `default` | As C, including several labels on one body and `default` anywhere; `break` leaves the `switch` | Same |
| Falling through to the next case | An error | Restriction |
| `case y:` with a variable, duplicate `case` labels | **Accepted** | **Bug**: C rejects both |
| `case 256:` on a `uint8_t` | Compared in `int`, as C: never matches | Same |
| An expression statement, `f(x);`, `x;` | As C | Same |
| The empty statement `;`, `goto`, labels | Not accepted | Restriction |
| Reaching the end of a non-`void` function | An error | Restriction: undefined in C if the value is used |
| A local read before it is assigned | Zero | Choice: undefined in C |
| `assert(c);`, a function's preconditions | Nothing, as C with `NDEBUG`: the condition is elaborated but not checked. The printer assumes it and checks each call meets it (see [printing-c.md](printing-c.md#preconditions)) | Choice: C without `NDEBUG` aborts where `c` is false, and needs `<assert.h>`. Only as the statements a function begins with, with one condition calling no function: restriction |

## Declarations

| C | Core | Status |
|---|---|---|
| `T f(...) { ... }`, `T f(...);` | A function, a prototype; functions calling each other need one | Same. A prototype called but never defined is an error at the end of the file |
| `static`, `inline`, `static inline` | `private`, `@[inline]` | Same. A public function cannot call a `static` one under Lean's module system: restriction |
| `extern T f(...);`, `extern T f(...) { ... }` | The prototype, the function | Same |
| `inline static`, `extern inline`, `T static`, `_Noreturn`, `const` on a return type | Not accepted | Restriction |
| `T f();` | No parameters | Same as C23 (C17 leaves them unspecified); a call passing arguments is an error |
| A prototype parameter without a name, `T f(uint32_t);` | As C | Same |
| Recursion | A `def` when CStyle proves it ends, else a `partial def` | Same |
| `static T x = v;`, `static T a = 1, b = 2;` at the top level | Module variables, zero without an initializer | Same, for the module's own functions. Static locals: restriction |
| A top-level variable without `static`, `extern T x;`, `static const T x` | An error | Restriction (`const T x = v;` is a constant) |
| `const T X = v;` at the top level | A constant | Same |
| `struct`, `union`, `enum`, `typedef`, `typedef struct { ... } T;` | As C | Same. Anonymous and in-place structs and unions, a struct tag shared with another name: restriction |
| `__attribute__((packed))` | GCC's packed layout | Same |
| Bit fields | Allocated from the lowest bit up; a plain `int` bit field is signed; one narrower than `int` is promoted to `int`, whatever its type | Choice, as GCC and Clang |
| `T a[N] = { 1, 2 }`, `struct T s = { .y = 5 }`, nested initializers | Unnamed elements and members zero | Same. A brace-initialized array member, `{ .v = {1, 2} }`: restriction |
| `char s[2] = "hi";` | No terminating zero, as C allows | Same |
| More initializers than array elements; a string longer than its array plus its zero | **Extra elements dropped** | **Bug**: C rejects both (too many struct initializers is an error already) |
| Array assignment, `a = b` | **Copies** | **Bug**: C rejects assigning arrays |
| `bool b = 5;` | An error | Restriction: C23 converts to `true` |

## Pointers

The design is in [pointers.md](pointers.md) and the README's "Pointers". Memory is Lean's: a `T *`
is a heap object or `NULL`, freed when its last reference goes. In summary:

- **Restrictions.** No pointer arithmetic; pointers compare only with `NULL`, except handles; no
  `free` or `realloc`; `&` only on a call's argument; `T **` only as a parameter; assigning a
  pointer moves it, and using the moved-from variable is an error; two arguments of a call that
  reach one object, `f(&x, &x)` or a `static` variable `g` passed as `&g` to a function that also
  uses `g`, where the function writes through either; a literal `NULL` for a parameter the
  function uses only through `*p` or `p->x`, which takes the object it points to, not a pointer, so
  `NULL` has nothing to pass (a pointer variable holding `NULL`, or a cast `(T *)NULL`, is passed:
  a read gives zero and a write does nothing). A parameter compared with `NULL` stays a pointer, and
  `NULL` passes as in C; for an array parameter, `T a[]` or a subscripted `T *a`, `NULL` is an
  empty array.
- **Same.** `malloc`/`calloc` of a `T` or of `n` of them, `p->x`, `*p`, `p[i]`, `p == NULL`, writes
  through a `T *p` or `T a[]` parameter seen by the caller, out-parameters `T **out`.
- **Choices.** `malloc` returns zeroed memory (reading uninitialized memory is undefined in C) and
  never `NULL` (allocation failure aborts). A handle is an integer identity with `NULL` as 0.
- **Choices** where C is undefined: a read through `NULL` gives zero and a write does nothing.
- **Known differences**, bugs listed below: a `const T *` view is a snapshot, so a write to the
  object after the view was taken is not seen through it.

## Choices

Implementation-defined in C:

| C leaves | The core |
|---|---|
| Sizes of `char`, `short`, `int`, `long`, `long long`, pointers | 8, 16, 32, 64, 64, 64 bits (LP64) |
| Signedness of `char` and of a plain `int` bit field | Signed |
| An out-of-range conversion to a signed type | Keeps the low bits |
| `>>` of a negative value | Arithmetic: `-8 >> 1` is -4 |
| An enum's underlying type, and so the signedness of a bit field of enum type | `unsigned int` when no enumerator is negative, `int` otherwise, as GCC and Clang |
| Struct layout and bit-field allocation | System V, as Clang and GCC |
| Variable-length arrays | Not supported (optional in C11 and later); `T a[n]` with a variable `n` is an error |
| A character constant outside one byte, `'é'` | An error, as Clang |
| Reading a union member other than the one last written | Reinterprets the bytes (C's type punning) |
| Integer to pointer, `(T *)(uintptr_t)n` | A handle with identity `n` |
| NaN payloads | Every NaN is the canonical one |

Undefined in C, defined here. Each is cheap to reason about, and is what a C engineer would expect
from wrapping hardware:

| C leaves undefined | The core |
|---|---|
| Signed overflow, `INT_MIN / -1` | Wraps |
| Division by zero | 0 |
| Remainder by zero | The dividend: `5 % 0` is 5 |
| A shift by a negative amount, or by the promoted operand's width or more | Taken modulo the width: `1 << 40` is `1 << 8` |
| A float to an integer out of range, or NaN | Saturates; NaN is 0 |
| Reading a local before assigning it | 0 |
| Reading through `NULL` | 0; a write does nothing |

Code that relies on one of the integer meanings can say so with a function of
[CStyle/Checked.lean](../CStyle/Checked.lean), `import CStyle.Checked`, whose C is defined
everywhere in ISO C, so that the printed C is the call rather than a test the printer adds or
`-fwrapv`. Each is proved to be the core's operator, and its printed C free of undefined behaviour
under ISO C:

| Function, for `T` of `u32`, `u64`, `i32`, `i64` | The core's | Its C |
|---|---|---|
| `div_or_zero_T(a, b)` | `a / b` | `b == 0 ? 0 : a / b`; signed, `-1` divides by wrapping negation |
| `rem_or_dividend_T(a, b)` | `a % b` | `b == 0 ? a : a % b`; signed, `-1` gives 0 |
| `shl_mod_T(a, n)`, unsigned; `shr_mod_T(a, n)` | `a << n`, `a >> n` | `a << (n & 31)`, `& 63` for 64 bits |
| `wrap_add_T`, `wrap_sub_T`, `wrap_mul_T`, `wrap_neg_T`, `wrap_shl_T`, signed | `a + b`, `a - b`, `a * b`, `-a`, `a << n` | `(int32_t)((uint32_t)a + (uint32_t)b)`, keeping the low bits as above |

Unspecified in C, fixed here:

| C leaves unspecified | The core |
|---|---|
| The order of a call's arguments | Every argument is computed before the call, so `f(&x, x)` passes `x`'s value before `f` writes it, as in C. An argument reading what a call in another argument writes, `f(x, g(&x))`, is an error (see [Expressions](#expressions)) |
| The order of calls in the operands of an operator, or in the values of a brace initializer, that write what another reads: `next(&s) * 1000 + next(&s)`, `{ next(&s), next(&s) }` | Left to right, as GCC and Clang make them |

### Undecided: indexes out of bounds

Today an array read out of bounds logs a panic and gives 0, a write out of bounds does nothing, and
a negative signed index reads index 0. C leaves all of them undefined. Whether the core keeps this,
traps, or requires a proof that the index is in bounds is not decided; until it is, this is the
behaviour, recorded here rather than relied on.

Implementations need not rely on these meanings: under `printed.strict`, `c_source%` refuses a
function wherever its printed C would test an index, a divisor or a shift count, keep a `strnlen`
bound to the array, or give a variable its zero, naming what C needs there
([printing-c.md](printing-c.md#strict-printing)). `strlen(a)` of an array stays read at most to
the array's end, as the core reads it (see the same section).

## GCC and Clang

Every implementation-defined or undefined case the core gives a result for, and the orders of calls
C leaves unspecified, with what GCC 14.2 and Clang 19.1 give on x86-64 Linux at `-O0` and `-O2`. The
programs are in [compilers/](compilers/README.md), which also says how to run them again. Inputs are
read from `volatile` variables, so the compilers compute at run time; "folded" is the same
expression on constants. ARM64 columns come from Clang compiling for `aarch64-linux-gnu` and
`arm64-apple-macos` without running anything, so they cover only what is fixed at compile time;
ARM64 run-time rows cite the architecture's documented instruction behaviour and are marked not run.

For undefined behaviour the answers are what was **observed**, not what either compiler promises:
another program, another version or another optimization level may give another answer.

**⚠** marks a row where GCC and Clang disagree, where one compiler's answer changes with the
optimization level or with folding, or where x86-64 and ARM64 differ.

### Implementation-defined

| Case | GCC | Clang | ARM64 | Core |
|---|---|---|---|---|
| Sizes of `char`, `short`, `int`, `long`, `long long`, pointers, `size_t` | 1, 2, 4, 8, 8, 8, 8 | Same | Same (Linux and macOS) | Same |
| ⚠ `char` signedness, `(char)200` | Signed: -56 | Signed: -56 | Unsigned on Linux (200); signed on macOS | Signed. Follows x86-64 and Apple ARM64. On ARM64 Linux, C code reading a `char` gets another value than the core; the generated header says `int8_t`, so a shared struct, an export's argument and its result are not affected |
| ⚠ `'\xff'` | -1 | -1 | 255 on Linux, -1 on macOS | -1, whatever the target, as `char` is signed |
| `(int8_t)200`, `(int32_t)3000000000u` | -56, -1294967296 | Same | Two's complement on both | Same |
| `-8 >> 1` | -4 | -4 | Arithmetic on both | Same |
| Enum underlying type: `enum E { A, B }; enum E e = -1; e < 0` | `unsigned int`: false | `unsigned int`: false | `unsigned int` on both | Same. An enum with a negative enumerator is `int` everywhere |
| A bit field of enum type, `enum E k : 2` set to 3, for `enum E { A, B }` and for `enum F { N = -1, Z }` | 3, -1 | 3, -1 | Not run | Same |
| Plain `int` bit field, `int x : 3` set to 7 | Signed: -1 | -1 | Signed on both | Same |
| Bit-field layout: `{ uint8_t a : 6; uint8_t b : 4; }`, `{ uint8_t a : 4; uint16_t b : 12; }`, `{ int x : 3; }` | 2, 2, 4 bytes | Same | Same on both | Same |
| `__attribute__((packed))` after `struct`, after the closing brace, after a typedef's closing brace | Packed: 5 bytes for `{ char c; int32_t i; }` | Same | Same on both | Same |
| `__attribute__((packed))` after a typedef's name | Ignored (8 bytes) | Ignored | Ignored on both | An error, rather than silently not packing |
| Packed bit fields `{ uint8_t a : 6; uint8_t b : 4; }` | 2 bytes | Same | Same on both | Same |
| A bit field of another type than `int`, narrower than `int`: `uint64_t a : 3`, the type of `a - 1` | `int` | `int` | `int` on both | Same: `a - 1 < 0` is true for `a` 0 |
| ⚠ `'é'` (UTF-8 source) | 50089, with a warning | **Rejected**: character too large | Not run | Rejected. Follows Clang: an error is the answer that fits the subset rule |
| `'ab'` | 24930, with a warning | 24930 | Same on both | Rejected (a restriction) |
| Reading another union member: `float` 1.0 read as `uint32_t` | 1065353216 | Same | Same on both | Same |
| `(int *)(uintptr_t)42`, and back | 42 | 42 | Not run | A handle with identity 42 |
| A NaN's payload through a copy and through `d + 0.0` | Kept by both | Kept by both | Not run; ARM64 keeps payloads unless the default-NaN mode is on, which Linux and macOS leave off | Every NaN is the canonical one. **Both compilers agree and the core differs**: Lean's model of floats has one NaN, and the runtime canonicalizes a NaN converted to or from its bits |

### Undefined, observed

| Case | GCC `-O0` | GCC `-O2` | Clang `-O0` | Clang `-O2` | ARM64 (not run) | Core |
|---|---|---|---|---|---|---|
| ⚠ `INT_MAX + 1`, returned as `long long` | -2147483648 | -2147483648 | -2147483648 | 2147483648: computed in 64 bits, assuming no overflow | Wraps in hardware | Wraps: -2147483648 |
| ⚠ `x + 1 > x` for `x = INT_MAX` | true (folded even at `-O0`) | true | false | true | | false: wraps |
| `INT_MIN / -1`, `INT_MIN % -1` | Trap (SIGFPE) | Trap | Trap | Trap | `sdiv` gives `INT_MIN`; the remainder is 0 | `INT_MIN` and 0, as ARM64 |
| ⚠ `1 / 0` at run time, signed and unsigned | Trap (SIGFPE) | Trap | Trap | Trap | `sdiv`, `udiv` give 0 | 0, as ARM64 |
| ⚠ `1 / 0` folded | Trap | Illegal instruction (`ud2`) | Trap | 0 | | 0 |
| ⚠ `5 % 0` at run time, signed and unsigned | Trap (SIGFPE) | Trap | Trap | Trap | `sdiv`, `udiv` give 0, and `msub` gives 5 - 0 × 0 = 5 | 5, as ARM64 |
| ⚠ `1u << 32`, `1u << 33`, `1u << -1` at run time | 1, 2, 2147483648 | 1, 2, 2147483648 | 1, 2, 2147483648 | 4294967296, 8589934592, -9223372036854775808: computed in 64 bits | `lsl` takes the count modulo the width: 1, 2, 2147483648 | 1, 2, 2147483648: modulo the width, as both machines |
| `1ull << 64` at run time | 1 | 1 | 1 | 1 | 1 | 1 |
| ⚠ `1u << 32` folded | 0 | 0 | Whatever the register held | 0 | | 1 |
| `(int32_t)1e20`, `(int32_t)-1e20`, `(int32_t)NaN` at run time | `INT_MIN` for all three | Same | Same | Same | Saturates: `INT_MAX`, `INT_MIN`, 0 | Saturates, NaN 0, as ARM64 |
| ⚠ `(int32_t)1e20` folded | 2147483647 | 2147483647 | Whatever the register held | 0 | | 2147483647 |
| `(uint32_t)-1.0` | 4294967295 | 4294967295 | 4294967295 | 4294967295 | Saturates: 0 | 0, as ARM64. **Both compilers agree on x86-64 and the core differs** |
| ⚠ `(uint64_t)1e20` | 0 | 0 | 9223372036854775808 | 9223372036854775808 | Saturates: 18446744073709551615 | 18446744073709551615, as ARM64 |
| ⚠ A local read before it is assigned | 0 | 7 (the value of the branch that assigns it) | 0 | 7 | | 0 |
| Reading through `NULL` | Crash (SIGSEGV) | Crash | Crash | Crash | Crash | 0, and a write does nothing. **Both compilers agree and the core differs**: Lean has no address to fault on; the core's model of `NULL` is the absence of an object |

Where the two compilers, or the two machines, disagree, the core follows ARM64's hardware: wrapping
arithmetic, division by zero giving 0 and remainder by zero the dividend, shifts modulo the width,
and saturating float conversions. Each makes the operation a total function that proofs can reason
about, which is why it was chosen. Wrapping and shifts are also what x86-64 does at run time.
Division and remainder by zero and float conversions are not: an x86-64 build traps or gives
`INT_MIN` where the core gives a result or saturates.

### Unspecified, observed

C leaves the order open, and any order conforms. `next(&s)` sets `s` to `s * 5 + 1` and returns
it, from `s` 1; `pair(a, b)` is `a * 1000 + b`; `add(&x, n)` adds `n` to `x` and returns it, from
`x` 1, and from `s.x` and `s.y` 1.

| Case | GCC `-O0` | GCC `-O2` | Clang `-O0` | Clang `-O2` | Core |
|---|---|---|---|---|---|
| `next(&s) * 1000 + next(&s)` | 6031: left to right | 6031 | 6031 | 6031 | 6031 |
| `next(&s) < next(&s)` | 1: left to right | 1 | 1 | 1 | 1 |
| `{ next(&s), next(&s) }`, as `a * 1000 + b` | 6031: left to right | 6031 | 6031 | 6031 | 6031 |
| ⚠ `pair(next(&s), next(&s))` | 31006: right to left | 31006 | 6031: left to right | 6031 | An error |
| ⚠ `x + add(&x, 1)` | 4: the call first | 4 | 3: the read first | 3 | An error |
| ⚠ `x < add(&x, 1)` | 0: the call first | 0 | 1: the read first | 1 | An error |
| `x * 1000 + add(&x, 1)` | 1002: the read first | 1002 | 1002 | 1002 | An error |
| `add(&x, 1) * 1000 + x` | 2002: the call first | 2002 | 2002 | 2002 | An error |
| ⚠ `x = x + add(&x, 1)` | 4: the call first | 4 | 3: the read first | 3 | An error |
| `x += add(&x, 1)` | 4: the call first | 4 | 4 | 4 | An error |
| ⚠ `pair(x, add(&x, 1))` | 2002: the call first | 2002 | 1002: the read first | 1002 | An error |
| `{ x, add(&x, 1) }`, as `a * 1000 + b` | 1002: the read first | 1002 | 1002 | 1002 | An error |
| ⚠ `a[x] = add(&x, 1)` | `a[1]`: the read first | `a[1]` | `a[2]`: the call first | `a[2]` | An error |
| `add(&s.y, s.x) * 1000 + add(&s.x, 7)` | 2008: left to right | 2008 | 2008 | 2008 | An error |

## Known differences

Accepted with a meaning C does not give it, or accepted where C rejects it. Each is a bug, being
fixed separately; `Conformance.lean` gains a test as each is fixed.

| Code | Core | C |
|---|---|---|
| `return 010;` | 10 | 8: octal |
| `const struct P *v = p; p->x = 5;` then `v->x` | The old value: the view is a snapshot | 5 |
| `struct P p, q; p == q` | Compares members | Error |
| `int a[2], b[2]; a = b;` | Copies | Error |
| `uint32_t a[2] = {1, 2, 3};`, `char s[1] = "hi";` | Extra elements dropped | Error |
| `case y:` with a variable `y`; `case 1:` twice | Accepted | Error |
| `struct H h; (uint32_t)h` | `h`'s bytes as an integer | Error: a struct cannot be cast |
| `int32_t x = 1; int32_t x = 2;` in one scope; a parameter declared again in the body | Accepted | Error |

## Not in the core

Model parameters, `export`, `implements`, `refines`, `#property`, `#header` and the rest of the API
pattern need `open CStyle.Ext.Api`; `lean struct`, `lean union` and `c!(...)` need `open CStyle.Ext.Lean`.
Without them, their forms are errors naming the `open`, and their words are names.

An incomplete struct is as in C ([Types](#types)): it has no value, only pointers to it. The struct of a `#header` can be held, passed and returned by value, which C
rejects. That is an extension, and only for such a struct: a rule needs a copy of a state to compare it
with the state after a call.
