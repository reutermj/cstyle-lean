# Implementations as C without Lean

`implements` gives an export the code C runs. There are two ways to run it:

- `c_glue%` (Bazel: `cstyle_c_impl`) calls the code Lean compiles. It supports everything that
  crosses between C and Lean, and the program links Lean's runtime.
- `c_source%` (Bazel: `cstyle_api`'s C library) prints the implementation, and the functions it
  calls, as ordinary C. It needs no runtime and no `lean.h`, and libc only where a target has one,
  so it builds in a program, on a processor without libc, and in a kernel module. It supports less,
  and refuses the rest by name.

The spec, the implementation and the proofs are the same for both.

```lean
open CStyle.Ext.Api

#eval IO.print (c_source% Net.Implementation)            -- a whole module's implementations
#eval IO.print (c_source% Net.Implementation "net.h")    -- including the API's header
#eval IO.print (c_source% Net.Spec, Net.Implementation)  -- several modules, such as an API's
#eval IO.print (c_source% [ring_take])                   -- one function
```

In Bazel, `cstyle_api` ([writing an API](writing-an-api.md#bazel)) prints the implementation of
an API, from all its modules, as the C file of its `cc_library`:

```starlark
cstyle_api(
    name = "claim_api",
    spec = "Claim.lean",
)
```

`claim_api` is the `cc_library` of the header and `claim_api.c`, built for the C environment of
the target platform ([below](#targets)); `claim_api_symbol_test` checks that the file needs nothing
that environment lacks, `claim_api_freestanding_test` the same for a freestanding environment
whatever the platform, `claim_api_ilp32_test` that a 32-bit build fails ([below](#targets)), and
`claim_api_difftest` compares it with the code Lean compiles
([below](#why-the-c-does-what-the-implementation-does)). The file includes the API's header, so the
types and prototypes are those C callers see. `cstyle_c_source` in [defs.bzl](../defs.bzl) does the
same for a module that is not an API's.

For example, `uint32_t slot = count % SLOTS; owner[slot] = who; count += 1;` prints as

```c
	uint32_t slot = count % SLOTS;
	owner[slot] = who;
	count += 1u;
```

## What is made explicit

The core defines what C leaves undefined, so the printed C says it:

| Core | Printed C |
|---|---|
| An index out of bounds reads 0 and writes nothing; a negative one is 0 | `i < 8u ? a[i] : 0u`, `if (i < 8u) { a[i] = v; }`, also inside a path: `d < 2u && i < 4u ? h.devices[d].cores[i].claimed : false`; for an array parameter, `(uint64_t)i < (uint64_t)a_len ? a[i] : 0u` |
| Division by zero is 0, with the dividend as remainder; `INT_MIN / -1` wraps | `b == 0u ? 0u : a / b` |
| A shift count is taken modulo the width | `a << (n & 31u)` |
| A variable without an initializer is 0 | `uint32_t x = 0u;`, `struct pair p = {0};` |
| A union's bytes outside the member written keep their value, and start at 0 | `union shape s = {};` and then a store per member its initializer gives (see below) |
| Calls in an expression are made left to right | A statement each, before it |
| A call on the right of `&&` or `\|\|` is made only where the left side does not decide | `bool cond = a; if (cond) { cond = f(&x); }`, and `cond` in the expression |
| A `for`'s steps are made after each iteration, also one ended by `continue` | Steps calling a function, or writing an element that may be out of bounds, at the end of the body and before each `continue` |

A test that cannot fail is left out: the printer follows constants, masks, remainders, loop bounds
and the conditions of `if` and `while`. In a loop, a variable the loop writes keeps the bound it has
before the loop on each side it never passes where the loop goes back to its top, as a counter that
only moves down keeps its upper bound. An index below `strlen(a)` or `strnlen(a, n)` is below the
length of an array parameter `a`. Where a test is left that you know is not needed, usually a bound
kept in another variable, test the index against the array's length once, and return early.

Signed overflow wraps, which needs `-fwrapv`. The kernel's `-fno-strict-overflow` implies it, and
the `cc_library` of `cstyle_api` passes it.

Code can instead call a function of [CStyle/Checked.lean](../CStyle/Checked.lean) for the meaning it
relies on, `div_or_zero_i32(a, b)` or `wrap_add_i32(a, b)` ([choices](core.md#choices)), which is
printed as written: its body is the test, and computes signed results in unsigned arithmetic, so it
needs neither a test from the printer nor `-fwrapv`.

### Strict printing

`c_source_info%` lists each test and value of the table's first four rows the printer adds, and
each bound of `strnlen` it reduces to the array's length ([What it supports](#what-it-supports)),
as `guards`: the function, the construct, the kind (`index`, `divisor`, `division overflow`,
`shift count`, `strnlen bound`, `uninitialized`) and what C needs there, such as `i < 8u`. The
bench's printed kernels have theirs counted in [bench/printing.md](../bench/printing.md).

With `set_option printed.strict true` where a function is declared, `c_source%` adds none of them:
each is an error naming what C needs, and the printed C is the source's.

```
cannot print `elem` as C: `table [ i ]`: needs `i < 8u`, which the printer cannot show: test it
first
```

The source shows it with a test the printer follows (`i < 8 ? table[i] : 0`, `table[i & 7]`), with
an `assert` its callers meet ([Preconditions](#preconditions)), for a static variable with the
invariant of the module's refinements ([The refinement's invariant](#the-refinements-invariant)),
with a function of [CStyle/Checked.lean](../CStyle/Checked.lean), or with an initializer. An index
into an array parameter needs a constant, a mask or a `strnlen` bound, since the source cannot name
the array's length. `CStyle/Checked.lean` is printed strict, and
[CStyleTest/PrintedStrict.lean](../CStyleTest/PrintedStrict.lean) has each error and each way out.
Two meanings of the core stay under strict printing. Signed overflow wraps: the printed C still
relies on `-fwrapv` (`prove_printed` reports a function whose proof needs it). And `strlen(a)` is
printed reading at most the array, where C's reads on to a zero: the printer knows nothing of an
array's elements, so the source could never show the zero, and the printed C is defined either way.

A union's bytes outside the member stored keep their value, which ISO C does not promise: after any
store to a member, C11 (6.2.6.1p7) leaves the bytes of other members that lie outside it
unspecified. GCC and Clang keep them, and the kernel relies on that too; the printed C relies on it
in the same way it relies on `-fwrapv`. With `union word { uint8_t low; uint32_t all; } w = {};`,
`w.all = 0x01020304; w.low = 9;` leaves `w.all` 0x01020309 in the core and with GCC and Clang. The
differential test of `CStyleTest/Printed.lean` checks it (`shapes`, `punned`), and so does
`fuzz.py --printed`.

A string initializes an array of `int8_t` or `uint8_t` in the printed C, which is valid C only for
an array of a character type. ISO C allows `int8_t` and `uint8_t` to be other integer types; the
printed C relies on their being `signed char` and `unsigned char`, as they are with GCC, Clang and
the kernel (`s8`, `u8`).

## Preconditions

A function C code does not call, one printed `static`, may begin with `assert`s: its
preconditions. The printer assumes them in the function, so a test they make needless is left out,
and checks each call against them, by what it knows where the call is made, as it knows indexes.
A call it cannot show meets them is refused, naming the precondition:

```lean
uint32_t owner_of(uint32_t slot) {
  assert(slot < 64);
  return owner[slot];
}

uint32_t owners_at(uint32_t i) { return owner_of(i % 64); }
```

prints `owner_of` without a test of `slot`, and the precondition as a comment:

```c
static uint32_t owner_of(uint32_t slot)
{
	// Every call ensures slot < 64u.
	return owner[slot];
}
```

and a call `owner_of(i)` with nothing known of `i` is refused, naming `slot < 64u` and what it is
at the call, `i < 64u`. A precondition reads constants and parameters that are numbers or `bool`,
and calls nothing. An implementation, or a function `c_source% [f]` names, cannot have one: nothing
checks the C code that calls it. In Lean, and so in the proofs, `assert` does nothing, as C's does
with `NDEBUG`: the printed C does what the Lean function does on every call it makes, the calls the
printer checked. So `prove_printed`, which states its theorem for every argument, does not prove a
function with a precondition.

The printer shows a call meets a precondition from the intervals it knows the variables to be in
and from an expression being equal to itself, not from relations between variables: `i < j` needs
`i`'s greatest value below `j`'s least.

## The refinement's invariant

Where C calls an implementation, the invariant of its module's refinements holds
([writing-an-api.md](writing-an-api.md#4-fast-implementation)): `refines
initially` proves it of the static variables' initial values, each export's `refines` proves it
kept, and nothing but those exports writes the static variables. Once all of them are proved with
Lean's standard axioms, the printer assumes, where each implementation begins, the invariant's
conjuncts that read only the module's scalar static variables and constants, as it assumes a
precondition, and leaves out the tests they make needless. In the worked example,
`num_devices <= 2` bounds the device index, so `next_core[d]` is printed without a test of `d`:

```c
nh_status nh_claim_core(nh_device *device, nh_core **out)
{
	// Every export keeps num_devices <= 2u, as its refinement proves.
	uintptr_t id = (uintptr_t)device;
	...
```

A conjunct about an element, `num_cores[0] <= 4`, is not one the printer's intervals hold, and is
left out. The refinements are found where `c_source%` runs: in a module that does not import them,
or before they are proved, the printer assumes nothing. Nor does it for an implementation that a
function of its module calls, which may call it where the invariant does not hold, nor for any of
a module's implementations when the file exports another of its functions, as `c_source% [f, g]`
exports the functions it names: C may call that one, and it keeps nothing. `c_source_info%` lists
what each function assumes as its `holds`, and `prove_printed`, which states its theorem for every
value of the static variables, does not prove a function that assumes it. The differential test
makes its calls from the initial state, so the invariant holds at each.
[CStyleTest/PrintedInvariant.lean](../CStyleTest/PrintedInvariant.lean) shows each case.

## Targets

The same file builds for three targets, or C environments. Libc is allowed where there is one and
never assumed: what the file includes and calls is what each target has, and nothing stands in for a
header a target lacks.

| Target | Headers | Functions it may need |
|---|---|---|
| hosted, a program in user mode | the compiler's `<stdbool.h>`, `<stddef.h>` and `<stdint.h>`, and libc's `<sys/types.h>` for `ssize_t` | libc's, where calling them keeps the core's meaning |
| freestanding, such as a processor without an operating system | the compiler's own `<stdbool.h>`, `<stddef.h>` and `<stdint.h>` | `memcpy`, `memmove`, `memset` and `memcmp` |
| kernel, a Linux module | the kernel's `<linux/types.h>`, under `__KERNEL__` | what the kernel exports |

Each is 64-bit: the targets of the core, x86-64 and ARM64, are LP64, and the printer relies on
it. It prints sizes and lengths as `size_t` constants with `ul`, and leaves `long` and pointers 64
bits wide, as the core has them. A 32-bit target would compile the same file to something else, so
the file and the API header of `c_header%` assert LP64 after their includes, and a 32-bit build
stops there:

```c
_Static_assert(sizeof(long) == 8 && sizeof(size_t) == 8 && sizeof(void *) == 8,
  "CStyle's C is for LP64 targets: long, size_t and pointers of 64 bits");
```

`<name>_ilp32_test` compiles each printed file for 32-bit x86 and checks that it fails on this.
Printing for a 32-bit target is not supported.

On every target the file also needs the `extern`s its implementations call, which it declares and
does not define: the program or module defines them.

- **Hosted** builds with the toolchain's usual command line, `-fwrapv` added.
- **Freestanding** builds with `-ffreestanding`. GCC and Clang require `memcpy`, `memmove`,
  `memset` and `memcmp` of a freestanding environment, and call them, for a large struct copied or
  zeroed among others: a program without libc defines them. `ssize_t` is POSIX's, in
  `<sys/types.h>`, which a freestanding target does not have, so a file or header using it stops
  with an `#error` there.
- **Kernel**: the file and the API header of `c_header%` include `<linux/types.h>` under
  `__KERNEL__`, which declares the same types. The kernel's own build compiles them, against its
  headers, with the directory holding the header at its path (`Net/Claim.h`) on the include path;
  [examples/kernel_module](../examples/kernel_module) is a module built with DKMS from the worked
  example, with the two files checked in.

In Bazel, the target platform says which environment the `cc_library` is built for: freestanding
when it has the constraint `//environment:freestanding`, or `@platforms//os:none`, and hosted
otherwise. `//environment:host_freestanding` is this machine without libc:
`bazel build --platforms=//environment:host_freestanding //net:claim_api`.

`<name>_symbol_test` checks the file for the environment of the platform it is built for
(`cstyle_symbol_test` in [checks/defs.bzl](../checks/defs.bzl)), and `<name>_freestanding_test` for
a freestanding one whatever the platform, so that a hosted build checks both. The file is compiled
by the registered C compiler with `-fwrapv -O2 -Wall -Wextra -Werror`: hosted by the toolchain's
command line, freestanding with `-ffreestanding -nostdlibinc`, which keeps Clang's own headers and
drops the system's, so that a libc header is not found. The object's undefined symbols must then be
the platform functions the file calls, which `c_source_info%` lists, and those the target allows, as
in the table. A `lean_` function fails on every target, even declared. Fixtures in
[checks/testdata](../checks/testdata) make each part of the check fail, and check that a
freestanding build refuses `<stdio.h>` and `ssize_t`. Nothing in the build compiles the kernel's
files yet: that needs a kernel's build.

`c_source_info% M` is what `c_source% M` prints, as JSON: the functions the file defines and the
platform functions it calls, or the first construct the printer refuses, with the function it is in
and why; and the same for each function printed alone. Nothing downstream parses the C.

## What it supports

Integers, `bool`, enums, handles, and structs and unions with C's layout, bit fields included;
local, parameter and static variables; arrays of these with a fixed length; array parameters
(below); pointer parameters to a scalar or a struct; members, elements and `p->m` at any depth,
such as `h.devices[d].cores[i].claimed`; passing the address of a variable, a member or an element
whose index is known to be in bounds; designated and positional initializers and `(T){ ... }`; a
string initializing an array of `int8_t` or `uint8_t` (below); all
statements of the core; calls of other functions, implementations and `extern`s; functions
calling themselves or each other, with a prototype for one printed after a function calling it;
constants, as macros, which a file including the API's header leaves to the header where it
declares them.

`char` is signed in the core, and unsigned in the kernel and on ARM64 Linux, so a function printed
as C spells it `int8_t`, as the core has it, and so do the declarations of structs and typedefs,
in the file and in the API's header. A function C code calls cannot take or return one, since C
would pass its own `char`; a `static` function can, only the printed C calling it. The test of the
printed C compiles it with `-funsigned-char`, so that it would fail if the C relied on `char`.

`strlen(a)` and `strnlen(a, n)` count at most the elements of the array `a`, where C's functions
would read on past its end to find a zero. They are printed as a call of a function the file
defines for the array's element type, which reads no more elements than it is given, and so needs
no libc: `strlen(s)` for an array parameter `char s[]` is `cstyle_strnlen_int8(s, s_len)`, and
`strnlen(s, n)` for `char s[8]` is `cstyle_strnlen_int8(s, n < 8ul ? n : 8ul)`, or
`cstyle_strnlen_int8(s, n)` where `n` is known to be at most 8.

A bit field's type in C is the compiler's choice: one narrower than `int` promotes to `int`, as in
the core, and under GCC a wider one has a type of its own width, in which `+` and `<<` wrap there.
So a bit field is read cast to the type the core gives it, `(int32_t)s.mode` or `(uint64_t)s.addr`.
A store keeps the value's low bits, as GCC and Clang convert to a bit field, signed or not. But GCC
warns, an error under `-Werror`, where it folds the value to a constant the field does not hold,
even through a variable's `x & 0u`. So a constant stored to one is printed as the value it keeps,
and a value not known to fit is reduced to the field's width first: `(x + 9u) & 0x7`, or for a
signed field the low bits sign extended, `((x & 0xf) ^ 0x8) - 0x8`. A bit field has no address,
so it cannot be passed by `&`.

The core has zeros where C leaves a struct's padding unspecified, and where it leaves unspecified the
bytes of a union outside the member a designated initializer gives. So:

- A local holding a union, or an array of them, is declared with `{}`, which zeroes all of it,
  and its initializer is printed as a store per member of each element. That the stores keep the
  other bytes zero relies on GCC and Clang, as above.
- A value holding a union is not given by its members anywhere else, except a static variable's.
  There ISO C zeroes the bytes outside the member given only for a variable with no initializer,
  and Clang leaves them `undef`, even for `{}` when the first member is the shorter one (GCC zeroes
  them). So each union in a static's initializer is given through a member that holds all its
  bytes, with the values the core gives them: `{ .lo = 5 }` of a `union { uint8_t lo; uint32_t
  w; }` is printed `{ .w = 5u }`. A static whose union has an array as its only such member is
  refused, since its initializer cannot give an array member, and so is a function using it.
- A union where one member's padding lies under another member's value is refused: a store of the
  first would leave unspecified what the second reads.

An array parameter, `T a[]` or a `T *a` the function subscripts (which the core takes as an array),
has the array's length in the core, which C does not pass. It is printed as a pointer to the first
element and a `size_t` parameter after it, `a_len` (`a_len_1` if that name is taken), and each index
is tested against that:

```c
static void bump(uint32_t *a, size_t a_len, uint32_t len, uint32_t k)
```

Each call passes the array and its length: `bump(a, 128ul, 128u, k)` for `uint32_t a[128]`,
`bump(s.v, 4ul, ...)` for a member, `bump(b, b_len, ...)` for an array parameter of the caller. A
function taking an array is printed `static`, so only the printed C calls it, and the length it is
passed is always the array's own. A function C code calls cannot take one: an implementation's
parameters cannot be arrays, and `c_source% [f]` refuses an `f` with an array parameter.
`NULL` passed for an array parameter, which the core makes an empty array, is refused.

A string initializing an array, `char s[] = "abc";` or `uint8_t s[8] = "abc";`, is printed as a
string literal, which C pads with zeros to the array's length as the core does; `char` is printed
`int8_t`, as everywhere. A byte outside printable ASCII is an octal escape, `\377`, but for `\n`
and `\t`, and `?` is `\?`, so that no `??=` reads as a trigraph. Where the array has no room for
the zero, the string's bytes are given as elements, `{97, 98, 99}`, since GCC warns of a string
that does not end in one.
A string longer than the array is refused: the core keeps the bytes that fit, and C refuses it.

Not yet: strings other than an array's initializer, floating point, and `extern`s taking or
returning a struct. A call that writes something or passes an address `&x` in an arm of `?:`, in an
array's length or in an index of an assignment's target, the elaborator refuses (see
[below](#what-the-elaborator-checks)). In a
loop's condition such calls are made each time it is tested, as statements before a test that breaks
out of the loop: in a `while` or `for`, at the top of the body, which in a `for` comes after the
steps; in a `do`-`while`, at the end of the body, or, where a `continue` jumps to the test, at the
top of each iteration but the first, behind a flag.

`malloc` is never printed: the core's allocation never fails, and it has no `free`. A large struct
copied or zeroed may compile to a call of `memcpy` or `memset`, which a kernel module has, and which
a program without libc must define ([targets](#targets)).

[bench/printing.md](../bench/printing.md) measures this on the benchmark kernels, programs of up to
150 lines: which print, each compared with the code Lean compiles, and the first construct the
printer refuses in each of the others, counted by reason. Floating point is refused by design, the
rest is what to support next.

A constant expression that divides a type's least value by -1, in a static variable's initializer
or a `case` label, is refused as not a constant: C traps on it even with `-fwrapv`.

## What the elaborator checks

The printer translates only functions that elaborated, so it leaves what the elaborator checks to
the elaborator, and does not check it again. For each of these,
[CStyleTest/PrintedChecks.lean](../CStyleTest/PrintedChecks.lean) has a function the elaborator
rejects:

| Checked | Rejected |
|---|---|
| Operand types: arithmetic, `-` and `~` on a pointer, a struct or a `bool`; a `bool` compared with a number; a struct as a condition, a struct or a `bool` as an index; a cast of a struct; `?:` arms of different types | `b + x`, `if (p)`, `(uint32_t)p` |
| Declarations and stores: a value of another type, braces for a scalar, a designator in an array's initializer, more values than members; a pointer to a pointer but as a parameter | `struct pt p = 3;`, `uint32_t x = {1};` |
| Names: unknown types, a member of a scalar or an array (Lean's dot notation), an assignment to a `const` or to what is not an object | `nosuch_t x;`, `x.toUInt64`, `(x + 1) = 2;` |
| Arguments: how many, and their types: where an array is taken, one of another element type, or a `const` one where the parameter is not; where a pointer is taken, no pointer, or the address of another type or of an array | `take(a)` for a `uint16_t a[2]` |
| A call that writes something in an arm of `?:` | `c ? bump() : 0` |
| A read beside a call of what the call writes: through `&x`, a pointer or an array it is passed, a member's array included, in another member of a union, or as a static variable; also in an index of where the call's result is stored | `s + bump()`, `a[j] = inc(&j);` |
| Pointer arguments that overlap, where the function writes through one | `add_to(&x, &x)` |
| A precondition: an `assert` after a function's first other statement, one without exactly one condition, or one calling a function | `x += 1; assert(x < 8);`, `assert(bump() < 8);` |

The last three matter to the printed C itself. It makes a call that writes something before the
statement it is in, where the core makes it in turn, left to right: so the call must not be where it
may not be made, and nothing else the statement reads may be what the call writes. And it passes
pointers where the core copies the values in and out, which differs where pointer arguments
overlap. One case is left to the printer, which refuses it: a call beside it of a function that
reads what it writes, as in `peek() + bump()`, where `peek` reads the static variable that `bump`
writes and the core calls `peek` first.

## What C callers must do

The proofs are about calls made one at a time, with each pointer argument its own object:

- Serialize the calls, with a lock around them if need be.
- Do not pass the same address, or a static variable's, for two pointer arguments.
- Do not pass `NULL` for a pointer the function reads or writes through.
- Bound the depth of recursion where the stack is small, as in a kernel (8 or 16 KiB).

A function calling itself or others recursively makes, in the printed C, exactly the calls the
source makes, each a C call with a frame of its own: neither the core nor the printer limits the
depth, and the code Lean compiles recurses as deep. Unless the compiler turns a tail call into a
jump, a recursion `n` calls deep takes `n` frames, so its depth must be bounded by its arguments,
as `fact(n % 13)` is. The printed C has no check of the stack: overflowing it is undefined, and a
kernel stops with a stack guard fault at best.

## Why the C does what the implementation does

`refines` proves that the implementation, a Lean function, does what the spec says. Between it and
the machine code of the printed C are the translation of its syntax to a small program
(`CStyle/Print.lean`), the printing of that (`CStyle/CAst.lean`), and the C compiler. The
translation is checked by a kernel-checked theorem per function where `prove_printed` can prove
one, and tested for all; the printing and the compiler are trusted.

The small program has a semantics, `CStyle/CSem.lean`: what C does with it, where anything C leaves
undefined is `.ub`, in one of two dialects: ISO C's (`.iso`), where a signed result outside its
type is undefined, and that of C compiled with `-fwrapv` (`.wrapv`), where it wraps. A run ISO C
defines does the same with `-fwrapv` (`Fn.run_iso_le` in `CStyle/CSemIso.lean`). It covers
integers, `bool`, handles and fixed arrays of them; a program reaching a struct, a union, a bit
field, a string or an array parameter, a struct used whole included, runs to `.outside`, and the
tests below compare those by the C alone. It runs, and `c_ast%` gives the program `c_source%`
prints as a Lean value, so it can be run on any arguments:

```lean
-- dialect, fuel, function, arguments
#eval (c_ast% Net.Implementation).call .iso 1000 "ring_take" [3]
```

`prove_printed f` states and proves `f.printed`: for every value of its parameters and of the
static variables, the program `c_source%` prints for `f` (`c_fn% f`) never does anything C leaves
undefined with `-fwrapv`, and returns what the implementation returns, writes what it writes
through its pointers and leaves the static variables as it does. Where it can, it proves that under
ISO C first, as `f.printed_iso`, and `f.printed` from that:

```lean
public import CStyle.PrintProof   -- not part of `CStyle`, which every C-style file loads

open CStyle.Ext.Api
prove_printed ring_next   -- in CStyleTest/PrintedProofs.lean, of CStyleTest/Printed.lean's
```

The proof runs the program on bit vectors, rewrites it and the implementation into the same
operations on them, and closes what is left with `grind`. The kernel checks every step, with
Lean's standard axioms only, as `#check_api` requires: no `bv_decide` or `native_decide`. It needs
no help, and covers functions without loops, calls, arrays, aggregates, strings or platform
calls. A function it cannot
prove gets no theorem and is reported, never an error:

```
`order` printed as C is not proved, tested only: it calls a function or uses an array
```

Under ISO C, each signed `+`, `-`, `*`, unary `-` and `<<` must not overflow, which the proof shows
from the bounds of the operands' types and the conditions the operation is under. One it cannot
show, often because the function does overflow on some arguments, leaves `f.printed` alone, also
reported:

```
`inc` printed as C is proved with -fwrapv only: the proof under ISO C, where a signed overflow is undefined, did not go through
```

An attempt that does not go through can cost more than the proof with `-fwrapv`: for a function
that relies on `-fwrapv`, `set_option printed.iso false in prove_printed f` proves with it only.

Platform calls are outside `prove_printed`, but not outside the semantics. A platform whose model
keeps state keeps it among the static variables, under names no C identifier spells
(`host.claimed`), so the program cannot touch it, and a `Calls` answers the platform's calls with
its models, from there. `CStyleTest/RefinesSem.lean` proves so, by hand, that the C of
`CStyleTest/Refines.lean`'s implementation does what the implementation does, with the driver
answering from its model, and with `refines` that the C refines the spec.

The tests below cover it, as they cover every function. `CStyleTest/PrintedProofs.lean` has
examples; of the loop-free functions on integers and `bool` that `fuzz.py --printed` generates and
the printer accepts, it proves nearly all. One that uses a struct, a union, a bit field, a string
or an array parameter, which the semantics does not cover, is reported as such.

What a theorem assumes: the semantics is about the calls C callers make, one at a time and with
each pointer its own object (see above); its fuel bounds loops and calls, so a theorem says
nothing of a run that does not end; and the types the program declares are the ones its text
spells, which is part of the printing. Values stored, passed and returned are converted to the
declared types, as C converts them, and an expression whose operand has another type than its
operator, or that reads a variable as another type than its declaration's, is undefined: C would
convert there, so a translation that declared a wrong type or left out a conversion fails the
proof.

`set_option printed.trace true in prove_printed f` shows, instead of proving, the goal left for
the last step (`grind`) under ISO C, to see what a proof that does not go through is missing.

The tests, which cover every function:

- `<name>_c_difftest` makes 200,000 random calls of a module's functions, in one sequence, so that
  their static variables evolve together. It compares results and what is written through pointers.
  Platform calls answer at random, alike on both sides, and their order and arguments are compared
  too. The printed C is built with UBSan, so an operation C leaves undefined stops the test.
- `docs/compilers/fuzz.py SEED COUNT --printed` compares random functions five ways: as written,
  compiled by GCC; as the core computes them; as printed, compiled by GCC with UBSan and by Clang
  at `-O1` (skipped when `clang` is not on PATH); and as printed, run by the semantics.
- `CStyleTest/PrintedSem.lean` runs the programs of `CStyleTest/Printed.lean` by the semantics, at
  compile time, against the Lean functions they were printed from.

The two paths disagree where Lean's compiler merges or drops platform calls that only read their
model: the printed C makes every call the source has.
