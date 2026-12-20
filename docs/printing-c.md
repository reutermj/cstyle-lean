# Implementations as C without Lean

`implements` gives an export the code C runs. There are two ways to run it:

- `c_glue%` (Bazel: `cstyle_c_impl`) calls the code Lean compiles. It supports everything that
  crosses between C and Lean, and the program links Lean's runtime.
- `c_source%` (Bazel: `cstyle_c_source`) prints the implementation, and the functions it calls, as
  ordinary C. It needs no runtime, no `lean.h` and no libc, so it builds in a kernel module. It
  supports less, and refuses the rest by name.

The spec, the implementation and the proofs are the same for both. With the refinement in a module
of its own ([writing an API](writing-an-api.md#4-fast-implementation)), printing the C builds the
implementation's module alone, not the proofs.

```lean
open CStyle.Ext.Api

#eval IO.print (c_source% Net.Implementation)            -- a whole module's implementations
#eval IO.print (c_source% Net.Implementation "net.h")    -- including the API's header
#eval IO.print (c_source% [ring_take])                   -- one function
```

```starlark
cstyle_c_source(
    name = "net_c",                   # cc_library of net_c.c
    api = ":net_api",                 # the cstyle_c_api whose header it includes
    impl = ":net_api_impl",           # the cstyle_c_impl to compare with: net_c_difftest
    module = ":Implementation",
    module_name = "Net.Implementation",
)
```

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
| An index out of bounds reads 0 and writes nothing; a negative one is 0 | `i < 8u ? a[i] : 0u`, `if (i < 8u) { a[i] = v; }`, also inside a path: `d < 2u && i < 4u ? h.devices[d].cores[i].claimed : false` |
| Division by zero is 0, with the dividend as remainder; `INT_MIN / -1` wraps | `b == 0u ? 0u : a / b` |
| A shift count is taken modulo the width | `a << (n & 31u)` |
| A variable without an initializer is 0 | `uint32_t x = 0u;`, `struct pair p = {0};` |
| A union's bytes outside the member written keep their value, and start at 0 | `union shape s = {};` and then a store per member its initializer gives (see below) |
| Calls in an expression are made left to right | A statement each, before it |

A test that cannot fail is left out: the printer follows constants, masks, remainders, loop bounds
and the conditions of `if` and `while`. Where one is left that you know is not needed, usually a
bound kept in another variable, test the index against the array's length once, and return early.

Signed overflow wraps, which needs `-fwrapv`. The kernel's `-fno-strict-overflow` implies it, and
`cstyle_c_source` passes it.

A union's bytes outside the member stored keep their value, which ISO C does not promise: after any
store to a member, C11 (6.2.6.1p7) leaves the bytes of other members that lie outside it
unspecified. GCC and Clang keep them, and the kernel relies on that too; the printed C relies on it
in the same way it relies on `-fwrapv`. With `union word { uint8_t low; uint32_t all; } w = {};`,
`w.all = 0x01020304; w.low = 9;` leaves `w.all` 0x01020309 in the core and with GCC and Clang. The
differential test of `CStyleTest/Printed.lean` checks it (`shapes`, `punned`), and so does
`fuzz.py --printed`.

## Building it without Lean or libc

Under `__KERNEL__`, the printed file and the API header of `c_header%` include `<linux/types.h>`
instead of `<stdbool.h>`, `<stddef.h>`, `<stdint.h>` and `<sys/types.h>`, so both build in a kernel
module. The functions the file declares and does not define are the `extern`s its implementations
call: the module defines them. [examples/kernel_module](../examples/kernel_module) is a module
built with DKMS from the worked example, with the printed C and its header checked in, and
`include = "<api>.h"` so that the printed file names the header as the module's sources hold it.

`cstyle_c_source` checks this for each file it prints, in `<name>_freestanding`. The file is
compiled twice, with and without `-D__KERNEL__`, by the target's C compiler with
`-ffreestanding -nostdinc -fwrapv -O2 -Wall -Wextra -Werror` and only the stand-ins for those
headers in `freestanding/`. Each object is then linked with `-nostdlib` and a weak definition of
each function the file declares, which fails if the compiler needs anything else: a `lean_`
function, or a `memcpy` or `memset` it added for a copy.

## What it supports

Integers, `bool`, enums, handles, and structs and unions with C's layout; local, parameter and
static variables; arrays of these with a fixed length; pointer parameters to a scalar or a struct;
members, elements and `p->m` at any depth, such as `h.devices[d].cores[i].claimed`; passing the
address of a variable, a member or an element whose index is known to be in bounds; designated and
positional initializers and `(T){ ... }`; all statements of the core; calls of other functions,
implementations and `extern`s; constants, as macros.

The core has zeros where C leaves a struct's padding unspecified, and where it leaves unspecified the
bytes of a union outside the member a designated initializer gives. So:

- A local holding a union is declared with `{}`, which zeroes all of it, and its initializer is
  printed as a store per member. That the stores keep the other bytes zero relies on GCC and Clang,
  as above.
- A value holding a union is not given by its members anywhere else, except a static variable's,
  whose other bytes C zeroes.
- A union where one member's padding lies under another member's value is refused: a store of the
  first would leave unspecified what the second reads.

Not yet: bit fields, arrays of unions or of structs holding them with a braced initializer, array
parameters (`T a[]`, whose length C does not know), strings, floating point, `extern`s taking or
returning a struct, functions calling each other, and a call that writes something under `&&`,
`||` or `?:` or in a `for`'s condition.

`malloc` is never printed: the core's allocation never fails, and it has no `free`. A large struct
copied or zeroed may compile to a call of `memcpy` or `memset`, which a kernel module has and which
`<name>_freestanding` (above) reports.

[bench/printing.md](../bench/printing.md) measures this on the benchmark kernels, programs of up to
150 lines: which print, each compared with the code Lean compiles, and the first construct the
printer refuses in each of the others, counted by reason. Floating point is refused by design, the
rest is what to support next.

## What C callers must do

The proofs are about calls made one at a time, with each pointer argument its own object:

- Serialize the calls, with a lock around them if need be.
- Do not pass the same address, or a static variable's, for two pointer arguments.
- Do not pass `NULL` for a pointer the function reads or writes through.

## Why the C does what the implementation does

`refines` proves that the implementation, a Lean function, does what the spec says. Between it and
the machine code of the printed C are the translation of its syntax to a small program
(`CStyle/Print.lean`), the printing of that (`CStyle/CAst.lean`), and the C compiler. These are
trusted: no theorem covers them yet. They are tested by making the same calls of two independent
paths from the same source, the C printed here and the code Lean compiles:

- `<name>_difftest` makes 200,000 random calls of a module's functions, in one sequence, so that
  their static variables evolve together. It compares results and what is written through pointers.
  Platform calls answer at random, alike on both sides, and their order and arguments are compared
  too. The printed C is built with UBSan, so an operation C leaves undefined stops the test.
- `docs/compilers/fuzz.py SEED COUNT --printed` compares random functions three ways: as written,
  compiled by GCC; as the core computes them; and as printed, compiled by GCC.

The two paths disagree where Lean's compiler merges or drops platform calls that only read their
model: the printed C makes every call the source has.
