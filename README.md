# C-style Lean

C syntax for Lean 4, for engineers who read C more easily than Lean. Declarations written in C
syntax become ordinary Lean definitions, so the same code can be run, reviewed as C, and reasoned
about with Lean's proof tools.

```lean
module

public import CStyle
meta import CStyle  -- only for running C-style code at compile time, as `#guard` does

struct __attribute__((packed)) Header {
  uint8_t version : 4;
  uint8_t kind : 3;
  bool urgent : 1;
  uint16_t length;
};

uint32_t sum(uint32_t xs[], uint32_t n) {
  uint32_t total = 0;
  for (uint32_t i = 0; i < n; i += 1) {
    total += xs[i];
  }
  return total;
}

#guard sum #[1, 2, 3] 3 == 6

open CStyle.Ext.Lean in  -- Lean interop: c!(...), C inside Lean
#guard let xs : Array uint32_t := #[1, 2, 3]; c!(sum(xs, 2)) == 3
```

More examples: [CStyleTest/Basics.lean](CStyleTest/Basics.lean).

Declarations are `public` unless `static`, as C's linkage would have it, so a module declaring them
needs `public import CStyle`.

## Using it

Requires Lean v4.37.0.

**Lake** (`lakefile.toml`):

```toml
[[require]]
name = "cstyle"
git = "https://github.com/reutermj/cstyle-lean"
rev = "main"
```

**Bazel**, with [rules_lean](https://github.com/reutermj/rules_lean) (`MODULE.bazel`):

```starlark
bazel_dep(name = "cstyle_lean")
git_override(
    module_name = "cstyle_lean",
    commit = "<commit>",
    remote = "https://github.com/reutermj/cstyle-lean",
)
```

and depend on `@cstyle_lean//:CStyle`.

### Precompiled

CStyle is precompiled: its modules are compiled to shared libraries that Lean loads while it
compiles your files, so its macros and elaborators run as native code instead of in Lean's
interpreter. Lake, Bazel and the editor load them without any setup. Lean does up to 57% less
work compiling C-style code (a file of 40 functions, 29%; an API spec with its refinement proofs,
21%); on files that are mostly struct declarations, about 2%.

The first build also compiles CStyle's generated C. With Lake, the translator's C, which runs
only while Lean compiles, is compiled at `-O0`, and the functions compiled programs call at
`-O3`: on a 32-core machine, building the library alone went from 21 to 35 seconds with GCC.
Bazel compiles all of it at `-O3`: from 22 to 64 seconds with its Clang. Later builds reuse it.

To turn it off, with Lake, in the `[[require]]`:

```toml
options = {precompile = "false"}
```

(in this repository, `lake -R -Kprecompile=false build`), and with Bazel:

```sh
bazel build --@cstyle_lean//:precompile=false ...
```

## What is supported

| C | Lean it becomes |
|---|---|
| `uint8_t` … `uint64_t`, `int8_t` … `int64_t`, `size_t`, `ssize_t`, `float`, `double`, `bool`, `void` | `UInt8` … `Int64`, `USize`, `ISize`, `Float32`, `Float`, `Bool`, `Unit`. Except `bool`, the C names are abbreviations, so they show up as `uint32_t` in signatures and proof goals. |
| `char`, `short`, `int`, `long`, `long long`, with `signed` or `unsigned` | The fixed-width type of their size on x86-64 and ARM64 Linux and macOS: `int` is `int32_t`, `long` and `long long` are `int64_t`, `unsigned short` is `uint16_t`. `char` is `int8_t`. |
| Literals: `42`, `0xff`, `1.5`, `'a'`, suffixes `1u`, `10UL`, `1LL`, `1.5f` | A literal without a suffix has C's type in an expression: `int`, then `long`, by its value (a hex one also `unsigned int` and `unsigned long`), and `1.5` is a `double`, so `1 / 2` is 0. Standing alone, as an initializer, an argument or a returned value, it converts to the type expected. With a suffix it has the suffix's type: `u` is `uint32_t`, `l` and `ll` are `int64_t`, `ul` and `ull` are `uint64_t`, `f` is `float`. `'a'` is the number 97. |
| Functions | `def`, with the body in `Id.run do`. `static` makes the function `private`; `inline` adds `@[inline]`. A function calling itself is a `def` when CStyle can prove its recursion ends (`c_decreasing`: down a list or tree through `p->next` after `p` was found not `NULL`, or on a smaller integer, as `fib(n - 1)` after `n < 2` was ruled out), which proofs unfold; otherwise a `partial def`, which they cannot. Functions calling each other, declared with a prototype `bool f(uint32_t n);` first, are `partial def`s declared together in a `mutual` block once all of them are defined. A prototype that nothing calls may stay undefined, as in C; one that a function calls must be defined in the same file, or the end of the file is an error naming it and the functions waiting for it. |
| `assert(c);` at the top of a function | Nothing: its preconditions, which the printed C assumes and checks at each call; see [Preconditions](docs/printing-c.md#preconditions). |
| `extern T f(...);`, `extern T f(...) { ... }` | As in C, the prototype or the function without `extern`. An `extern` variable is an error. |
| Model parameters, `f<M *m>(...)`, and `export`, `extern` | With `open CStyle.Ext.Api`: a function taking the model first, with its C prototype recorded; see [Model parameters](#model-parameters). |
| `#header H { typedef struct H H; T f(const H *); }` | With `open CStyle.Ext.Api`: an incomplete struct and its calls, which any type can provide; see [Headers](#headers). |
| `implements T f(...)` | With `open CStyle.Ext.Api`: `f.impl`, the code C runs for the export `f`; see [Implementations](#implementations). |
| `static T x = …;` at the top level | A variable of the module, which a function using it takes as a hidden parameter; see [Static variables](#static-variables). |
| A local declared again in another scope, as `i` in two loops | Renamed within its scope (`i_1`): Lean allows one mutable variable of a name per function. |
| Locals, assignment, `+=` and the other compound assignments | `let mut` and reassignment. `x++` and `x--` are not supported: write `x += 1` and `x -= 1` |
| `if`/`else`, `while`, `do … while`, `for`, `break`, `continue`, `return` | Lean's `do` notation |
| `switch` with `case`/`default` | An `if` chain. Each case must end in `break`, `return` or `continue`. Several labels may share a body. |
| `struct`, `struct __attribute__((packed))` | C's memory layout, so C code can share it; see [Structs](#structs). |
| `union` | Every member at the first byte, so writing one reinterprets the others; see [Unions](#union-overlapping-members). |
| `lean struct` | With `open CStyle.Ext.Lean`: a Lean `structure`; see [`lean struct`](#lean-struct-a-lean-structure). |
| `T *p`, `malloc`, `calloc`, `NULL`, `p->x` | Heap objects and heap arrays in Lean's memory; see [Pointers](#pointers). |
| `lean union` | With `open CStyle.Ext.Lean`: a Lean inductive type, one constructor per variant; see [Tagged unions](#tagged-unions). |
| `enum` | A `uint32_t` type when no enumerator is negative and an `int32_t` one otherwise, as GCC and Clang, plus one constant of that type per enumerator. An enumerator is an `int` constant, as in C: in arithmetic, and stored to another type. |
| `typedef` | `typedef uint32_t u32;` is `abbrev u32 := uint32_t`. `typedef struct {…} Point;`, `typedef struct Tag {…} Point;` (and `union`, `enum`, `lean struct`, `lean union`, and packed ones) name the type `Point`, so it is written without `struct`; `struct Tag` names the same type. The C header keeps the typedef. |
| Type names | As in C: a struct, union or enum is written with its keyword, `struct Point`, unless a `typedef` named it, and a `typedef` name without one. Anything else is an error that says how to write it. |
| `const T NAME = …;` at the top level | A `def` |
| `struct Point p = {1, 2};`, `struct Point p = { .y = 5 };`, `(struct Point){ .x = 1 }` | The struct with the members given, in order or by name, and the rest zero. |
| Nested initializers: `{ .inner = { .b = 7 }, .n = 3 }`, `{ {1, 2}, 3 }` | A member's initializer may itself list members, by name or in order. |
| Arrays: `T a[N];`, `T a[N] = {…};`, parameters `T a[]` | `Array T`. Reading out of bounds logs a panic and yields `0`; writing out of bounds does nothing. |
| String literals: `"hello"`, `char s[] = "hi";`, `char name[8] = "bob";`, `strlen(s)` | A `char` array of the UTF-8 bytes and a terminating zero, of the element type the context expects (`uint8_t` too). A declared size pads with zeros. A `T a[]` parameter takes a literal. `strlen` counts the elements before the first zero. |
| `(T)x` casts | Truncation and extension follow C's rules for integers. Converting a float to an integer saturates. |
| Expressions | C's operators and precedence, and C's types: an operand narrower than `int` is promoted to `int`, and operands of different types convert to a common type, so `uint8_t a = 200, b = 56; a + b` is 256. A value stored to a type that holds all its values converts as in C, `int32_t r = a;`; one C would change needs a cast. A condition can be an integer, which is true when nonzero. |

## Structs

### `struct`: C's layout

A `struct` has the memory layout Clang and GCC give it under the System V ABI on little-endian
targets: Linux and macOS on x86-64 and ARM64. `__attribute__((packed))` packs a struct or union
where GCC and Clang apply it: after `struct` (`struct __attribute__((packed)) T { … };`) or after
the closing brace (`struct T { … } __attribute__((packed));`, also before a typedef's name).
Where they ignore it, before `struct` or after a typedef's name, it is an error, as is any other
attribute.

- Members are aligned to their type's alignment and the size is rounded up to the struct's
  alignment.
- Bit fields are allocated from the lowest bit up. In an ordinary struct, a bit field that would
  cross a unit of its declared type starts the next one.
- In a packed struct everything is byte aligned and bit fields pack back to back.

Members can be integers, `bool`, `float`, `double`, `size_t`, enums, other `struct`s and
fixed-size arrays of these. An array's length is a number or an expression over fixed-width
integer `const`s, such as `uint8_t cells[ROWS * COLS];`. Every member is zero until set.

A struct of whole members (no bit fields or arrays, not packed) of 9 to 256 bytes is a Lean
structure of its members: `s.x` is a field, and reading or writing it is no bit operation. With a
Lean compiler that keeps structures unboxed (`@[unboxed_struct]`, a prototype that released Lean
does not have), such a struct, and one of up to 8 bytes too, is a value with exactly C's layout,
passed in registers or on the stack, and C code copies it with `memcpy`.

Any other struct is stored as its bytes. Up to 8 bytes, that is a single `uint8_t`…`uint64_t`, a
plain integer at run time: no heap allocation and no reference counting. Up to 256 bytes a larger
one is stored in `UInt64` words (`CStyle.Words2` … `Words32`), one object of plain scalars; past
that, in a `ByteArray` of exactly `sizeof` bytes. Member access through nested structs and arrays,
as in `poly.points[i].x += 1`, compiles to one offset into those bytes. The write happens in place
when nothing else references the struct, and nothing around the member is copied. Reading a nested
struct or array as a whole, as in `struct Point p = poly.points[i];`, copies it, as C does.

Casts convert to and from the raw integer or bytes, e.g. `(uint32_t)h` or
`(struct Frame)bytes`, and clear padding bits.

### `union`: overlapping members

```c
union Value {
  uint32_t u;
  float f;
  uint8_t bytes[4];
};

static uint32_t bits_of(float x) {
  union Value v = {};
  v.f = x;
  return v.u;
}
```

A union is stored like a struct, and its members all start at the first byte; its size is its
largest member's, rounded up to its alignment. A union can be `typedef`'d, packed, a member of a
struct and shared with C. `{x}` initializes its first member, `{.f = x}` another. A bit field
member starts at bit 0, like every other member.

Reading a member reinterprets the bytes, as C does: `bits_of(1.0f)` is `0x3f800000`. Each member
reads back what was written to it (`(v.modify_f g).f = g v.f`), but writing one member changes the
others, so a union has no lemmas about other members and no `ext`.

### Tagged unions

A tagged union is written as in C: an enum says which member of a union holds the value, and
`switch` on it reads that member.

```c
enum shape_kind { SHAPE_CIRCLE, SHAPE_RECT, SHAPE_EMPTY };

struct shape_circle { int32_t r; };
struct shape_rect { int32_t w; int32_t h; };

union shape_data {
  struct shape_circle circle;
  struct shape_rect rect;
};

struct shape {
  enum shape_kind kind;
  union shape_data u;
};

static struct shape make_rect(int32_t w, int32_t h) {
  struct shape s = { .kind = SHAPE_RECT, .u = { .rect = { .w = w, .h = h } } };
  return s;
}

static int32_t area(struct shape s) {
  switch (s.kind) {
    case SHAPE_CIRCLE: return 3 * s.u.circle.r * s.u.circle.r;
    case SHAPE_RECT: return s.u.rect.w * s.u.rect.h;
    default: return 0;
  }
}

theorem area_rect (w h : int32_t) : area (make_rect w h) = w * h := by
  simp [area, make_rect]
```

It has C's layout, so C code can share it. `simp` follows the `switch` to the case the enum names,
and reads back the member that was written. A path into a union's member, `s.u.rect.w`, is one
read at its offset, as in C; it is marked with its path, so that proofs see `s.u.rect.w` rather
than `s.u.circle.r`, which is at the same offset.

With `open CStyle.Ext.Lean` (Lean interop), a `lean union` is a Lean inductive type instead:

```c
open CStyle.Ext.Lean

lean union Shape {
  Circle { double r; };
  Rect { double w; double h; };
  Empty;
};

static double area(union Shape s) {
  switch (s) {
    case Circle: return 3.0 * s.Circle.r * s.Circle.r;
    case Rect: return s.Rect.w * s.Rect.h;
    case Empty: return 0.0;
  }
  return 0.0;
}

union Shape s = { .Circle = { .r = 2.0 } };
```

It has a constructor per variant, `Shape.ofCircle`, whose members form the `lean struct`
`Shape.Circle.Payload`. `switch (s)` takes variants as case labels. `s.Circle.r` reads a member of
the `Circle` variant; when `s` is another variant it reads zero. Writing `s.Circle.r = 1.0` makes
`s` a `Circle`, keeping its `Circle` members if it was one, as writing a C union's member makes it
the active one. `s.tag` is the variant's index.

Proofs see the inductive type: `cases s` gives a goal per variant, and generated `@[simp]` lemmas
say what each member and the tag read for each variant and after each write.

### `lean struct`: a Lean structure

A `lean struct` is an ordinary Lean `structure`, for data that does not need to be shared with C.
Like `lean union` and `c!(...)`, it is Lean interop, which needs `open CStyle.Ext.Lean`:

- Members can be growable arrays (`T xs[]`, a Lean `Array`) and other `lean struct`s, besides
  everything a `struct` allows.
- Reading a member shares it instead of copying it.
- Writing a member updates it in place when nothing else references the struct.

A `struct` cannot contain a `lean struct`, which has no fixed size, but a `lean struct` can contain
`struct`s.

### Sharing structs with C

With Bazel, `cstyle_c_structs` in [defs.bzl](defs.bzl) generates the C side of a module's structs. List them in
dependency order, since C needs a struct declared before it is used as a member.

```starlark
load("@cstyle_lean//:defs.bzl", "cstyle_c_structs")

cstyle_c_structs(
    name = "packets",
    module = ":Packets",
    module_name = "Packets",
    structs = ["Header", "Frame"],
)
```

- `:packets` is a `cc_library` whose `packets.h` declares the structs in C, plus
  `Header_from_lean` and `Header_to_lean` to convert between a C struct and the value Lean passes
  to and receives from `@[extern]` functions. That value is the `uint8_t`…`uint64_t` for small
  structs, and a Lean object holding the struct's bytes for larger ones.
- `:packets_layout_test` is built by the registered C compiler for the target. It checks `sizeof`
  and, member by member, that the compiler puts every bit where Lean does, so a layout difference
  on some target fails the build or the test instead of corrupting data.
  The header refuses to compile for Windows and big-endian targets, whose layouts differ.

[CStyleTest/layout_ffi.c](CStyleTest/layout_ffi.c) and
[CStyleTest/LayoutFfi.lean](CStyleTest/LayoutFfi.lean) pass structs both ways.

## Pointers

Memory is Lean's: an object is freed when its last reference goes, and updated in place while
only one reference holds it. A program never manages memory or sees an address. The design, and
what is left to do, is in [docs/pointers.md](docs/pointers.md).

```lean
typedef struct Node {
  int32_t value;
  struct Node *next;
} Node;

Node *push(Node *head, int32_t v) {
  Node *n = malloc(sizeof(Node));
  n->value = v;
  n->next = head;
  return n;
}

int32_t total(const Node *list) {
  int32_t sum = 0;
  const Node *p = list;
  while (p != NULL) {
    sum += p->value;
    p = p->next;
  }
  return sum;
}
```

| C | Lean |
|---|---|
| `T *p` | One object on the heap, or `NULL`: for a struct `T`, its own pointer type `T.«*»`, `NULL` or an object holding `T`'s members, one allocation as in C; for other types `Option T`. Both are `CPtr`s. |
| `malloc(sizeof(T))`, `calloc(1, sizeof(T))` | a new `T`, all zeros |
| `malloc(sizeof(T) * n)`, `calloc(n, sizeof(T))` | a heap array of `n` zeroed `T`s (`CHeapArray`): a `ByteArray` for `uint8_t`, `CStyle.Int8Array` over one for `char`, a `FloatArray` for `double`, and under a compiler with `ByteArray.ugetU32` (the fork) `CStyle.U32Array` and the like for the other scalars, all keeping elements unboxed; an `Array T` otherwise. `T *xs` holds it when initialized with it. `sizeof(T *)` allocates pointers. |
| `T *xs[N]` | an array of `N` pointers, `NULL` until set |
| `T **p` parameter | the caller's `T *`, passed `&q`: an out-parameter (see References) |
| `T *f(...)` returning an array allocation, or what a function returning an array gives, directly or through a variable; a `T *p` parameter written `p[i]` | a heap array, `Array T`, returned or taken; `NULL` is the empty array, and `p == NULL` tests for it |
| `p->x`, `(*p).x`, `*p` | the object's member or value; through `NULL`, zero |
| `p->x = v`, `*p = v` | a write to the object, in place while `p` is its only reference; through `NULL`, nothing |
| `p == NULL`, `p != NULL`, `if (p)` | whether there is an object |
| A struct with a pointer, or a heap array member `T xs[]` | a Lean structure; under a compiler with `[unboxed_struct]` holding objects (the fork), a value with C's layout whose pointer members it owns. Its heap objects, `T.«*»`, are Lean constructor objects. |
| `struct T;`, or `typedef struct T T;` with no `struct T {...}` before it; `T *h` | an incomplete struct, and a handle to one: see [Handles](#handles) |
| `free`, `realloc`, `malloc(16)` | errors |

**Moves.** Assigning a pointer, passing it to a function that keeps it, or returning it moves it:
the variable or member it came from cannot be used again until it is assigned. Otherwise `b = a;
b->value = 5;` would leave `a->value` unchanged, as Lean copies a value written while another
reference holds it. A struct holding a pointer or a heap array moves the same way. A function
records the parameters it keeps (`f.cConsumes`), so passing a pointer to one that only reads it
moves nothing.

**`const` views.** `const T *v = p` copies nothing and moves nothing, and nothing can be written
through it: it is how a loop walks a structure. A view is a snapshot: a write to the object it was
copied from after the copy is not seen through it.

**References.** A `T *p` parameter used only through `p->x`, `*p` and `p[i]` takes the value
itself, and one written through is a reference: the function returns it with its result, as
`(result, (p, …))`, and a call passing `&v`, `&s.points[i]`, an array or a pointer writes the new
value back, in place when nothing else holds it; a number or a struct passed there is an error, as
in C. A `T a[]` parameter is an array reference. A
pointer parameter compared with `NULL` or passed on is a pointer, `Option T`, which a call passing
`&v` gives a new object holding `v`; one the function also assigns, as `reverse(list)` walks its
list, is the function's own, and the call moves it. A pointer member or element passed to a call,
`bump(n->next)`, `bump(buckets[h])`, is written back too: it is taken out of its struct or array for
the call, so the callee writes it in place. A call that writes back may be part of an expression,
`if (!bump(p))`, `if (take(&a) && take(&b))`, `while (take(&a))`, running when C would run it,
except in a branch of `?:`. Since each argument is its own value, two that reach one object,
`f(&x, &x)`, `f(&s, &s.x)`, two members of one union, or `&g` for a `static` variable `g` that
`f` also uses, are an error where `f` writes through either.

**Out-parameters.** A `T **p` parameter is a reference to the caller's pointer, as C APIs return
the objects they make: `int claim(Core **out)` called `claim(&c)`. The function reads it as `*p`,
tests `*p == NULL`, assigns `*p = q` and writes through `(*p)->x`, and the call writes the pointer
back into `c`, or into `n->next` for `insert(&n->next, v)`. `p` itself is never `NULL`, so
`p == NULL` is an error: an API with out-parameters must require its callers to pass a non-`NULL`
pointer, as one that tests `out == NULL` and returns an error code cannot be written. `p` cannot be
kept either: it can only be passed on to a call taking a `T **`. `*p` cannot be moved, since it goes
back to the caller, except for a [handle](#handles), which is copied. An out-parameter of a handle
type, `nh_core **out`, is how a library hands out the objects it keeps. `const T **p` points the caller's view at `const` data; `T *const *p` cannot
be assigned, but what it points to can be written. A pointer to a pointer is only a parameter:
`T **` locals, members and results, and `T ***`, are errors.

### Handles

A C library hands out pointers to objects it keeps, of a struct type its callers never see
complete: `typedef struct nh_core nh_core;` and `nh_core *claim(nh_host *host);`. Callers keep the
pointers, compare them and pass them back, and the library finds the object each stands for. In
CStyle a pointer to an incomplete struct is such a handle: an identity, with no object behind it.

```lean
typedef struct nh_core nh_core;

nh_core *core_handle(uint32_t i) {
  return (nh_core *)(uintptr_t)(i + 1);
}

bool release(host *h, nh_core *c) {
  uintptr_t id = (uintptr_t)c;
  if (id == 0 || id > (uintptr_t)h->num_cores) return false;
  h->cores[id - 1].claimed = false;
  return true;
}
```

| C | Lean |
|---|---|
| `struct T;`, `typedef struct T T;` | `T`, a type with no values, and `T.«*»`, a structure holding `id : uintptr_t` (`CHandle`) |
| `T *h` | a handle: copied freely, never moved; in a struct, an array, a parameter or a result |
| `NULL` | the handle whose `id` is 0 |
| `a == b`, `a != b`, `h == NULL`, `if (h)` | whether two handles are the same (`DecidableEq`) |
| `(T *)n`, with `n` a `uintptr_t` | the handle whose `id` is `n` |
| `(uintptr_t)h` | its `id` |
| `h->x`, `*h`, `h[i]`, `malloc(sizeof(T))`, `T v;` | errors: there is no object |

A model of the library mints handles from its own indices and keeps the state each stands for, as
`release` does above; the handle itself carries nothing. Compiled, a handle is one `uint64_t`,
passed and returned as C passes a pointer. Once a struct is incomplete it stays so: a later
`struct T { ... };` is an error.

## Writing an API

A C library keeps state its callers never see: which cores are claimed, which files are open.
cstyle-lean supports one way of writing such an API: the API and its spec in one declaration, over
a model of that state ([model parameters](#model-parameters)), in the module named like the API
(`Net/Claim.lean`); and, in modules nested under it (`Net/Claim/…`), properties, C functions saying
what the API promises ([properties](#properties)), the proof helpers that prove them, and a fast
implementation proved equivalent to the spec ([refinement](#refinement)).
[docs/writing-an-api.md](docs/writing-an-api.md) describes the pattern and what a reviewer has to
read in it, with a worked example in [CStyleTest/Claim.lean](CStyleTest/Claim.lean) and
[CStyleTest/Claim/](CStyleTest/Claim). It is one supported pattern, not a requirement: nothing
else in cstyle-lean depends on it.

The pattern is an extension of C, which a file opens after its imports:

```lean
open CStyle.Ext.Api
```

Its forms below, model parameters, `export`, `extern` with a model, `implements`, `#property`,
`#witness`, `#pins`, `refines`, `#header`, `#provide`, `#check_api`, `#check_pins`, `c_header%` and
`c_glue%`, exist where
it is open, as within a `section` or with `open CStyle.Ext.Api in` for one command. Elsewhere the
file is plain C: `a < b > (c)` is two comparisons, `implements` and `refines` are names, and
`extern` means what C says. The pattern's forms that are not C there are errors saying to open it.
While it is open, `refines` is a keyword, so no C name may be `refines`.

## Model parameters

An API's spec runs over a model of the state the library keeps, which an API function declares as
a model parameter, in angle brackets after its name:

```lean
export nh_status nh_claim_core<nh_host *host>(nh_device *device, nh_core **out) {
  uint32_t d = nh_device_index<host>(device);
  if (d >= host->num_devices) return NH_BAD_DEVICE;
  -- `cores` holds 4, whatever `num_cores` says.
  for (uint32_t i = 0; i < host->devices[d].num_cores && i < 4; i += 1) {
    if (!host->devices[d].cores[i].claimed) {
      host->devices[d].cores[i].claimed = true;
      *out = nh_core_handle(d, i);
      return NH_OK;
    }
  }
  return NH_BUSY;
}
```

One declaration gives both the C prototype, `nh_status nh_claim_core(nh_device *device, nh_core
**out);`, and the spec, a Lean function taking the model first: `nh_claim_core host device out`.
The model exists in specs and proofs only. A call passes it the same way, `nh_claim_core<host>(dev,
&c)`, or `nh_claim_core<&h>(dev, &c)` for a model `h` held by value, so a
[property](#properties) is a C function over the model.

| C | Lean |
|---|---|
| `T f<M *m, ...>(params) { ... }` | `f`, taking the model parameters first, then the others. Written through, a model parameter comes back as a [reference](#pointers), as any pointer parameter does. A function may have model parameters without `export`, as a spec helper does. |
| `f<m>(args)` | `f m args`. The model arguments are parsed above comparisons, so `f<(a < b)>(x)` needs its parentheses. |
| `export T f<...>(...)` | part of the public API: `f.cExport` is its C prototype, without the model parameters, for [the generated header](#the-apis-header). |
| `extern T f<...>(...) { ... }` | a platform call, whose body is its model: a spec function like any other, with its C prototype in `f.cExtern`. It needs a body. In an [implementation](#implementations), or a helper of one, a call without the model arguments is the real platform's. |
| `T f<M *m>(...);` | a prototype, for functions calling each other; the definition must have as many model parameters. |

A call passes as many model arguments as its function has model parameters, none for a function
without them, or it is an error. C reads `a < b > (c)` as two comparisons; where the pattern is
open, it is a call, an error when `a` has no model parameters, and the comparisons are written
`(a < b) > (c)`.

[CStyleTest/Models.lean](CStyleTest/Models.lean) has the examples above, running.

### The API's header

`c_header% Net.Api` is the C header of the module `Net.Api`'s API: the prototype of each `export`,
in the order the module declares them, after the C declarations of the types they use. Each type
comes after the types its declaration needs, as C requires a struct before a struct holding it,
and a type no export uses is left out. After the types, it declares as macros the constants of
those types, such as `NH_OK` of `nh_status`, from the modules of the exports and of those types, by
value: a caller compares what a function returns with them. A macro that would rename a word of C
or its headers (`NULL`, `size_t`, the kernel's `current`), a parameter, a member or another name in
the header is an error. `c_header% [f, g]` is the header of the exports `f` and `g`, from any
module.

A header declares structs with C's layout (without the conversions `cstyle_c_structs` adds, so it
needs no `lean.h`), enums, typedefs and incomplete structs. An export using another type, such as
a `lean struct`, is an error naming it. The header has no doc comments yet.

With Bazel, `cstyle_c_api` in [defs.bzl](defs.bzl) generates the header:

```starlark
load("@cstyle_lean//:defs.bzl", "cstyle_c_api")

cstyle_c_api(
    name = "net_api",
    module = ":Api",
    module_name = "Net.Api",
)
```

- `:net_api` is a `cc_library` whose `net_api.h` is the header.
- `:net_api_header_test` compiles the header as C, which checks each struct's size against Lean's
  layout.

[CStyleTest/Headers.lean](CStyleTest/Headers.lean) has the headers of
[CStyleTest/HeaderApi.lean](CStyleTest/HeaderApi.lean) and of the examples above.

## Properties

A property is a C function returning `bool`, true when the property holds: read it as a test that
passes for every input. A precondition is an early `return true`. `#property` states the theorem,
so the C function is the whole statement:

```lean
-- Two successful claims on a device never return the same core.
bool prop_claims_are_exclusive(nh_host host, nh_device *dev) {
  nh_core *a = NULL;
  nh_core *b = NULL;
  if (nh_claim_core<&host>(dev, &a) != NH_OK) return true;
  if (nh_claim_core<&host>(dev, &b) != NH_OK) return true;
  return a != b;
}

#property prop_claims_are_exclusive by ...
```

`#property f by tac` declares `f.holds : ∀ host dev, prop_claims_are_exclusive host dev = true`,
over every parameter of `f`, and proves it with `tac`. `f` must return a plain `bool`: a property
takes the model by value and passes its address to calls, since one taking `<nh_host *host>`
writes through it and returns it as a [reference](#pointers), which `#property` refuses.

A witness is a property with no parameters, a concrete case. `#witness f` declares
`f.holds : f = true` and proves it by running `f`. One that reaches a property's last `return`
shows its early returns leave something to prove:

```lean
bool witness_two_claims_succeed(void) {
  nh_host host = two_devices();
  nh_core *a = NULL;
  nh_core *b = NULL;
  if (nh_claim_core<&host>(device(0), &a) != NH_OK) return false;
  if (nh_claim_core<&host>(device(0), &b) != NH_OK) return false;
  return a != b;
}

#witness witness_two_claims_succeed
```

`#witness` proves by evaluation with the `c_eval` tactic, which proves any goal without free
variables. Lean's kernel evaluates everything but loops, as `decide +kernel` does: a C loop is a
Lean `while` loop, defined by its fixed point, which the kernel cannot unfold, so `decide` and
`rfl` get stuck on one. `c_eval` first runs each loop one iteration at a time, by
`Loop.forIn_eq_of_monadTail`, taking each `if` the kernel decides, and then has the kernel decide
the rest. A witness that returns `false` is an error.

A property that says too little is proved as easily as a good one. `#pins` states that a function's
properties say enough, that no other function satisfies them:

```lean
uint32_t clamp(uint32_t x) {
  if (x > 10) return 10;
  return x;
}

#pins clamp from prop_clamp_keeps_small, prop_clamp_limits by ...
```

It declares `clamp.pinned`: every `g` that satisfies both properties in `clamp`'s place has
`g x = clamp x` for all `x`. Without `prop_clamp_limits` that is false, as `g` could leave large
numbers alone, and no proof exists. A property may call the function through others.

- `#pins f when c from p` is about the arguments that the C function `c`, which takes `f`'s
  parameters and returns `bool`, accepts: those a caller may pass.
- `#pins f upto s from p` leaves a choice open: `s` takes the two results, each with what was
  written through pointers after it, and says whether they are the same for a caller.
- An array parameter `T x[]` is pinned for the arrays `malloc` gives.
- A function that calls itself cannot be replaced, so a property that reaches `f` through one is
  an error.

`#check_pins Net.Claim.Properties except g, h` fails unless every function and constant that a
`prop_…` function of the modules calls is pinned, or is an exception, which a reviewer reads. It
also fails for pins that rely on each other in a circle, as two functions could then be wrong
together, and for exceptions that are not needed. See
[CStyleTest/Pins.lean](CStyleTest/Pins.lean).

[CStyleTest/Claim/Properties.lean](CStyleTest/Claim/Properties.lean) proves
`prop_claims_are_exclusive` and its witness, with the lemmas in
[Proofs.lean](CStyleTest/Claim/Proofs.lean) next to it.

## Headers

A C header can hide what a struct holds: the caller sees `typedef struct kv_store kv_store;` and the
prototypes. `#header` declares one, for rules that hold for every implementation and name none:

```lean
#header kv_store {
  typedef struct kv_store kv_store;

  kv_store kv_new(void);
  enum kv_status kv_put(kv_store *store, uint32_t key, const uint32_t words[], uint32_t n);
  enum kv_status kv_get(const kv_store *store, uint32_t key, uint32_t *word);
}

-- What a client can find out.
bool has_key(const kv_store *store, uint32_t key) {
  uint32_t word = 0;
  return kv_get(store, key, &word) == KV_OK;
}

-- Storing a word leaves the others.
bool prop_put_keeps_others(kv_store store, uint32_t key, uint32_t other, const uint32_t words[], uint32_t n) {
  if (key == other) return true;
  bool before = has_key(&store, other);
  kv_put(&store, key, words, n);
  return has_key(&store, other) == before;
}
```

Between the braces is what a C header has: the struct, types, constants and prototypes, no bodies.
The name after `#header` is the struct's. A function that names the struct, as `has_key` does, is
about any provider.

`#provide` makes a type a provider, and `#property p of T` proves a rule of it:

```lean
#provide kv_store with table
#provide kv_store with slot { .kv_new = slot_new, .kv_put = slot_put, .kv_get = slot_get }

#property prop_put_keeps_others of table by ...
#witness witness_put_succeeds of table
```

A call that is not listed is the function of its name in the type's namespace, `table.kv_put`, or in
the namespace around the `#provide`. Each function is checked against its prototype.

**One thing here is not C.** C does not let a caller hold an incomplete struct by value, as it does
not know its size: a function with a parameter `kv_store store`, `kv_store store = kv_new();` and
`kv_store before = store;` are errors there. They are an extension, as a rule compares a store before
and after a call, which takes a copy. So rules and the functions they use are for proofs: none of them
can be `export`, or printed as C.

| C | Lean |
|---|---|
| `#header H { ... }` | The class `H` of the types that have these calls, and for each prototype a function of its name, which takes the provider's type and instance unseen. |
| `typedef H G;` in `#header G` | A header that builds on `H`, as a cache is a store with more calls. `G` is the same struct, so a `G` goes where an `H` is meant. A type provides `H` first, then `G`. |
| `#provide H with T { .f = g }` | `T.provides.H`, the instance, and for each call `f` the `simp` lemma `T.provides.H.f`: on a `T`, `f` is `g`. |
| `... where c by tac` | `T.provides.H.possible`: what the header makes satisfies `c`, and every call keeps it so. |
| `#property p of T by tac` | `p.holds.T`: `p` is true of `T`, for all its parameters. |
| `#witness w of T` | `w.holds.T`, by running `w` with the calls of `T`. |

**Which states are possible.** A rule is about every value of the type, also ones that no calls lead
to: a slot with a count of 1 and no word. If a rule is false of those alone, say which values there can
be, by a C function that takes one and returns `bool`:

```lean
#provide kv_store with slot { ... } where slot_is_possible by ...
```

`#property p of slot` then has the hypothesis `possible : slot_is_possible store = true` for each
`kv_store` that `p` takes: for what the rule calls a `kv_store`, not for a `slot` or another value that
happens to have the same type. As that makes each rule say less, [`#check_api`](#checking-an-api) fails
unless it repeats the condition, `of slot where slot_is_possible`.

A witness is run with one provider: it shows that some store reaches the end of a rule, not that each
does. For one where it does not, the rule may say nothing.

Not supported: a rule about two headers' structs; comparing the struct or a pointer to it, or using one
as a condition, `if (store)`; `#pins` of a function about any provider; a `static` condition; in a
prototype, an array of the struct, a pointer to a pointer to it, or returning a pointer to it; the
struct as a member or constant, or a second `typedef` name for it, in its header or outside; a local of
it without a value from a call; functions that call each other through prototypes naming it; function
pointers.

[CStyleTest/Store.lean](CStyleTest/Store.lean) has the header and rules above, and
[CStyleTest/Store/](CStyleTest/Store) two providers, a second header, the proofs, and every error.
[docs/writing-an-api.md](docs/writing-an-api.md#rules-for-any-implementation) says when to use a header
and when a model parameter. This is not [the API's header](#the-apis-header), which is generated for C
callers.

## Static variables

An implementation keeps state of its own between calls, in variables only its functions see:

```lean
static uint8_t claimed[MAX_CORES];
static uint32_t next_ticket = 1;

uint32_t ticket(void) {
  uint32_t t = next_ticket;
  next_ticket += 1;
  return t;
}

export nh_status claim_core(nh_core **out) {
  for (uint32_t i = 0; i < MAX_CORES; i += 1) {
    if (claimed[i] == 0) {
      claimed[i] = 1;
      *out = core_handle(i);
      ticket();
      return NH_OK;
    }
  }
  return NH_BUSY;
}
```

Lean has no global mutable state, so a function using a static variable takes it as a parameter,
hidden from C: `ticket next_ticket`, which returns the new value with its result, `(t, t + 1)`. The
state is a value, so a proof about a sequence of calls is a proof about a function of it.

| C | Lean |
|---|---|
| `static T x = v;`, `static T x[N];`, `static T *p = NULL;` | `x`, a `private` definition: the variable's initial value, zero without an initializer, as in C. |
| A function using `x` | takes `x` after its model parameters, in the order the variables are declared, as it would take `T *x` (`T x[]`, `T **p`): written, it comes back as a [reference](#pointers); only read, it is taken by value. The C prototype (`f.cExport`) leaves it out; `f.cStatics` lists the variables, `x:w` if `f` may write it. |
| A function calling `f` | takes `f`'s static variables too, and passes them to `f`. |
| `&x` | the variable itself, passed to a `T *` parameter as C would |

Only the module's own functions can call a function that uses its static variables: one in another
module that tries is an error, so C code reaches them through the module's exports. Lean code
passes them explicitly, starting from the initial values: `ticket next_ticket` is `(1, 2)`.

Not supported: a parameter or local named like a static variable (C would hide the variable; here
it is an error), static variables in functions that call each other through a prototype, arrays of
pointers, and `static const` (write `const`).

[CStyleTest/Statics.lean](CStyleTest/Statics.lean) has the examples above, running, and a
sequence of calls from the initial state.

## Implementations

The spec of an export says what one call does to the model, and runs; it is not the code C should
run. `implements` gives that code, with the export's C prototype and no model parameters:

```lean
static uint32_t claims = 0;

implements nh_status nh_claim_core(int32_t fd, nh_core **out) {
  if (fd < 0 || fd >= 2) return NH_BAD_DEVICE;
  uint32_t slot = 0;
  if (nh_drv_reserve(fd, &slot) != 0) return NH_BUSY;
  claims += 1;
  *out = nh_core_handle(fd, slot);
  return NH_OK;
}
```

`nh_drv_reserve` is an `extern`, `nh_drv_reserve<nh_host *host>(int32_t fd, uint32_t *slot)`, whose
body models the driver. Called without its model argument, as here, it is the real driver.

| C | Lean |
|---|---|
| `implements T f(params) { ... }` | `f.impl`, the implementation; `f` stays the spec. `f` must be an `export` declared before it, with the same C prototype. |
| `g(args)` in it, for an `extern` `g<M *m>` | In Lean, `g` itself, the model, which proofs read: `f.impl` takes `g`'s model parameters first, hidden, and passes them on. Compiled, the C call of `g`: through `f.impl.g`, whose Lean definition is `g` and whose compiled code (`implemented_by`) calls C. |
| `h(args)` in it, for an export `h` with an implementation; `f(args)` | `h.impl`, `f.impl`: C calls the implementation. |
| Static variables | as for any function: `f.impl` takes them after the hidden model parameters. |
| A function without a keyword or model parameters calling an `extern` without its model: a helper | the same: `h` takes the model parameters hidden and calls C through `h.g`. It records them in `h.cModel`, so an implementation or another helper calling it without model arguments takes and passes them too. A spec function calls it with them: `h<host>(x)`. |

So `nh_claim_core.impl host claims fd out` returns `(status, host, claims, out)`, and a proof about
it reads the driver call as the model: `(nh_claim_core.impl one_core 5 0 c_null%).1 = NH_OK` is
proved by `decide`.

C calls the implementation through `f`, a C function with the export's prototype that
`c_glue% Module` generates for the module's implementations, and the Bazel macro `cstyle_c_impl`
compiles:

```starlark
load("@cstyle_lean//:defs.bzl", "cstyle_c_impl")

lean_module(
    name = "Cores",
    ...
    cc_deps = [":driver"],  # the platform: `nh_drv_reserve`
)

cstyle_c_impl(
    name = "cores_c",  # `nh_status nh_claim_core(int32_t fd, nh_core **out)`, ...
    module = ":Cores",
    module_name = "Net.Cores",
)
```

The generated C declares the types the prototypes use, as the header does; with `api`, the name of
a `cstyle_c_api` in the same package, it includes that header instead, so C checks that the
functions match the prototypes callers see.

The C function keeps the module's static variables between calls, each in an `IO.Ref` set to the
variable's initial value when the module is initialized; a program calling it initializes the
module first, as for any Lean code called from C (a Lean program does so itself). It passes the
hidden model parameters `default`: they exist for proofs only, and the real driver leaves them as
they are. Calls are not synchronized, as C's static variables are not.

Only what C and Lean both represent crosses between them: scalars, handles, structs with C's
layout, pointers to them that the function reads or writes through (`uint32_t *slot`,
`nh_core **out`, `nh_pt *b`), and results of scalars, handles and structs. A struct crosses as a
copy of its bytes, which Lean reads back with padding cleared and members made canonical, whether
Lean holds it as its bytes or as a structure of its members; a compiler that unboxes structs is
not supported yet. Anything else is an error, for an export with an implementation and for an
`extern` it calls. Not supported yet: an implementation or helper among functions calling each other
through prototypes; a helper calling an export's implementation.

For C that cannot link Lean's runtime, such as a kernel module, `c_source%` prints an
implementation as ordinary C instead, which is the C library `cstyle_api` builds: see
[docs/printing-c.md](docs/printing-c.md), and [examples/kernel_module](examples/kernel_module) for
a module built with DKMS.

[CStyleTest/Implements.lean](CStyleTest/Implements.lean) has the examples above, and
[CStyleTest/implements_ffi.c](CStyleTest/implements_ffi.c) calls them from C, with a driver of its
own.

## Refinement

`refines` proves an implementation equivalent to its spec. It generates the theorem's statement,
so nobody writes or reviews it; the tactic after `by` proves it. The relation between the two is a
C function, the abstraction function, which reads the implementation's state and gives what it
means in the spec's model, and optionally an invariant of that state:

```lean
static uint32_t num_devices = 2;
static uint32_t num_cores[2] = {2, 1};
static uint32_t masks[2];  // bit i: core i is claimed

implements nh_status nh_claim_core(nh_device *device, nh_core **out) { ... }

nh_host abs(void) {
  nh_host h = {.num_devices = num_devices};
  h.devices[0] = dev_state(num_cores[0], masks[0]);
  h.devices[1] = dev_state(num_cores[1], masks[1]);
  return h;
}

bool inv(void) {
  return num_devices <= 2 && num_cores[0] <= 4 && num_cores[1] <= 4 && masks[0] < 16 &&
    masks[1] < 16;
}

refines initially two_devices with abs, inv by ...
refines nh_claim_core with abs, inv by ...
```

| Command | Theorem |
|---|---|
| `refines f with abs, inv by tac` | `f.refines`: for every state where `inv` holds and every argument, `f.impl` returns what the spec `f` returns run on `abs` of the state, and writes the same through each pointer; `abs` of its new state is the spec's new model; and `inv` holds of the new state. |
| `refines initially init with abs, inv by tac` | `init.refines`: `abs` of the initial state, the static variables' initial values, is `init`'s model, and `inv` holds of it. |

The implementation's state is its static variables and the models of the platform it calls, which
it takes hidden. `abs` and `inv` take no parameters of their own: they read static variables, and
take the platform's models as model parameters, matched by name (`nh_host abs<const nh_host
*host>(void)`). `inv` is optional. A static array has its declared size, which the theorem assumes
(`masks_size : masks.size = 2`) and, for one the implementation writes, concludes. The spec has at
most one model parameter, which `abs` gives. In the proof, the implementation's platform calls are
their `extern` models.

Together the theorems say that any sequence of calls on the implementation returns what the same
calls on the spec return (`CStyle.runCalls_refines`), so whatever is proved of the spec holds of the
implementation. `abs` and `inv` read the static variables, so they are in the module of the
implementation; `refines` is there too or in a module importing it with `import all`, which keeps
the proofs off the path of building the implementation and printing it as C.

Not supported yet: an assumption about the platform's initial state (`refines initially`
quantifies over every state of the platform's models).

[CStyleTest/RefinesClaim.lean](CStyleTest/RefinesClaim.lean) proves the example above, a bitmask
implementation of [Models](CStyleTest/Models.lean)' spec; [CStyleTest/Refines.lean](CStyleTest/Refines.lean)
one calling the platform, a sequence of calls, and a property of the spec carried over to the
implementation.

## Checking an API

`#check_api Net.Spec, Net.Properties, Net.Implementation`, given the modules of an API, fails
unless every declaration of those modules depends on Lean's standard axioms alone (no `sorry`, no
`native_decide`), every `prop_…` and `witness_…` function is proved by `#property` or `#witness`,
and, once a module has an implementation, every `export` is proved refined by `refines`: what a
reviewer of an API skips, because the build checks it. The Bazel macro `cstyle_api` builds an
API's C library, its header and its implementation printed as C, and runs the checks; see
[docs/writing-an-api.md](docs/writing-an-api.md#checks) and the example in
[CStyleTest/Ticket.lean](CStyleTest/Ticket.lean) and [CStyleTest/Ticket/](CStyleTest/Ticket).

A rule about a [header's](#headers) struct has to be proved of some provider. `#check_api Rules, Proofs
of slot where slot_is_possible, table` fails unless each such rule is proved of each type listed. A
condition that a proof assumes has to be there, so the check shows it. A type with a condition for each of
two structs is listed twice, `of level where is_low, level where is_high`. Of a witness, one provider is
enough.

## How it differs from C

[docs/core.md](docs/core.md) goes through C construct by construct: what the core accepts with
C's meaning, what it rejects, the choices it makes where C leaves one, and the known differences.

- **Memory is Lean's** ([Pointers](#pointers)). There is no `free`; assigning a pointer moves it;
  there is no pointer arithmetic, and pointers compare only with `NULL`, except
  [handles](#handles), which compare with each other. Shared mutable state,
  cycles, and writing through a cursor into a structure another pointer owns are not supported. A
  call that writes through its arguments or a static variable, or that passes an address `&x`,
  cannot be in an arm of `?:`, an array's length or an index of an assignment's target.
  Arrays are passed by reference, as in C; one passed on to another call counts as written.
- **Pure functions.** There is no I/O and no global mutable state: a
  [static variable](#static-variables) is a parameter the module's functions pass along unseen.
- **Implicit conversions only where they keep the value.** Operands convert to their common type
  as in C, and a result to the type it is stored to, but where C's conversion would change a
  value, `int32_t` compared with `uint32_t` or an `int32_t` result stored to a `uint32_t`, a cast
  is needed. The same goes for a variable, a member or a call's result stored to another type:
  `int32_t r = m;` for a `uint8_t m` converts, `uint32_t u = i;` for an `int32_t i` needs a cast.
  See [docs/core.md](docs/core.md#expressions).
- **Defined overflow.** Every integer operation wraps, including signed ones, division by zero
  gives 0, and remainder by zero gives the dividend.
- **Comments are Lean's** `--` and `/- -/`. As a result there is no `--`, and so no `++` either:
  write `x += 1` and `x -= 1`. Each is an error saying so, including `--x;` alone on a line, which
  Lean would otherwise skip as a comment.
- **`(x) - y`** is a subtraction when `x` is a variable and a cast of `-y` when `x` names a type,
  as in C; elaboration decides, since the parser cannot.
- **`a < b > (c)`**, where `CStyle.Ext.Api` is open, is a call passing the model argument `b`
  ([Model parameters](#model-parameters)); C's comparisons need parentheses, `(a < b) > (c)`.
  Elsewhere it is C's two comparisons.
- **No preprocessor.** Use `const` for constants.

## Proofs

`c!(add(a, b))` is just `add a b`, so theorems state facts about C functions directly:

```lean
theorem add_comm' (a b : uint32_t) : c!(add(a, b)) = c!(add(b, a)) := by
  simp [add, UInt32.add_comm]
```

Functions without loops unfold with `simp`. Small finite claims, such as one about every
`uint8_t`, check with `decide`.

Loops are proved with Lean's `mvcgen`: give a measure that decreases on each iteration and an
invariant over the loop's variables (in declaration order), and `grind` usually discharges the
rest, `uint32_t` arithmetic included:

```lean
uint32_t steps_to_zero(uint32_t n) {
  uint32_t steps = 0;
  while (n != 0) { n -= 1; steps += 1; }
  return steps;
}

theorem steps_to_zero_eq (n : uint32_t) : steps_to_zero n = n := by
  generalize h : steps_to_zero n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up s.1.toNat          -- n decreases
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 + s.2 = n⌝                  -- while looping
    | .inr s => ⌜s.1 = 0 ∧ s.1 + s.2 = n⌝        -- after the loop
  all_goals (try simp only [WhileVariant.eval] at *) <;> grind
```

See [CStyleTest/Loops.lean](CStyleTest/Loops.lean).

Each `struct` comes with `@[simp]` lemmas, generated and proved when it is declared, that make
its members behave like fields of a Lean structure:

```lean
theorem translate_x (p : Point) (dx dy : int32_t) : (translate p dx dy).x = p.x + dx := by
  simp [translate]
```

For members `x` and `y` of a struct `s`:

- `(s.modify_x f).y = s.y`: setting `x` leaves every other member unchanged.
- `(s.modify_x f).x = f s.x`: every member type reads back what was written (an array given the
  declared length). A bit field reads back `f s.x` truncated to its width, as in C.
- `s.xs.size = N` for an array member `xs[N]`.
- `S.ext` and `S.ext_iff`: structs with equal members are equal.
- For an array member `xs[N]`: `(s.modifyElem_xs i f).xs = s.xs.modify i f`, writing an element
  leaves every other member unchanged, and C's `s.xs[i]` (a read of the element's own bits) is
  `s.xs[i]!`.
- For a member of a nested struct: C's `s.a.b` and `s.xs[i].b`, and deeper paths such as
  `s.a.ys[j].c`, read the outer struct's storage at the sum of the offsets, and are
  `s.a.b`, `s.xs[i]!.b` and so on. With one subscript and an integer or `bool` member, C's bounds
  check is covered too. These rest on `T.b_read`, generated for each member `b` of each struct
  `T`: `b` of a `T` read from other storage is read straight from that storage.

```lean
theorem translate_zero (p : Point) : translate p 0 0 = p :=
  Point.ext _ _ (by simp [translate]) (by simp [translate])
```

They rest on [CStyle/Laws.lean](CStyle/Laws.lean), which proves once that struct storage behaves
like a string of bits and that each kind of member reads and writes only its own bits. No
`implemented_by`, axioms or other unchecked code is involved: the storage operations that run are
the ones the proofs are about.

A struct stored as bytes carries a proof, with no run-time cost, that its storage has the right
size, that padding bits are zero, and that members are stored canonically (a `bool` is 0 or 1, a
nested struct's padding is zero, a float `NaN` is the canonical one). Each member write comes with
the proof that it keeps this. Integers, pointers and bit fields are canonical whatever their bits,
so the invariant leaves them out. A typed struct needs no invariant: its member lemmas hold by
`rfl`. Where it is bytes, as a member of a struct stored as bytes, it is its
raw form, `S.toRaw s`: its members written into zero words. `S.ofRaw_toRaw` proves the members read
back from it.

Proving all this when a struct is declared costs about 0.1 s for 8 members, 0.2 s for 16 and 0.6 s
for 32 (with Lean's optimized build, on several cores). The proofs are built as terms and checked
by Lean's kernel, without elaboration or tactics; the `(s.modify_x f).y = s.y` lemmas, one per
pair of members, are most of what remains for large structs.

Floats are proved about through Lean's model of them, which is their IEEE 754 bits with every
`NaN` the canonical one. Compiled code agrees: Lean's runtime canonicalizes a `NaN` whenever it
converts a float to or from its bits, so a `NaN` written into a struct reads back as the canonical
one.

## Memory

- Scalars and structs of up to 8 bytes live in registers and on the stack, with no reference
  counting. So do typed structs under a compiler with `@[unboxed_struct]`: a loop updating a
  32-byte struct of four `double`s runs as fast as the same loop in C.
- Under released Lean a typed struct is one reference-counted object of its members, written in
  place when nothing else references it; the same loop takes about 10 times as long as in C, and
  half as long as with the struct in words.
- A larger struct stored as bytes is one reference-counted object: up to 256 bytes its `UInt64`
  words, past that a `ByteArray`. Setting a member writes it in place when nothing else references the struct. An
  element of an array member is written in place; writing into a nested struct reads it, updates
  it and writes it back. In words, a member is read or written with a shift and a mask on the one
  or two words it spans, which at a constant offset compiles to a direct load or store of the
  word; a loop updating a 32-byte struct runs about 15 times as fast as in a `ByteArray`.
- A `lean struct`, or a struct with a pointer or heap array member, is a heap object per struct,
  plus one per nested `lean struct`, array or object pointed to.
- `Array uint32_t` stores each element in its own machine word. Tighter arrays (`ByteArray`) are
  future work.

## Editors

[editors/vscode](editors/vscode) is a VS Code extension that highlights the C in these files as C.

## Development

```sh
./bazel test //...   # the library and every test; ./bazel is a pinned bazelisk
lake build           # the library and the compile-time tests, with Lake
./bazel run //:gazelle  # after adding or changing imports
bench/run.py         # time C-style Lean against the same kernels compiled as C
bench/compile_time.py --check  # fail if compiling got more than 10% slower
```

`bench/kernels/` holds small programs that are both C-style Lean and C (or give their C in a
`.cref` file). `bench/run.py` builds them with Bazel in `-c opt`, as Lean and with the same Clang
as C, and prints each one's time relative to C. `--lean fork=/path/to/lean4` also builds them
with a Lean compiler from a local checkout.

`bench/compile_time.py` measures how long Lean takes to compile C-style code: generated files at
a few sizes (long functions, nested expressions, structs, switches, API specs with their
refinement proofs and so on), every test module and every library module. It counts the
instructions `lean` runs with `perf stat`, which barely change with machine load, and compares
them with `bench/compile_time.tsv`. `--check` fails if a case is more than 10% over its baseline,
or if a case that should grow linearly with its size grows faster. Run it before committing a
change to how C-style code elaborates or to the library's proofs; it takes under a minute.
`--record` re-records the baseline, after a change that makes compiling faster or is worth being
slower. The counts need `perf`: without it, the script reports wall time and does not fail on it.
Since the counts depend a little on the machine, it is not part of `./bazel test`, and a baseline
recorded elsewhere should be re-recorded from the commit before your change.
