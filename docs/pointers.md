# Pointers: design

Status: agreed and implemented 2026-12-02. CStyle has `T *`, `malloc`/`calloc`, `NULL`, moves,
`const` views and recursion, and gives each struct its own pointer type `T.«*»` (one allocation per
object). The fork (`unboxed-struct/v4.36.0`, 807ab85363 and 80a196e894) keeps a struct holding
pointers as a value with C's layout, and returns a scalar with objects as an unboxed tuple. Still
open: a heap object (`T.«*»`) has Lean's object layout, not C's (see "Layout"), and the
open questions below.

## Goals

C-style Lean makes Lean familiar to C programmers and gives them control over where values live
and how they are laid out. It does not reproduce C's memory: a program does not manage memory
by hand, and it never sees an address. Pointers follow from that:

- `T *` is a heap allocation, written with C's syntax and with C's layout.
- Memory is Lean's: refcounted, freed when the last reference goes, updated in place when only
  one reference holds it.
- A program that would behave differently from C is rejected, not silently changed.
- Anything C's pointers do beyond that waits for a program that needs it.

## The model

This is *mutable value semantics*, as in Swift and Hylo:

- values are copied on write and updated in place when unique, which is what Lean's runtime
  already does;
- references can be passed to calls but not stored, returned or compared, which is what CStyle's
  references already are (README, "Pointers").

Neither language needs a borrow checker. Memory safety comes from refcounting. The checks below
exist only to reject programs whose meaning would differ from C's.

In Rust's terms:

| Rust | C-style Lean |
|---|---|
| `Box<T>`: an owned pointer; assigning it moves it | `T *` |
| `Rc<T>` with `Rc::make_mut`: shared, cloned on write unless unique | every Lean value; how `T *` is stored |
| `&T`: a shared read-only borrow, checked with lifetimes | `const T *`: a read-only copy, read only where no write since would be missed |
| `&mut T`: an exclusive borrow, checked with lifetimes | references (`T *p` parameters written through), which cannot escape a call, so need no lifetimes |
| `#[repr(C)]` with generated drop code | C layout, with each pointer member's count kept by the compiler (see "Layout") |
| An `Rc` allocation: counts, then `T` | Lean's 8-byte object header, then `T`'s C layout |

## The language

```c
typedef struct {
  double x;
  double y;
} Point;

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

int32_t sum(const Node *head) {
  int32_t s = 0;
  const Node *p = head;
  while (p != NULL) {
    s += p->value;
    p = p->next;
  }
  return s;
}

double demo(void) {
  Point a = {.x = 1.0, .y = 2.0};
  Point *b = malloc(sizeof(Point));
  b->x = a.x + 3.0;
  double *xs = calloc(64, sizeof(double));
  xs[3] = b->x;
  Node *list = push(push(NULL, 1), 2);
  return xs[3] + (double)sum(list);
}
```

| C | Meaning |
|---|---|
| `T v` | a value on the stack or inline in what contains it, with C layout |
| `T *p` | one heap object holding a `T`, or `NULL`: in Lean, the struct's own `T.«*»` (`NULL` or an object holding `T`'s members), or `Option T` for other types |
| `malloc(sizeof(T))` | a new `T`, all zeros |
| `malloc(sizeof(T) * n)`, `calloc(n, sizeof(T))` | a heap array of `n` zeroed `T`s |
| `p->x`, `(*p).x`, `*p` | the object's member or value |
| `p->x = v` | a write to the object, in place when `p` is its only reference |
| `p == NULL`, `p != NULL` | whether there is an object |
| `free(p)` | an error: memory is freed when its last reference goes |

Returning zeros from `malloc` is a valid way to give C's semantics: in C, reading memory before
writing it is undefined. The writes after the `malloc` in `push` happen in place, because `n` is
the only reference. The type in `sizeof` must be the pointer's (`Node *n = malloc(sizeof(Point))`
is an error), and an allocation never returns `NULL`: one that fails aborts, as every Lean
allocation does.

### `NULL`

`p->x` through a pointer that may be `NULL` is checked like an array index. Under `if (p != NULL)`
or `while (p != NULL)` the check is proved and costs nothing. Elsewhere, a read of `NULL` gives
zero and a write does nothing.

### Moves

Assigning a `T *` moves it. After `Node *b = a;`, using `a` is an error until `a` is assigned
again. Passing a pointer to a function, or storing it in a struct or array, moves it too.
Without moves, C would answer one way and Lean another:

```c
Node *b = a;
b->value = 5;
// In C, a->value is 5. As Lean values, b was copied when written, and a->value is unchanged.
```

The check is definite assignment, as in Java's "variable might not have been initialized": a
dataflow over one function's structured statements, with no lifetimes.

### `const` views

`const T *p` is a read-only view. A view can be copied freely, cannot be written through, and
does not move what it was copied from. This is how a loop walks a structure, like `p` in `sum`.

A view is a copy: if the object it was copied from is written after, the view still holds the old
value, where C's would see the new one. So the move check also follows where each view points,
the path it was taken from (`list`, `list->next`), through other views and moves, and reading the
part of a view that a write has changed since is an error naming the write: take the view again
after it. A write `p->x = v` changes `x` of what views of `p` point to, so `v->y` can still be
read; `*p = s`, `p[i] = v`, or a call that writes through or keeps `p`, changes everything the
views reach from `p`. Joined at branches and iterated over loops, a write at the end of a loop's
body reaches a read at its start. A cursor, `c = c->next`, may point to any object below where it
started, so any write there outdates it.

### References

References are unchanged: a `T *p` or `T a[]` parameter that the function writes through, passed
`&v`, `&s.points[i]` or an array. A pointer passed where a reference is expected passes the
object it points to: the callee's writes land in the object, in place when it is unique.

### Handles

A pointer to an incomplete struct, `struct T;` or `typedef struct T T;` with no members given, is
an opaque handle: what a C library gives its callers for objects it owns (`nh_core *`), which they
keep, compare and pass back, and which the library looks up. As a heap object such a pointer would
not work: assigning it moves it, so `*out = <a core the library holds>` takes the core out of the
library, or with `const` gives a snapshot; there is no identity, so `a != b` has no meaning; and
`release(c)` cannot find "the same" core.

So a handle is an identity, not an object: `T.«*»` holds `id : uintptr_t`, with `NULL` as 0. It is
copied freely and never moved (it owns nothing), compares with `==`, and cannot be dereferenced.
`T` itself has no values, so `T v;` and `malloc(sizeof(T))` are errors, as in C. Handles are minted
by a cast, `(T *)(uintptr_t)n`, the usual C idiom, and `(uintptr_t)h` gives the identity back.

A model of the library keeps the map from handle to state itself (`host->cores[id - 1]`). Compiled,
a handle is a pointer-sized integer, which is how C passes the pointer. An implementation in C can
use real pointers as handles; relating its pointers to the model's identities is part of showing
that it refines the model, which waits for the implementation's own state to be modelled.

Interactions with the rest of this design:

- **Moves** do not apply: a handle owns nothing (`owns` in CStyle.Moves is false for it), so
  assigning it, storing it or passing it copies it.
- **`const`** changes nothing: `const T *h` is the same handle.
- **References** do not apply: a handle parameter is never written through, so it is passed as
  it is, never as a reference. An out-parameter, `T **out`, is a reference to a handle (see
  "Pointers to pointers").
- **Completing** an incomplete struct later, `struct T { ... };`, is an error rather than turning
  handles back into objects.
- **Layout:** a struct holding handles is a struct holding pointers, as far as the parser can
  tell, so it is a Lean structure (unboxed under the fork) rather than a `struct` with C's layout.

### Pointers to pointers

`T **p` is a parameter only: a reference to the caller's `T *`, as `T *p` written through is a
reference to the caller's `T`. It is how C returns an object through an out-parameter,
`nh_status nh_claim_core(nh_device *device, nh_core **out)`, and how a list is changed through a
link, `insert(&n->next, v)`.

| C | Meaning |
|---|---|
| `*p`, `*p == NULL`, `(*p)->x` | the caller's pointer, whether it is `NULL`, its object's member |
| `*p = q` | the caller's pointer now holds `q`, which moves into it |
| `f(&q)`, `f(&n->next)` | `q` or `n->next` taken out for the call, and the pointer `f` leaves put back |
| `g(p)`, `g` taking a `T **` | the same caller's pointer, passed on |
| `const T **p` | the caller's view (`const T *`), which `*p = v` points at other `const` data |
| `T *const *p` | the caller's pointer, which cannot be assigned but can be written through |

`p` itself is never `NULL` and cannot be stored or returned, so `p == NULL` is an error rather than
a test that would always be false. This is part of an API's contract: a function with an
out-parameter requires its callers to pass a non-`NULL` pointer, and a C caller passing `NULL`
breaks it, as in C it would crash on `*p = q`. An API whose C version checks `out == NULL` and
returns an error code is modelled without that check. `*p` cannot be moved out (`T *n = *p;`),
because the caller gets it back: in C both would point to one object, and here they would be two.
A handle is copied, not moved, so `nh_core *c = *out;` is fine. A `T **` local,
member or result, and `T ***`, have no meaning without addresses of variables, and are errors.

## Layout

A struct keeps C's layout whether or not it has pointer members. A pointer member is 8 bytes at
its C offset, holding a reference to a Lean object. Such a struct can live on the stack, inline in
an array or another struct, or behind a `T *`, like a struct of scalars.

Done in the fork for values: a struct holding pointers is an unboxed value with C's layout,
on the stack, passed by value or by pointer. A heap object, `T.«*»`, is still a Lean constructor
object, whose pointers come before its other members; giving it C's layout is the runtime change
in the last item below. The change, as planned:

- an unboxed struct type records the offsets of its pointer members;
- copying such a struct increments each pointer member's count, and dropping it decrements them,
  as C++ copy constructors and Rust drop code do (ExplicitRC, borrow inference, boxing, EmitC);
- behind a `T *`, the struct is one heap object: Lean's header, a pointer to its type's member
  offsets, then the C layout. This is a new runtime object kind, which freeing, marking objects
  persistent or shared between threads, and `.olean` compaction must handle (`lean.h`,
  `object.cpp`);
- the interpreter keeps such values as objects, as it does for unboxed structs now.

A pointer member points at a Lean object, past its header, not at a C struct. C code given such a
struct over FFI can read its scalars at C's offsets, but not follow its pointers as C pointers.

## Not supported

Each waits for a program that needs it:

- **Shared mutable state:** two pointers through which writes to one object are seen. Lean would
  need `ST.Ref`, which puts functions in a monad.
- **Cycles:** doubly linked lists, and graphs with back edges. If needed, the likely answer is
  typed pools: a fixed array of nodes with integer handles.
- **Writing through a cursor:** `for (p = head; p != NULL; p = p->next) p->value += 1;` writes
  through `p` into nodes that `head` owns. The way to write it is recursion with a reference,
  `void bump(Node *n) { if (n != NULL) { n->value += 1; bump(n->next); } }`, which needs recursion
  in CStyle.
- **Pointer arithmetic,** pointer comparison other than with `NULL` (except between handles), pointers to stack variables
  outside call arguments, `realloc` and `free`.

## What goes away

`heap` functions, `CStyle.Mem`, `Ptr`, the free-list allocator, the memory laws
(`Mem.read_write`, `read_write_disjoint`) and `c_hcall%`/`c_hupdate%`.

## Open questions

- **Heap arrays in struct members** are spelled `T m[]`, C's flexible array member, in any
  position (decided).
- **Returning a heap array** (done). A `T *` function whose `return` gives an array allocation, or
  a variable initialized with one, returns `Array T`, as does one returning what a function that
  returns an array gives, directly or through a variable; its `NULL` is the empty array. `T a[]`
  stays C's spelling only: parameters and struct members, not results or heap locals, which C
  cannot spell so. A `T *p`
  parameter the function subscripts is an array, as `T p[]` is.
- **Heap arrays as parameters.** These are `T a[]` (an array reference, which CStyle already has)
  or `const T a[]`; a `T *` parameter is one object.
- **`free`.** It may come back as a check that the pointer is not used afterwards.

## Plan

1. **CStyle:**
   - `T *` as `Option T`, with Lean's layout until step 3;
   - `malloc`/`calloc`, and `NULL` checks proved under `!= NULL`;
   - the move check and `const` views;
   - remove `Mem` and `heap` functions, moving their tests to the new form.
2. **CStyle:** recursion, for traversals that write and for trees.
3. **Fork:** unboxed structs with pointer members, as in "Layout".
4. **Benchmarks:** a linked list, a tree and a hash table with pointer values, against C.
