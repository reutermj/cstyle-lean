# Compiler changes for C-like performance and control

What Lean's compiler needs for C-style Lean to run like the same code compiled as C, and to give
the control C gives over where values live. Each entry names the gap, the change, and where it
stands. Numbers are `bench/run.py` ratios to C (lower is better; 1.0 is C's speed), under Lean
4.36 ("stock") and the prototype fork (`reutermj/lean4`, branch `unboxed-struct/v4.36.0`, not yet
published). A ratio is the fork's after the change unless noted.

## Done in the fork

| # | Change | Gap it closes | Kernels (stock → fork) | Commit |
|---|---|---|---|---|
| 1 | `@[unboxed_struct]`: a structure of scalars is a value with C's layout, passed in registers or on the stack, nested inline | every struct value is a heap object with reference counting | struct_body 10.5 → 1.0, struct_nested 11.7 → 0.9, struct_bitfield 7.3 → 0.8 | 6b64c64041, c2c6edfa24 |
| 2 | Inline `Float.ofBits`/`toBits` in `lean.h` | a function call per float bit cast | float-heavy struct code ~1.6× | fe109f6c64 |
| 3 | Flatten structure parameters of recursive functions, every level of a nested state | a loop's state is a tuple of boxed scalars: two or more allocations per iteration | int_sum 40 → 1.0, xorshift 12 → 1.0, calls 8 → 1.0 | 4b034bd917, 50d9a537e3 |
| 4 | Contification: a local function whose calls all continue with the same join point becomes a join point | code after an `if` in a loop is a lifted function returning an allocated `ForInStep` | collatz 33 → 1.0, bool_logic 47 → 1.3 | 7328bde603 |
| 5 | Fold `IntN.ofNat`/`IntN.neg` of literals in the mono phase | signed and enum constants are lazily initialized globals, invisible to the C compiler | enum_state 146 → 3.0 | cc858ea466 |
| 6 | Hoist loop-invariant calls: a call at the top of each iteration whose arguments never change runs once | `i < strlen(s)` recomputed per iteration (C hoists it) | strings 362 → 12.9 | 91d0aaa3e1 |
| 7 | Return tuples of scalars unboxed (`Lean.Compiler.UnboxedWords2..8`) | a loop's exit state, or a function's out-parameters, returned as a heap tuple of boxed scalars | out_params 38 → 1.2 | 91d0aaa3e1 |
| 8 | Build `Float.ofBits` of a literal in place instead of extracting it as a closed term | each use of a float constant loads a global through a once-check | float_poly 18 → 1.0 | d7d92695b5 |
| 9 | `@[unboxed_array]`: fixed-size arrays of scalars as values of their elements' bytes, written in place (see below) | a C array is a heap array of boxed elements | a 2 KB `uint64_t` array loop: 29 → 4.2 (hand-written Lean; CStyle does not use it yet) | ef56102ac0 |

Each new pass has an option to switch it off: `compiler.contify`, `compiler.hoistInvariants`,
`compiler.flattenResult`. The fork builds stage2 and passes Lean's test suite (except
`cacheTransfer`, which needs a newer system curl); `tests/compile/c_like_loops.lean` covers 3–7.

Done in CStyle rather than the compiler, but worth knowing about:

- Float literals are emitted as `Float.ofBits` of their bits. Stock Lean computes a literal such as
  `0.5` inside a branch with arbitrary-precision arithmetic on every execution: in a branch on a
  `bool`, the simplifier replaces the literal `true` in `Float.ofScientific 5 true 1` with the
  branch's discriminant, so the term is no longer closed. This is a bug to report upstream; fixing
  it in `simpCtorDiscr` by skipping constructors without fields regresses other code (a
  `match b with | true => true | false => false` no longer compiles to `return b`).
- Nested structs are copied 64 bits at a time (`copyBits`), not byte by byte.

Toolchain findings:

- Lake compiles generated C with the system `cc`, GCC on most Linux machines. GCC does not inline
  `LEAN_EXPORT` functions under `-fPIC` (semantic interposition); Clang does.
  `-fno-semantic-interposition` in `leanc`'s flags would fix it for GCC.
- rules_lean builds mimalloc in the user's compilation mode: in Bazel's default `fastbuild` it is
  unoptimized with its debug checks on, and Lean programs run dozens of times slower. It should be
  built optimized regardless.

## Proposed

### 9. Fixed-size arrays of scalars stored inline (done, ef56102ac0)

**Gap.** A C array `uint32_t a[256]` is a Lean `Array`: a heap object of boxed elements (a
separate heap object each for `uint64_t` and `double`), with a conversion of each index to `Nat`,
two bounds checks and an exclusivity check per access. C keeps it on the stack, indexes it
directly and vectorizes loops over it. array_u32 20×, array_u64 33×, array_structs 41×, matmul4 39×,
sort 4×, switch_vm 5×.

**Change.** A structure marked `@[unboxed_array]`, with one `Array α` field of a scalar `α` and a
proof that its size is a literal `n`, is a value of `n * sizeof(α)` bytes with C's array layout:
```lean
@[unboxed_array] structure U32x256 where
  data : Array UInt32
  size_eq : data.size = 256
```
Its meaning is the `Array`, so proofs about it are proofs about arrays. The compiler:
- lowers its type to a struct of `n * sizeof(α)` bytes, like `[unboxed_struct]`;
- rewrites element reads and writes through the field (`Array.getInternal`/`uget`/`set`/`uset` of
  `a.data`, and `a.data.size`) into a load or store at `i * sizeof(α)`;
- converts, where the field itself is used, by copying the elements into a fresh `Array`, and
  the constructor by copying back, so every program keeps its meaning;
- boxes it, in polymorphic code and the interpreter, to a byte array object, since a constructor
  object holds at most 1023 bytes of scalars.

Values are copied when passed, so writes needed two more things to avoid copying the whole array
on every write (they cost three copies each at first, 26× slower than an `Array`):
- a write whose source is dead afterwards, in the code after it and in the join points it may jump
  to, writes the source itself;
- a join point's array parameter that every jump passes the same function parameter is that
  parameter.

A 2 KB `uint64_t` array updated in a loop: 2190 ms as an `Array`, 316 ms unboxed, 75 ms in C. The
rest is mostly the loop's exit (see 15) and `Nat` index conversions.

**Still to do.** CStyle declaring such a structure per array type it uses (`uint32_t a[256]`) and
indexing it with `uint32_t`/`size_t` directly; arrays as struct members.

### 10. Sum types of scalars stored inline

**Gap.** A `lean union` (an inductive type) is a heap object per value: lean_shape 9×. C-layout
tagged unions avoid this already but are 45× (tagged_shape), from copying variants in and out of
raw storage.

**Change.** An inductive type whose constructors' fields are all scalars is a value: a tag and the
largest constructor's fields, as a C tagged union. `cases` reads the tag; a projection reads the
field at its constructor's offset. Extends `[unboxed_struct]` from one constructor to several.

### 11. Unboxed results of inductive types

**Gap.** Change 7 returns structures of scalars unboxed, but not an `Option` or other inductive
type of scalars: a loop with an early `return` exits with an allocated `Option` (early_exit 2.5×).

**Change.** Return a tag word plus the fields' words, as 7 does for structures; the wrapper
rebuilds the constructor the tag names. Follows from 10.

### 12. Hardware float-to-integer conversion

**Gap.** Lean's float-to-integer conversions saturate and map NaN to zero with comparisons and
branches before the conversion; C's is one instruction (float_cast 3.4×).

**Change.** Convert with the instruction and correct the out-of-range results afterwards
(`cvttsd2si` returns a known sentinel for them), keeping Lean's semantics.

### 13. Large values by reference

**Gap.** Unboxed structs over 16 bytes, and arrays from 9, are passed by value: copied into the
callee and back out. C passes a pointer and updates in place.

**Change.** Pass an unboxed value over a size threshold by pointer: borrowed when the callee only
reads it, and as a destination when it is returned updated (the callee writes the result where the
argument was when the caller's copy is dead, which the compiler knows, since values have no
references to count). This is what makes 9 pay off for large arrays.

### 14. Loops without a call per execution

**Gap.** A loop is a recursive function, called once each time the loop runs. Inside another loop,
the call keeps Clang from unrolling or vectorizing across both (float_newton 4×: C computes four
square roots at once).

**Change.** Emit workers and specializations used only in their module with internal linkage
(`static`) instead of `LEAN_EXPORT`, so Clang inlines them, or compile a recursive function called
once into its caller as a local loop.

### 15. Unboxed tuples of values

**Gap.** Change 7 returns a tuple of scalars unboxed, but a loop whose state includes an unboxed
struct or array, such as `(a, i)` for a loop over an array, still exits by building a heap tuple
with the struct boxed into it: for the 2 KB array loop above, two 2 KB copies and three allocations
each time the loop runs.

**Change.** Represent `Prod`/`MProd` of scalars and unboxed values as an unboxed struct of their
fields wherever they appear, not only as results. The fork's types are lowered by name, one
representation per type; this needs a representation per instantiation (`Prod UInt32 S` and
`Prod Nat Nat` differ), computed from the type arguments in the mono phase.

## Control

C-like control is also about knowing what a function does. Proposed:

- **`@[no_alloc]`**: an error, naming the instruction, when a function's compiled code can allocate,
  for code that must not (an interrupt handler, an inner loop).
- **Layout reports**: `#print_layout T` showing a type's representation (unboxed and its bytes,
  scalar, or object) and its C declaration, so a change of representation is visible in review.
- **`@[export]` with unboxed structs**: a C caller passes and receives them as C structs; the fork
  emits `lean_sstruct_N` today, which a C caller must `memcpy`. Emitting the declared struct type
  would make the ABI the C one.
