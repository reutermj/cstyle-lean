# Compiler changes for C-like performance and control

What Lean's compiler needs for C-style Lean to run like the same code compiled as C, and to give
the control C gives over where values live. Each entry names the gap, the change, and where it
stands. Numbers are `bench/run.py` ratios to C (lower is better; 1.0 is C's speed), under Lean
4.36 ("stock") and the prototype fork (`reutermj/lean4`, branch `unboxed-struct/v4.36.0`, an
investigation, not proposed upstream). A ratio is the fork's after the change unless noted.

## Done in the fork

| # | Change | Gap it closes | Kernels (stock → fork) | Commit |
|---|---|---|---|---|
| 1 | `@[unboxed_struct]`: a structure of scalars is a value with C's layout, passed in registers or on the stack, nested inline | every struct value is a heap object with reference counting | struct_body 10.5 → 1.0, struct_nested 11.7 → 0.9, struct_bitfield 7.3 → 0.8 | 6b64c64041, c2c6edfa24 |
| 2 | Inline `Float.ofBits`/`toBits` in `lean.h` | a function call per float bit cast | float-heavy struct code ~1.6× | fe109f6c64 |
| 3 | Flatten structure parameters of recursive functions, every level of a nested state | a loop's state is a tuple of boxed scalars: two or more allocations per iteration | int_sum 40 → 1.0, xorshift 12 → 1.0, calls 8 → 1.0 | 4b034bd917, 50d9a537e3 |
| 4 | Contification: a local function whose calls all continue with the same join point becomes a join point | code after an `if` in a loop is a lifted function returning an allocated `ForInStep` | collatz 33 → 1.0, bool_logic 47 → 1.3 | 7328bde603 |
| 5 | Fold `IntN.ofNat`/`IntN.neg` of literals in the mono phase | signed and enum constants are lazily initialized globals, invisible to the C compiler | enum_state 146 → 3.0 | cc858ea466 |
| 6 | Hoist loop-invariant calls: a call at the top of each iteration whose arguments never change runs once | `i < strlen(s)` recomputed per iteration (C hoists it) | strings 362 → 12.9 | 91d0aaa3e1 |
| 7 | Return tuples of scalars unboxed (first as words, `UnboxedWords2..8`; now 15's typed tuples) | a loop's exit state, or a function's out-parameters, returned as a heap tuple of boxed scalars | out_params 38 → 1.2 | 91d0aaa3e1 |
| 8 | Build `Float.ofBits` of a literal in place instead of extracting it as a closed term | each use of a float constant loads a global through a once-check | float_poly 18 → 1.0 | d7d92695b5 |
| 9 | `@[unboxed_array]`: fixed-size arrays of scalars as values of their elements' bytes, written in place (see below) | a C array is a heap array of boxed elements | array_u64 33 → 4.2, array_u32 20 → 8.5, array_double 4.6 → 2.3 | ef56102ac0 |
| 15 | Return tuples of scalars and unboxed values in `Lean.Compiler.UnboxedTuple2..8`, laid out from their fields' types; extract struct-typed closed terms other than constructors (see below) | a loop carrying an unboxed array or struct exits through a heap tuple, boxing the value | matmul4 35 → 27, sort 5.8 → 3.5, struct_mixed 2.8 → 1.5, struct_arraymember 9.2 → 7.0 (fork before → after) | 25c719d0d2 |
| 17 | Return only the parts of a result its callers read (`_live` workers), following declarations that return the result as their own | a loop over a 2 KB array returns its finished counter too, a pair over the tuple limit, so the array was boxed | array_u64 4.1 → 3.5, array_u8_grid 5.5 → 3.4 (fork before → after) | f225b3eb24 |
| 13 | Pass and return structs over 16 bytes by pointer; a caller copies an argument only if it still uses it (see below) | C's ABI copies a large struct into a callee and back out on every call | array_u64 3.5 → 2.6, array_u32 6.3 → 4.5, struct_arraymember 7.9 → 4.4, struct_mixed 1.5 → 0.9 | 17ce949e06 |
| 18 | Read struct-typed constants in place, as C reads a `static const` table, and extract projections of them | a loop reading a constant table copied it from its global every iteration | matmul4 20 → 9.3 | e81e7540eb |
| 19 | `[unboxed_array]` elements that are `[unboxed_struct]`s (`uarrGetS`/`uarrSetS`); a join point's struct parameter shares one C variable with the value every jump passes it (see below) | an array of structs is a heap `Array` of boxed structs; a loop body copied its whole array at each join point | array_structs 41 → 2.1 (with CStyle eda4293), sort 2.65 → 1.8 | 357899e134 |
| 20 | `inline_if_reduce` unrolls recursion on a `Nat` literal below `maxRecInlineIfReduce`, as simp already reduces `cases` on one | a C tagged union's variant was copied into its storage by a `copyBits` loop over `Nat` offsets, with literal arguments but never unrolled | tagged_shape 28.6 → 0.94 (with CStyle 23b2243, which bounds the copy by words) | 66d33d2402 |
| 21 | A result returned through `_ret` shares the C variable of a dead argument of its type; struct copies use `__builtin_memcpy` | a loop's updated array was copied back each outer iteration; under `_FORTIFY_SOURCE` (Bazel's optimized builds) `memcpy` is a checked call that stopped Clang from vectorizing array loops | array_u32 4.5 → 1.0, array_u64 2.6 → 0.97, array_double 2.0 → 1.0, array_structs 2.1 → 1.3, matmul4 9.2 → 6.2 | b02616f7c1 |
| 22 | By-pointer parameters a function never writes take a caller's value without a copy (dad33405ba) | a buffer passed to a loop that only reads it was copied first whenever the caller used it afterwards | array_u8_grid 3.2 → 2.2, matmul4 6.2 → 4.0 | dad33405ba |
| 11 | `Option` results of a scalar as a tag and a value; leaves of any scalar representation; inline wrappers left to inlining; NaN tested inline in float conversions | an early `return` in a loop exited through a heap `Option`; FlattenParams' wrapper got a worker of its own, called with the state boxed; a call per float-to-int conversion | early_exit 2.5 → 1.0, float_newton 3.3 → 1.0, array_param 6.6 → 1.1, float_cast 3.4 → 1.6, strings 11.6 → 1.5 (with CStyle 2f83c36, 82c8ff1) | d6fee25bf6 |
| 23 | A struct a constructor builds and returns is built in `*_ret`; a struct passed back to a loop parameter shares its C variable | a loop's result tuple was built in a local and copied to `_ret`; the back edge copied the updated array into the parameter | sort 2.06 → 0.93, struct_small 1.9 → 0.97 | baba3fee53 |
| 24 | A struct over 16 bytes rebuilt from one that is dead afterwards is built in its C variable, writing only the changed fields | `{ s with f := v }` zeroed a new struct and copied every field | struct_arraymember 4.6 → 2.8 (with CStyle e8ac437: typed structs hold array members as fixed arrays) | e34dae1198 |
| 26 | `@[c_call strnlen]`: calls to a function of a byte array and a bound compile to C's `strnlen` on the array's bytes, stating its result ≤ the bound for Clang; hoisting takes literal arguments as invariant (see below) | `strlen` was a byte loop where C calls libc's vectorized one; `strnlen s 44` stayed in the loop, its `44` being a let | strings 1.6 → 1.43 (with CStyle's `CArray.strnlen`) | 6042140036 |
| 12 | Float-to-integer conversions clamp with compare-selects, convert, and select 0 for NaN, without branches | the saturating conversion's branches kept Clang from vectorizing a loop converting floats | float_cast 1.64 → 1.2 | ec68884a63 |
| 27 | In-out results: a result field of a by-pointer parameter's type is left in the parameter's storage, and a caller projecting it reads it there (`InOutResult`, recorded for other modules); an element write `a[i].f = v` writes only the changed fields | a loop returned its updated array in a tuple, copied in by the callee and back out by the caller on every call; an element update rebuilt and stored the whole struct, which blocked vectorization | array_structs 1.85 → 1.0, strings 1.43 → 1.14 | 3308ce9e8c |
| 28 | Closed terms of `[unboxed_array]` types from 33 bytes, run by the interpreter while compiling, are `static const` data | a table computed from constants was filled in when first read, behind a check Clang cannot see through, so it could not fold the values as it folds C's | matmul4 2.3 → 1.57 (with CStyle 95ad6d9) | d7c08ba88d |
| 29 | Loops are `always_inline` into their callers (not into boxed wrappers, nor loops calling each other) | Clang optimized a loop's function before inlining it, without its start (`i = 0`, a constant table), and folds made then kept the inlined loop from being unrolled | matmul4 1.57 → 0.84, switch_vm 1.7 → 1.63; libleanshared +0.4% | 49765514f9 |
| 30 | An array member projected from a struct rebuilt in place, written in place and put back at its offset, is the struct's field itself | `s.h[j] = v` copied the array out of the struct and back per write, a wide load after narrow stores | struct_arraymember 2.9 → 0.89 (with CStyle 011be45) | 3184d212fb |
| 32 | `lean_float_of_bits` canonicalizes NaN on the bits, an integer compare and select, before they become a float | the float NaN test and blend sat in the vector unit on the way to every use of a bit-cast float | union_pun 1.37 → 1.0 | 0b80f34a91 |
| 33 | `c_call` also lowers `memcmp` and `strncmp` of byte arrays, the bound clamped to the arrays and the sign made -1, 0 or 1 | (CStyle's `memcmp`/`strncmp`, 98775fa) | | 8f1adf8818 |
| 34 | `Bool` parameters are `_Bool` in C, and a test against tag 0 is `!x` | a loop's toggled `Bool` reached Clang as a byte compared with 0, which it did not merge with the index's parity as it does C's `bool` | bool_logic 1.48 → 1.0 | ca2f5f5c78 |
| 35 | Local struct variables of 16 bytes or more are `_Alignas(16)`, as C aligns local arrays; the type stays 8-aligned | a vectorized loop over an 8-aligned array loaded with separate `movdqu` instead of folding aligned loads into its operations | array_param 1.10 → 1.0 | f1057cc566 |
| 36 | `[unboxed_struct]`s may hold objects: the struct type records the words that do (`lcStruct T n a objs`); `inc`/`dec` apply to each, reading one is borrowed from the struct, storing one consumes it; boxed, they are the constructor's object fields | a C struct with a pointer member could only be a heap object | (CStyle's structs with pointers are C-layout values) | 807ab85363 |
| 37 | A result of scalars and objects, such as `(found, list)`, is an unboxed tuple holding the objects | each call, and each level of a recursion rebuilding it, allocated the pair | hashtab 2.0 → 1.29, tree 1.18 → 0.97 | 80a196e894 |
| 25 | An element write of an `[unboxed_array]` field makes the struct at once (`uarrSet`), whose field the written array is | after `proj[0] (S.mk d)` simplified to `d`, a read following a write was of a plain `Array`, converted from and back to the struct on every iteration | (needed by CStyle's proved accesses, fdf2750) | fae1d8d3a3 |

Each new pass has an option to switch it off: `compiler.contify`, `compiler.hoistInvariants`,
`compiler.flattenResult`, `compiler.liveResult`. The fork builds stage2 and passes Lean's test suite (except
`cacheTransfer`, which needs a newer system curl); `tests/compile/c_like_loops.lean` covers 3–7.

Done in CStyle rather than the compiler, but worth knowing about:

- Float literals are emitted as `Float.ofBits` of their bits. Stock Lean computes a literal such as
  `0.5` inside a branch with arbitrary-precision arithmetic on every execution: in a branch on a
  `bool`, the simplifier replaces the literal `true` in `Float.ofScientific 5 true 1` with the
  branch's discriminant, so the term is no longer closed. This is a bug to report upstream; fixing
  it in `simpCtorDiscr` by skipping constructors without fields regresses other code (a
  `match b with | true => true | false => false` no longer compiles to `return b`).
- Nested structs are copied 64 bits at a time (`copyBits`), not byte by byte.
- Fixed arrays read and written out of bounds give the default and the array unchanged directly,
  not through `get`/`set` with a `Nat` index, which built an `Array` in every loop body (6937018,
  item 16): array_u8_grid 6.7 → 3.5.
- Array accesses whose index the program bounds skip the check, as C's do (fdf2750, 4960c22):
  each condition of an `if` or loop is a hypothesis where it holds, a `for` loop's variable that
  starts at a literal and steps by one is bounded below by it, and an access tries `c_bounds`
  (`simp` to `Nat`, `omega`) on the index, over the local definitions it uses. A proved access
  uses `getUP`/`setUP`/`modifyUP`, which take the proof; otherwise the checked accessor. The
  proof is a theorem over plain variables, proved in an empty context, since the loop's state
  is `let`s the tactics would unfold. array_u8_grid 2.2 → 1.0, matmul4 3.9 → 2.25 (its
  remaining gap is item 14: C unrolls the 4-step loops). Masked indices (`i & 7`) are proved
  too, through a simproc turning `x &&& (2^k - 1)` into `x % 2^k` (fac0a10).
- A C array parameter `T x[]` takes any `CArray` storage, with instances for `Array` and each fixed
  array, so a caller passes its fixed array as it is and Lean specializes the callee for it
  (4b82c29): array_param 19.6 → 7.1.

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

A 2 KB `uint64_t` array updated in a loop: 2190 ms as an `Array`, 316 ms unboxed at first, 195 ms
after 13, 16 and 17, 75 ms in C.

CStyle uses them for local arrays of scalars, declaring a structure per element type and length a
module uses, and indexes them with `USize` when the C index is `uint8_t` … `uint32_t` or `size_t`
(802293c, f2d8bdf): array_u64 33 → 4.2, array_u32 20 → 8.5, array_double 4.6 → 2.3, and with the
changes after it 2.7, 4.6 and 2.0. Arrays as struct members are still bits in words, and arrays of
structs are `Array`s of boxed structs (array_structs 41×): element kinds are scalars only.

### 10. Sum types of scalars stored inline (not needed for C)

A `lean union` is a Lean inductive by design, and costs what the same Lean type costs: it is not
measured against C. A tagged union in C, an enum and a union in a struct, has C's layout
already; its gap was the copy of variants into raw storage, closed by 20.

An inductive type whose constructors' fields are all scalars could be a value (a tag and the
largest constructor's fields, extending `[unboxed_struct]` to several constructors), which would
speed up Lean code generally, and is what 11 builds on.

### 11. Unboxed results of inductive types (done for `Option`, d6fee25bf6)

**Gap.** Change 7 returns structures of scalars unboxed, but not an `Option` or other inductive
type of scalars: a loop with an early `return` exits with an allocated `Option` (early_exit 2.5×).

**Change.** Return a tag word plus the fields' words, as 7 does for structures; the wrapper
rebuilds the constructor the tag names. `do` notation builds these for C's `return` inside a loop,
so C code pays for them.

### 12. Hardware float-to-integer conversion (done, ec68884a63)

**Gap.** Lean's float-to-integer conversions saturate and map NaN to zero with comparisons and
branches before the conversion; C's is one instruction (float_cast 3.4×).

**Change made.** `lean.h` clamps with compare-selects (`maxsd`/`minsd`, which take a NaN to the
lower bound), converts, and selects 0 for a NaN; a bound a double cannot hold exactly (2^63, 2^64)
is selected after converting the largest double below it, and `Float32` widens to double, exactly.
Checked against the old definitions on every bound and 60M random inputs. The loop now
vectorizes; the remaining 1.2× is the clamping C's undefined behaviour skips.

### 13. Large values by reference (done, 17ce949e06)

**Gap.** Unboxed structs over 16 bytes, and arrays from 9, were passed by value: copied into the
callee and back out. C passes a pointer and updates in place.

**Change made.** A Lean function takes a struct parameter over 16 bytes as a pointer, whose name
stands for what it points to (`#define x (*xref)`), so its body is unchanged and may write it in
place; a result over 16 bytes is written through a `_ret` pointer passed first. A caller passes
its variable's address, or a copy's when it, or a variable sharing its C variable through an
in-place write, is used after the call. Extern and exported functions keep their C types, and the
interpreter calls boxed versions, so neither sees the convention. 16 bytes rather than 64: the
40-byte state of struct_arraymember went 7.9 → 4.4 with it, struct_mixed 1.5 → 0.9; struct_body
and struct_nested lose a few percent (1.0 → 1.07), since Clang keeps fewer fields in registers
behind a pointer.

### 14. Loops without a call per execution (done, 49765514f9)

**Done.** Loops are `always_inline`, which Clang applies before optimizing anything, so a loop
is simplified knowing its start, as C's is in its function (matmul4 0.84×). Emitting functions
other modules cannot reach as `static` instead does not work: Lean reuses specializations across
modules, so no declaration of a module is known to be unreferenced by others (the link failed).
Inlining only into other loops did not help (matmul4 stayed 2.3×): the start is in the
non-loop caller.

**Before.** Clang does inline most loop functions into their callers and unrolls them (matmul4's
`q` loop is straight-line code); the constants a function reads are initialized once on entry
rather than tested at each read (8c2784658f). What it does not inline is a loop function with
several callers in the C file: besides the caller that runs, the full-result versions of other
loops (`_ret`, kept for other modules) and wrappers call it. Marking functions with one caller
`always_inline` reached few of them and slowed strings (1.6 → 2.4), so it was reverted. Emitting
only the versions something calls, with internal linkage for those other modules cannot reach,
would leave one caller and let Clang decide.

**Original note.**

**Gap.** A loop is a recursive function, called once each time the loop runs. Inside another loop,
the call keeps Clang from unrolling or vectorizing across both (float_newton 4×: C computes four
square roots at once).

**Change.** Emit workers and specializations used only in their module with internal linkage
(`static`) instead of `LEAN_EXPORT`, so Clang inlines them, or compile a recursive function called
once into its caller as a local loop.

### 15. Unboxed tuples of values (done for results, 25c719d0d2)

**Gap.** Change 7 returned a tuple of scalars unboxed, as words, but a loop whose state included an
unboxed struct or array, such as `(a, i)` for a loop over an array, still exited by building a heap
tuple with the value boxed into it.

**Change made.** `Lean.Compiler.UnboxedTuple2..8 (α β …)` are structures declared in `Init` (the
compiler cannot declare types while compiling). Their representation is computed per instantiation
from the type arguments: a C struct of the fields at their alignments when every field is a scalar
or unboxed value, else an object. A function whose result is nested `Prod`/`MProd` of such values
returns them in one, of any of their types, with no conversion to words. What it took:
- Tuples over 1023 bytes stay boxed: a tuple is boxed, and kept by the interpreter, as a constructor
  object, whose scalars the runtime limits to `LEAN_MAX_CTOR_SCALARS_SIZE`.
- The interpreter keeps an unboxed array as a byte array object, not constructor scalars, so it
  copies arrays in and out of tuples with two runtime functions (`lean_uarr_of_scalars`,
  `lean_uarr_write_scalars`).
- Struct-typed closed terms were never extracted, on the theory that a struct is cheaper to build
  than to read. Once a loop returned its arrays unboxed, specialization copied matmul4's whole
  initialization loop into its innermost loop (339× C). Now only constructors and projections stay
  in place; other struct constants are globals read through `lean_struct_once`.

**Still missing.** Tuples are unboxed only as results. A `Prod` passed as an argument or stored is
flattened (3) or stays an object; unboxing it wherever it appears needs the same per-instantiation
representation for `Prod` itself, which every pattern match and projection on it would follow.

### 16. Index checks without a `Nat` fallback (done in CStyle, 6937018)

**Gap.** Reading `a[i]` with a `USize` index compiled to the in-place read when `i < n` and,
otherwise, to `Array`'s out-of-bounds path: the index converted to a `Nat`, the whole array rebuilt
as an `Array` (`lean_uarr_to_array`), and `lean_array_get` returning the default. The path never
runs in a correct program, but it sat in every loop body.

**Change made.** It came from CStyle's `getU`/`setU`, which fell back to `get`/`set` with
`i.toNat`; they now give what those give out of bounds directly. No compiler change was needed.
Proved-in-bounds accesses could drop the check altogether.

### 17. Results only as far as they are read (done, f225b3eb24)

**Gap.** A loop returns its whole state, including a counter no caller reads. For a loop over a
2 KB array the pair was over the tuple limit of 15, so the array came back boxed.

**Change made.** FlattenResult finds which leaves of a result the calls in the same batch read,
through projections and `cases`, and following a declaration that returns the result as its own
(such as FlattenParams' inline wrapper). When some are unread, those callers call a `_live` worker
returning only the rest; one remaining value is returned as itself, with no size limit. The full
worker stays for callers in other batches or modules.

### 18. Constant tables read in place (done, e81e7540eb)

**Gap.** A struct or array constant was read by copying it out of its global. Specialization copies
a ground value's computation into each specialization, so matmul4's matrix, computed from literals,
became a 256-byte constant copied in its innermost loop.

**Change made.** A variable bound to a struct-typed closed term names the global (`#define`),
after its lazy initialization, as C reads a `static const` table. In-place element writes and
by-pointer arguments copy it first, so the constant never changes. A projection of a closed struct
is a closed term of its own. Passing such values to specializations as parameters instead was
worse (matmul4 20 → 32): the loops it specialized lost their flattened state.

### 19. Arrays of structs, and arrays through join points (done, 357899e134)

**Gap.** `[unboxed_array]` took scalar elements only, so `struct Pt pts[64]` stayed an `Array` of
boxed structs (array_structs 41×). And once it was unboxed, the loop body (a read, a branch on the
index, a write, another branch) passed the 512-byte array through a chain of join points,
assigning it at every jump: 93×.

**Change made.** Element kind 6 is an `[unboxed_struct]`, read and written in place by `memcpy`
like a scalar (`uarrGetS`/`uarrSetS` take the element's size for the interpreter, which copies
between the byte array and the element's boxed constructor object). EmitC joins a join point's
struct parameter and the value every jump passes it into one C variable when the join point's body
does not otherwise use that value: union-find over these edges, each class named after its
function parameter or its join point parameter whose scope holds the others, the rest not declared
and the jumps' assignments to themselves dropped. CStyle declares fixed arrays of typed structs
(eda4293).

### 26. C library calls for functions Lean defines (done for `strnlen`, 6042140036)

**Gap.** `strlen` over a `char` array was a Lean loop, a byte at a time; C calls libc's, which
reads a word or a vector at a time. Binding libc with `@[extern]` does not reach CStyle's arrays:
under stock Lean a fixed array is an `Array` of boxed bytes, and the fork passes an unboxed array
to an extern function as a struct copy. Only the compiler knows where the bytes are.

**Change made.** `@[c_call f]`, for `f` in a fixed list of C library functions whose results are
exactly specified and read only what a length bounds (`strnlen` so far: not `strlen`, which reads
until it finds a zero), makes EmitC compile calls to the definition to `f` on the array's bytes.
The definition is still the meaning: it is compiled as usual, for the interpreter and callers it
does not reach, and `f` computing the same is trusted as an `@[extern]` is. CStyle gives
`CArray` a `strnlen` method, `strnlenBy` over its elements, which fixed arrays of bytes implement by
a `c_call` function when the compiler has the attribute (`strlen(s)` is `strnlen` bounded by the
size, and `strnlen(s, n)` is available to C code). `CStyleTest/Libc.lean` checks it against
`strnlenBy` on every zero position, none, and bounds below, at and past the size.

Two compiler changes came with it. The call's result is stated to be at most its bound
(`__builtin_unreachable` otherwise), which lets Clang drop the array's index check in a loop
bounded by it: the loop went from 3.0× to vectorized. And invariant hoisting (6) treats literals
bound before a call as invariant, copying them into the wrapper: `strnlen s 44` stayed in the loop
because its `44` was a let.

What remained of strings (1.43×) was not `strnlen` but CStyle: passing an array on to a call
counts as writing it, so `count(c, s)`, whose `strlen(s)` passes `s` on, returned `s` with its
result, and the caller copied the array around each call. The C library's read-only functions
(`strlen`, `strnlen`, `memcmp`, `strncmp`) no longer count: strings 0.88×.

### 31. Results since: what is left

All kernels are within 1.25× of C. What remains, each looked at:

- **bool_logic (1.0×, item 34).** LLVM's IndVarSimplify merges C's toggled `flip` with the
  index's parity, after which the loop unrolls without branches. Ours was a byte compared with 0,
  which it does not merge: a `_Bool` parameter tested with `!` is.
- **switch_vm (0.9×).** Its 1.46× came from opcodes fixed at compile time: C unrolled the 16
  steps and resolved every `switch`, leaving no interpreter, while Clang folded ours into bit tests
  on `pc`. Real interpreters run bytecode they are given, so the kernel now makes its 64 opcodes
  at run time from `n`, and measures dispatch. The pattern that does recur in C, a constant table
  read by a fixed-count loop, is `sha256` (0.95×), over its 64 round constants.
- **union_pun (1.0×, item 32).** All of its 1.37× was NaN canonicalization (1.0× without it);
  done on the bits instead, it costs nothing measurable.
- **int_narrow (1.22×).** Instruction order on Zen 4, not work. Both builds are bound by the
  loop's dependency chains (`perf`: no frontend or backend stalls; C 18 instructions in 4.5
  cycles per iteration, ours 15 in 5.6). C's own assembly with its one sign extension of `c`
  moved after the add that follows it runs at 389 ms to its 330; with `c` unsigned, dropping the
  extension, at 397. Our loop is that second form. Which order of the same instructions schedules
  well is not something the generated C controls, as with sort's branch layout.
- **float_cast (1.2×).** The saturation Lean defines (item 12).
- **sort (0.9–1.25×).** Branch layout: the same instructions run at 0.73× of C with
  `-mbranches-within-32B-boundaries`; which build is slower depends on where the inner loop's
  jumps fall. Ratios within ~15% of each other are not distinguishable by this harness.

## Structural limits

What CStyle cannot work around however it translates C, because it comes from Lean's language,
compiler or runtime. Each needs a change there (the numbers above), or is a cost of Lean's
semantics that only proofs can remove.

**Representation: everything composite is a heap object.** Lean has no value types besides scalars:
a structure, tuple, array, `Option` or inductive is a reference-counted heap object, and every
scalar inside one is boxed (a separate heap object for `UInt64`, `Float`, `USize`). CStyle can
choose which Lean type a C type becomes, but every choice other than a single scalar allocates.
Only the compiler can keep a value on the stack (1, 7, 9, 15 for results, 13 by pointer; still
missing: tuples anywhere else (15), the `Option` of an early return (11)).

**Types are lowered by name, not by instantiation.** The compiler gives each type name one
representation, so `Prod UInt32 UInt32` cannot be a value while `Prod Nat Nat` stays an object, and
the mono phase erases numeric type arguments, so `FixedArray UInt32 256` cannot carry its length.
CStyle works around the second by declaring a type per array length; 15 gives `UnboxedTuple2..8`
a representation per instantiation, which `Prod` itself would need too. Compilation also cannot
declare new types, which is why unboxed results use the fixed `UnboxedTuple2..8`.

**Purity: no mutation, so values are copied unless the compiler proves otherwise.** C mutates in
place and passes pointers; Lean returns new values. In-place update then depends on the compiler:
for heap objects, a dynamic check that the object is unshared; for values, a proof that the old
value is dead (done for array element writes). A large value passed to a function is copied in and
out where C passes a pointer, unless the compiler passes it by pointer itself (13). Pointer
out-parameters become returned tuples (7, 15).

**Loops are recursive functions over a state tuple.** `do` notation turns a loop into a function
taking and returning all its mutable variables as nested tuples, and code after an `if` into a local
function. The compiler has to undo each of these (3, 4, 7) before C's shape returns, and a loop run
inside another loop is a call each time, which keeps Clang from fusing or vectorizing them (14).
Lean's compiler does none of the loop optimizations C compilers rely on (invariant hoisting was
added as 6); everything else is left to Clang seeing through the generated C.

**Defined behaviour where C has undefined behaviour.** Lean defines what C leaves undefined: signed
overflow wraps, division by zero gives 0, shifts are taken modulo the width, a float converted to an
integer saturates (NaN to 0), an array index out of bounds reads a default and writes nothing.
Each costs a check or forgoes an optimization C compilers make by assuming the case cannot happen
(signed overflow lets Clang widen loop counters and vectorize). Removing a check needs a proof that
it cannot fail, such as a bounds proof for an index; a compiler can only make the checks cheaper
(12).

**Floats are their model's.** Lean's proofs about floats treat every NaN as the canonical one, and
the runtime canonicalizes NaN whenever it converts a float to or from its bits, which a struct of
floats stored as bits does on every access: compare-and-select instructions C does not have.
Storing floats as `Float` fields of an unboxed struct (1) avoids the conversions; the semantics
stay.

**Recursion needs termination proofs.** A C function calling itself would be a `partial def` in
Lean, which proofs cannot unfold, or need a termination measure CStyle cannot infer, so CStyle does
not support recursion.

**Module visibility.** Under Lean's module system a public function's body, which CStyle exposes so
that other modules' proofs can unfold it, cannot refer to a private definition, so a public C
function cannot call a `static` one. Exposing less, or making `static` functions public, changes
what proofs can see or what names collide; this needs a decision in Lean or in CStyle's model of
linkage.

**Compile time.** Proofs that each struct's members behave like fields are checked when the struct
is declared: O(n²) lemmas for n members. Not a run-time cost, but it is what structs cost in Lean.

## Control

C-like control is also about knowing what a function does. Proposed:

- **`@[no_alloc]`**: an error, naming the instruction, when a function's compiled code can allocate,
  for code that must not (an interrupt handler, an inner loop).
- **Layout reports**: `#print_layout T` showing a type's representation (unboxed and its bytes,
  scalar, or object) and its C declaration, so a change of representation is visible in review.
- **`@[export]` with unboxed structs**: a C caller passes and receives them as C structs; the fork
  emits `lean_sstruct_N` today, which a C caller must `memcpy`. Emitting the declared struct type
  would make the ABI the C one.
