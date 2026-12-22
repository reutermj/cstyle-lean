# What GCC and Clang do where C leaves it to them

The programs behind the "GCC and Clang" table in [../core.md](../core.md#gcc-and-clang).

- `runtime.c`: implementation-defined and undefined cases, and unspecified orders of calls, computed
  at run time, each in a child process so a trap shows as its signal. Inputs are `volatile`; the
  `folded_` cases use constants.
- `facts.c`: sizes, signedness, bit-field and packed layout, character constants, read from a
  compiled array, so Clang can report them for ARM64 without an ARM64 machine.
- `run.sh`: builds both with GCC and Clang at `-O0` and `-O2`, and prints a table of the results.
- `fuzz.py`: compares the core with GCC on random functions: integer and floating expressions,
  `?:`, bit-field reads and stores, compound assignments, stores to narrow variables, and calls
  passing pointers to variables, array elements and members that the other arguments read, or
  that a call in another argument is passed. Run
  `docs/compilers/fuzz.py SEED COUNT` from the repository root after `lake build`; it prints each
  function whose answers differ, and how many the core rejects. With `--printed`, it also prints
  the functions as C (`c_source%`) and compares those, compiled by GCC and by Clang.
- `fuzz.py --printed --cerberus --compcert IMAGE` also compares the printed C's semantics
  (`CStyle.CSem`) with two reference semantics of C, run in Docker, on each input the semantics
  covers: Cerberus (`cerberus --exec`), which follows ISO C, and CompCert's interpreter
  (`ccomp -interp`), whose C wraps signed overflow as the semantics does. Where the semantics is
  undefined, both must be too. Cerberus may also be undefined where the semantics has a value, but
  only through signed overflow or a signed left shift of a negative or past its type, which the
  semantics wraps. Any other answer, including a run an oracle fails or that times out, fails the
  script, except Cerberus's known failure on the escape `\?` in a string, which it counts.
  `fuzz.py --self-test` checks these rules on made-up answers; they are checked before every
  comparison too.
  - Cerberus's image is pinned in `fuzz.py` by digest. It is the newest its project published
    (March 2025). Its `cerberus` driver has LP64 x86-64's sizes and a signed `char`, which the
    printed C never uses: it prints `int8_t` and `uint8_t`.
  - CompCert has no published image: build one from `compcert.Dockerfile`, which pins the base image
    and the opam packages (`docker build -t cstyle-compcert -f docs/compilers/compcert.Dockerfile
    docs/compilers`, about 20 minutes). CompCert is under the INRIA Non-Commercial License, which
    allows "educational, research or evaluation purposes" only, so it stays an option of this
    script and out of `./bazel test`.
  - `--record CStyleTest/CSemCerberus.lean` writes the functions Cerberus ran, with its answers, as a
    Lean test that `./bazel test //...` checks without Docker. Re-record it with the command at its
    top when the semantics or the fuzzer changes what it covers. Recording stays a step run by hand,
    not a Bazel target: it needs Docker and the network to pull the image, which a hermetic build
    has neither of.

```sh
docs/compilers/run.sh            # gcc and clang from PATH
docs/compilers/run.sh gcc-14 clang-19
```

It needs Linux (it uses `fork`), and Clang with the AArch64 target for the ARM64 columns. Results
for undefined behaviour are what this build happened to do, and can change with any of the
compiler, its version, the optimization level or the surrounding code.
