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

```sh
docs/compilers/run.sh            # gcc and clang from PATH
docs/compilers/run.sh gcc-14 clang-19
```

It needs Linux (it uses `fork`), and Clang with the AArch64 target for the ARM64 columns. Results
for undefined behaviour are what this build happened to do, and can change with any of the
compiler, its version, the optimization level or the surrounding code.
