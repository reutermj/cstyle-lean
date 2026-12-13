# cstyle-lean

C syntax for Lean 4 (`CStyle/`), with proofs that structs with C's layout behave like records
(`CStyle/Laws.lean`).

## Building

- `lake build`: the library and the compile-time tests (`#guard`s and theorems in `CStyleTest/`).
- `./bazel test //...`: also the C layout and FFI tests. `./bazel` is the checked-in bazelisk.
- `./bazel run //:gazelle` after changing imports. Hand-written targets in BUILD files are kept.
- Both builds must pass before committing.

## Commits

- Commit on `main` and push directly.
- Subject: imperative, under 72 characters, with a type prefix: `feat:`, `fix:`, `docs:`,
  `refactor:`, `test:`, `chore:`.
- Body, when the change needs it: a few sentences on why, and anything a reviewer could not infer
  from the diff (alternatives rejected, limitations). Wrap at 80 columns.

## Code

- For API work (specs with model parameters, properties, proofs), follow
  [docs/writing-an-api.md](docs/writing-an-api.md).
- Comments say why; doc comments say what. No `sorry`, and no `implemented_by` or axioms in
  `CStyle/`: what runs is what the proofs are about.
- C library calls go through the compiler's `@[c_call]` on a function whose Lean definition says
  what it computes, never `@[extern]`. Only functions with exact, locale-free results that read
  at most a length they are given (the `n` variants: `strnlen`, not `strlen`), each checked
  against its definition in `CStyleTest/Libc.lean`.
