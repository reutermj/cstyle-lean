#!/usr/bin/env python3
"""Measures how long Lean takes to compile C-style code, against a recorded baseline.

Compiles generated C-style files at a few sizes, each test module and each library module, and
counts the user-space instructions `lean` executes (with `perf stat`). Instruction counts hardly
move with machine load, unlike wall time. Generated cases are reported above an empty file's
cost, so they measure the C-style code alone.

  bench/compile_time.py               report each case against bench/compile_time.tsv
  bench/compile_time.py --check       also fail on a case over its baseline by more than 10%,
                                      or on a case marked linear that grows faster than linearly
  bench/compile_time.py --record      re-record bench/compile_time.tsv
  bench/compile_time.py --only array  only the cases whose name contains "array"

Run `--check` before committing a change to how C-style code elaborates or to the library's
proofs, and `--record` when a change makes compile time better, or worse on purpose, saying in
the commit by how much. It takes under a minute on four cores. Instruction
counts need `perf` (Linux, with `kernel.perf_event_paranoid` at 2 or less): without it, this
reports wall time, which depends on the machine and its load, and fails only on a file that does
not compile. Counts differ a little between machines and Lean versions, so re-record the baseline
on the machine that checks it, from the commit before your change. It is not part of
`./bazel test` for the same reason.

It runs `lake build` first, since files compile against the built library and load its native
code, which Lake precompiles.
"""
import argparse
import glob
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASELINE = os.path.join(ROOT, "bench", "compile_time.tsv")
# How far over its baseline a case may go before --check fails.
TOLERANCE = 0.10
# Below this many billion instructions over baseline, a difference is noise, not a regression:
# small cases cost well under a billion.
FLOOR = 0.05
# The largest growth exponent between a linear case's two largest sizes: cost ~ size^exponent.
# A linear case measures about 1.0; a quadratic one 2.0.
LINEAR_EXPONENT = 1.25
# The toolchain's `lean`, from Lake.
LEAN = "lean"

HEADER = """module
public import CStyle
meta import CStyle
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""


def nest(n, ops, vs):
  e = vs[0]
  for i in range(n):
    e = f"({e} {ops[i % len(ops)]} {vs[(i + 1) % len(vs)]})"
  return e


def rnest(n, ops, vs):
  e = vs[0]
  for i in range(n):
    e = f"({vs[(i + 1) % len(vs)]} {ops[i % len(ops)]} {e})"
  return e


def lines(n, f):
  return "".join(f(i) for i in range(n))


def api(n):
  """A spec of n functions over a small model, an implementation of it in static variables, and
  the proofs that it refines the spec."""
  spec = lines(n, lambda i: f"""
export uint32_t op{i}<model *m>(uint32_t x) {{
  m->v{i % 4} += x + {i};
  return m->v{(i + 1) % 4};
}}
""")
  impl = lines(n, lambda i: f"""
implements uint32_t op{i}(uint32_t x) {{
  s{i % 4} += x + {i};
  return s{(i + 1) % 4};
}}
""")
  proofs = lines(n, lambda i: f"""
refines op{i} with abs, inv by
  simp [op{i}, op{i}.impl, abs, inv, model.ext_iff]
""")
  return f"""open CStyle.Ext.Api

typedef struct {{
  uint32_t v0;
  uint32_t v1;
  uint32_t v2;
  uint32_t v3;
}} model;

model new_model(void) {{
  model m = {{ 0 }};
  return m;
}}
{spec}
static uint32_t s0 = 0;
static uint32_t s1 = 0;
static uint32_t s2 = 0;
static uint32_t s3 = 0;
{impl}
model abs(void) {{
  model m = {{.v0 = s0, .v1 = s1, .v2 = s2, .v3 = s3}};
  return m;
}}

bool inv(void) {{
  return true;
}}

refines initially new_model with abs, inv by
  decide
{proofs}"""


def long_file(n):
  """Many functions of the size people write: a loop, a branch, a call to the one before."""
  return "uint32_t g0(uint32_t a) { return a; }\n" + lines(n, lambda i: f"""
uint32_t g{i + 1}(uint32_t n) {{
  uint32_t s = {i};
  for (uint32_t k = 0; k < n; k += 1) {{
    if (k % 3 == {i % 3}) s += g{i}(k);
    else s ^= k * {i + 2};
  }}
  return s;
}}
""")


# Name: (generator, sizes, linear). A linear case's cost should grow in proportion to its size;
# --check fails if it grows faster. The others are known to grow faster today, and are checked
# against their baseline only.
CASES = {
  "stmts u32": (lambda n: "uint32_t f(uint32_t a, uint32_t b) {\n  uint32_t x = a;\n"
                + lines(n, lambda i: "  x = x * 3 + b;\n") + "  return x;\n}\n", [20, 40, 80], True),
  "locals": (lambda n: "uint32_t f(uint32_t a) {\n  uint32_t x0 = a;\n"
             + lines(n, lambda i: f"  uint32_t x{i + 1} = x{i} + 1;\n")
             + f"  return x{n};\n}}\n", [20, 40, 80], True),
  "ifs": (lambda n: "uint32_t f(uint32_t a) {\n  uint32_t x = a;\n"
          + lines(n, lambda i: f"  if (a == {i}) {{ x += {i}; }}\n") + "  return x;\n}\n",
          [20, 40, 80], True),
  "early returns": (lambda n: "uint32_t f(uint32_t a) {\n"
                    + lines(n, lambda i: f"  if (a == {i}) return {i + 7};\n")
                    + "  return 0;\n}\n", [20, 40, 80], True),
  "switch cases": (lambda n: "uint32_t f(uint32_t a) {\n  uint32_t x = 0;\n  switch (a) {\n"
                   + lines(n, lambda i: f"  case {i}: x = {i + 5}; break;\n")
                   + "  default: break;\n  }\n  return x;\n}\n", [20, 40, 80], True),
  "switch returns": (lambda n: "uint32_t f(uint32_t a) {\n  switch (a) {\n"
                     + lines(n, lambda i: f"  case {i}: return {i * 7 + 1};\n")
                     + "  default: return 0;\n  }\n}\n", [20, 40, 80], True),
  "expr left u32": (lambda n: f"uint32_t f(uint32_t a, uint32_t b) {{ return {nest(n, '+*^', ['a', 'b', '3'])}; }}\n",
                    [20, 40, 80], True),
  "expr right u32": (lambda n: f"uint32_t f(uint32_t a, uint32_t b) {{ return {rnest(n, '+*^', ['a', 'b'])}; }}\n",
                     [20, 40, 80], True),
  "expr left u8": (lambda n: f"uint8_t f(uint8_t a, uint8_t b) {{ return {nest(n, '+*^', ['a', 'b', '3'])}; }}\n",
                   [20, 40, 80], True),
  "expr u8 div": (lambda n: f"uint8_t f(uint8_t a, uint8_t b) {{ return {nest(n, '+/', ['a', 'b', '3'])}; }}\n",
                  [20, 40, 80], True),
  "nested ?:": (lambda n: "uint32_t f(uint32_t a) { return "
                + lines(n, lambda i: f"a == {i} ? {i + 3} : ") + "a; }\n", [20, 40, 80], True),
  "nested ?: u8": (lambda n: "uint8_t f(uint8_t a) { return "
                   + lines(n, lambda i: f"a == {i} ? a + {i + 3} : ") + "a; }\n", [20, 40, 80], True),
  "nested ?: lits": (lambda n: "bool f(uint8_t a) { return ("
                     + lines(n, lambda i: f"a == {i} ? {i + 3} : ") + "9) > 5; }\n", [20, 40, 80], True),
  "&& chain": (lambda n: "bool f(uint32_t a) { return "
               + " && ".join(f"a != {i}" for i in range(n)) + "; }\n", [20, 40, 80], False),
  "nested loops": (lambda n: "uint32_t f(uint32_t n) {\n  uint32_t s = 0;\n"
                   + lines(n, lambda i: f"  for (uint32_t i{i} = 0; i{i} < n; i{i} += 1) {{\n")
                   + "  s += 1;\n" + "}" * n + "\n  return s;\n}\n", [5, 10, 20], True),
  "struct members": (lambda n: "struct P {\n" + lines(n, lambda i: f"  uint32_t m{i};\n") + "};\n",
                     [10, 20, 40], False),
  "bit fields": (lambda n: "struct P {\n" + lines(n, lambda i: f"  uint32_t m{i} : 5;\n") + "};\n",
                 [10, 20, 40], False),
  "array members": (lambda n: "struct P {\n" + lines(n, lambda i: f"  uint32_t m{i}[3];\n") + "};\n",
                    [5, 10, 20], False),
  "struct writes": (lambda n: "struct P { uint32_t x; uint32_t y; uint32_t z; };\nstruct P f(struct P p) {\n"
                    + lines(n, lambda i: f"  p.{'xyz'[i % 3]} = p.{'yzx'[i % 3]} + 1;\n")
                    + "  return p;\n}\n", [20, 40, 80], True),
  "array writes": (lambda n: "uint32_t f(uint32_t k) {\n  uint32_t a[64] = { 0 };\n"
                   + lines(n, lambda i: f"  a[{i % 64}] = a[{(i + 1) % 64}] + k;\n")
                   + "  return a[0];\n}\n", [20, 40, 80], False),
  "pointer writes": (lambda n: "struct P { uint32_t x; uint32_t y; };\nvoid f(struct P *p) {\n"
                     + lines(n, lambda i: f"  p->{'xy'[i % 2]} = p->{'yx'[i % 2]} + 1;\n") + "}\n",
                     [20, 40, 80], False),
  "heap pointers": (lambda n: "typedef struct Node { uint32_t value; struct Node *next; } Node;\n"
                    "uint32_t f(uint32_t k) {\n  Node *p = NULL;\n"
                    + lines(n, lambda i: "  Node *n%d = malloc(sizeof(Node));\n  n%d->value = k + %d;\n"
                            "  n%d->next = p;\n  p = n%d;\n" % (i, i, i, i, i))
                    + "  return p->next->value;\n}\n", [10, 20, 40], True),
  "functions": (lambda n: lines(n, lambda i: f"uint32_t f{i}(uint32_t a) {{ return a + {i}; }}\n"),
                [20, 40, 80], True),
  "loops and calls": (lambda n: "uint32_t h(uint32_t a) { return a * 2; }\n"
                      "uint32_t f(uint32_t n) {\n  uint32_t s = 0;\n"
                      + lines(n, lambda i: f"  for (uint32_t i{i} = 0; i{i} < n; i{i} += 1) s += h(i{i} + {i});\n")
                      + "  return s;\n}\n", [10, 20, 40], False),
  "long file": (long_file, [10, 20, 40], True),
  "api refines": (api, [10, 20, 40], True),
  "header call chain": (lambda n: "open CStyle.Ext.Api\n#header box {\n  typedef struct box box;\n"
                        "  box box_put(box b, uint32_t a);\n}\nbox f(box b) { return "
                        + "box_put(" * n + "b" + ", 1)" * n + "; }\n", [20, 40, 80], True),
  "call chain": (lambda n: "uint32_t g(uint32_t a) { return a + 1; }\nuint32_t f(uint32_t a) { return "
                 + "g(" * n + "a" + ")" * n + "; }\n", [20, 40, 80], True),
}


def perf_works():
  if not shutil.which("perf"):
    return False
  r = subprocess.run(["perf", "stat", "-e", "instructions:u", "-x,", "true"], capture_output=True, text=True)
  return r.returncode == 0 and any("instructions" in l and l[0].isdigit() for l in r.stderr.splitlines())


def setup(path, dest):
  """Writes Lake's setup for compiling one Lean file to `dest`: its imports, and the precompiled
  CStyle library for `lean` to load, as `lake build` and the editor pass them. `lake env lean`
  would run the library in the interpreter instead."""
  with open(dest, "w") as f:
    r = subprocess.run(["lake", "setup-file", path], cwd=ROOT, stdout=f, stderr=subprocess.PIPE, text=True)
  if r.returncode:
    sys.exit(f"error: lake setup-file {path} failed:\n{r.stderr}")


def compile_one(path, setup_json, olean, use_perf):
  """Compiles one Lean file; returns (billions of instructions, or seconds without perf; error)."""
  # A module in the package also writes its .olean, as `lake build` does; Lean only accepts `-o`
  # for files under the package's root.
  out = ["-o", olean] if path.startswith(ROOT + os.sep) else []
  cmd = [LEAN, "-j1", "--setup", setup_json] + out + [path]
  if use_perf:
    cmd = ["perf", "stat", "-e", "instructions:u", "-x,"] + cmd
  start = time.monotonic()
  try:
    r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=600)
  except subprocess.TimeoutExpired:
    return None, "timed out after 600 s"
  seconds = time.monotonic() - start
  output = [l for l in (r.stdout + r.stderr).splitlines() if l.strip() and ",instructions" not in l]
  errors = [l for l in output if "error" in l]
  if r.returncode or errors:
    return None, ((errors or output or ["exit code %d" % r.returncode])[0])[:200]
  if not use_perf:
    return seconds, ""
  count = next(l for l in r.stderr.splitlines() if "instructions" in l).split(",")[0]
  return float(count) / 1e9, ""


def modules():
  fs = glob.glob("CStyle/*.lean", root_dir=ROOT) + glob.glob("CStyleTest/**/*.lean", root_dir=ROOT, recursive=True)
  return sorted(fs)


def read_baseline():
  b = {}
  if os.path.exists(BASELINE):
    for l in open(BASELINE):
      if l.strip() and not l.startswith("#"):
        name, value = l.rstrip("\n").split("\t")
        b[name] = float(value)
  return b


def main():
  p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
  mode = p.add_mutually_exclusive_group()
  mode.add_argument("--check", action="store_true", help="fail on a regression")
  mode.add_argument("--record", action="store_true", help=f"re-record {os.path.relpath(BASELINE, ROOT)}")
  p.add_argument("--only", default="", help="only cases whose name contains this")
  p.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 16))
  p.add_argument("--no-build", action="store_true", help="skip `lake build`")
  a = p.parse_args()

  use_perf = perf_works()
  if not use_perf:
    if a.record:
      sys.exit("error: recording needs `perf`, to count instructions")
    print("warning: `perf stat` does not work here, so this reports wall time, which depends on the "
          "machine and its load, and does not check it", file=sys.stderr)
  if a.only and a.record:
    sys.exit("error: --record re-records every case; leave out --only")
  global LEAN
  LEAN = subprocess.run(["lake", "env", "printenv", "LEAN"], cwd=ROOT, capture_output=True, text=True).stdout.strip() or "lean"
  if not a.no_build:
    print("lake build...", file=sys.stderr, flush=True)
    if subprocess.run(["lake", "build"], cwd=ROOT, stdout=subprocess.DEVNULL).returncode:
      sys.exit("error: lake build failed")

  # Each job: (name, path, generated case or None, size).
  tmp = tempfile.mkdtemp(prefix="compile_time.")
  jobs = []

  def gen(name, text):
    path = os.path.join(tmp, f"Case{len(jobs)}.lean")
    with open(path, "w") as f:
      f.write(HEADER + text)
    return path

  jobs.append(("empty", gen("empty", ""), None, 0))
  for case, (g, sizes, _) in CASES.items():
    for n in sizes:
      name = f"{case} {n}"
      if a.only in name:
        jobs.append((name, gen(name, g(n)), case, n))
  for m in modules():
    if a.only in m:
      jobs.append((m, os.path.join(ROOT, m), None, 0))

  print(f"compiling {len(jobs)} files, {a.jobs} at a time...", file=sys.stderr, flush=True)
  start = time.monotonic()
  # Longest first, so the slowest modules do not start last.
  base = read_baseline()
  order = sorted(jobs, key=lambda j: -base.get(j[0], 1e9))
  # Lake takes a lock on the package, so the setups are written one at a time.
  setups = {}
  for name, path, _, _ in jobs:
    setups[name] = os.path.join(tmp, f"{name.replace('/', '.')}.setup.json")
    setup(path, setups[name])
  with ThreadPoolExecutor(a.jobs) as ex:
    done = ex.map(lambda j: compile_one(j[1], setups[j[0]], os.path.join(tmp, f"{j[0].replace('/', '.')}.olean"), use_perf), order)
    results = dict(zip([j[0] for j in order], done))
  shutil.rmtree(tmp)
  elapsed = time.monotonic() - start

  empty, err = results["empty"]
  if empty is None:
    sys.exit(f"error: an empty C-style file does not compile: {err}")
  values, failures = {}, []
  for name, _, case, _ in jobs:
    v, err = results[name]
    if v is None:
      failures.append(f"{name}: {err}")
    elif case is not None:
      values[name] = v - empty
    else:
      values[name] = v

  if a.record:
    if failures:
      sys.exit("error: not recording, since some cases failed:\n  " + "\n  ".join(failures))
    with open(BASELINE, "w") as f:
      f.write("# Billions of user instructions to compile each case; generated cases are above the\n"
              "# empty file's. Re-record with `bench/compile_time.py --record`.\n")
      for name, _, _, _ in jobs:
        f.write(f"{name}\t{values[name]:.3f}\n")
    print(f"recorded {len(jobs)} cases in {os.path.relpath(BASELINE, ROOT)} ({elapsed:.0f} s)")
    return

  unit = "G instr" if use_perf else "seconds"
  print(f"{'case':44}{unit:>10}{'baseline':>10}{'change':>9}")
  for name, _, _, _ in jobs:
    if name not in values:
      continue
    v, b = values[name], base.get(name) if use_perf else None
    change = ""
    if b is not None:
      change = f"{(v - b) / b * 100:+8.1f}%" if b > 0 else ""
      if v > b * (1 + TOLERANCE) and v - b > FLOOR:
        failures.append(f"{name}: {v:.2f}, over its baseline {b:.2f} by {(v - b) / b * 100:.0f}%")
        change += "  over"
    print(f"{name:44}{v:10.2f}{'-' if b is None else f'{b:.2f}':>10}{change}")

  for case, (_, sizes, linear) in CASES.items() if use_perf else []:
    small, large = f"{case} {sizes[-2]}", f"{case} {sizes[-1]}"
    if linear and small in values and large in values and values[small] > 0:
      exp = math.log(values[large] / values[small]) / math.log(sizes[-1] / sizes[-2])
      if exp > LINEAR_EXPONENT:
        failures.append(f"{case}: should grow linearly, but grows as size^{exp:.2f} "
                        f"from {sizes[-2]} to {sizes[-1]}")

  print(f"\n{len(jobs)} files in {elapsed:.0f} s")
  if failures:
    print("\n" + "\n".join(failures))
    # Without perf, the numbers are wall time on this machine, so only a file that did not compile
    # is a failure.
    if a.check and (use_perf or any(results[n][0] is None for n in results)):
      sys.exit(1)


if __name__ == "__main__":
  main()
