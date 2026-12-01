#!/usr/bin/env python3
"""Times C-style Lean against the same kernels compiled as C.

Builds every kernel in bench/kernels with Bazel, once per Lean source, and prints each Lean
build's time relative to C (best of --runs; one run when a run takes over 2 seconds).

  bench/run.py                          stock Lean (rules_lean's pinned release)
  bench/run.py --lean fork=../lean4     also Lean built from a local checkout
  bench/run.py --lean fork=../lean4 --no-stock int_sum collatz
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KERNELS = os.path.join(ROOT, "bench", "kernels")
OUT = os.path.join(ROOT, "bench", ".out")


def kernels(names):
  ks = []
  for f in sorted(os.listdir(KERNELS)):
    if not f.endswith(".c"):
      continue
    name = f[:-2]
    if names and name not in names:
      continue
    meta = dict(re.findall(r"^//@ (\w+)=(.*)$", open(os.path.join(KERNELS, f)).read(), re.M))
    ks.append({"name": name, "n": meta.get("n", "1000"), "desc": meta.get("desc", "")})
  return ks


def build(ks, label, lean4, with_c):
  """Builds the kernels against one Lean source and copies the binaries to bench/.out/<label>."""
  targets = [f"//bench:{k['name']}_lean" for k in ks]
  if with_c:
    targets += [f"//bench:{k['name']}_c" for k in ks]
  # Benchmarks need optimized dependencies: in fastbuild, mimalloc is unoptimized with its debug
  # checks on, which makes every Lean allocation dozens of times slower.
  cmd = [os.path.join(ROOT, "bazel"), "build", "-c", "opt", "--keep_going"]
  if lean4:
    cmd.append(f"--repo_env=RULES_LEAN_LEAN4_PATH={os.path.abspath(lean4)}")
  print(f"building {label}...", file=sys.stderr, flush=True)
  r = subprocess.run(cmd + targets, cwd=ROOT)
  if r.returncode:
    # Bazel keeps the last binaries it built, so timing them would report stale numbers.
    sys.exit(f"error: some {label} targets failed to build")
  bin_dir = os.path.join(ROOT, "bazel-bin", "bench")
  for kind, dest in [("lean", label)] + ([("c", "c")] if with_c else []):
    os.makedirs(os.path.join(OUT, dest), exist_ok=True)
    for k in ks:
      src = os.path.join(bin_dir, f"{k['name']}_{kind}")
      dst = os.path.join(OUT, dest, k["name"])
      if os.path.exists(dst):
        os.remove(dst)
      if os.path.exists(src):
        shutil.copy(src, dst)


def time(exe, n, runs):
  """(result, best nanoseconds), or None if the program failed."""
  best, value = None, None
  if not os.path.exists(exe):
    return None
  for _ in range(runs):
    p = subprocess.run([exe, n], capture_output=True, text=True)
    lines = p.stdout.split("\n")
    if p.returncode or len(lines) < 2 or not lines[1].startswith("ns "):
      return None
    value, ns = lines[0], int(lines[1].split()[1])
    best = ns if best is None else min(best, ns)
    if ns > 2e9:
      break
  return value, best


def main():
  ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
  ap.add_argument("kernels", nargs="*")
  ap.add_argument("--lean", action="append", default=[], metavar="LABEL=PATH",
                  help="also build with Lean from this checkout (RULES_LEAN_LEAN4_PATH)")
  ap.add_argument("--no-stock", action="store_true", help="skip rules_lean's pinned Lean")
  ap.add_argument("--no-build", action="store_true", help="time the binaries already in bench/.out")
  ap.add_argument("--runs", type=int, default=3)
  ap.add_argument("--json", help="also write the results here")
  args = ap.parse_args()

  ks = kernels(args.kernels)
  builds = ([] if args.no_stock else [("stock", None)]) + [tuple(s.split("=", 1)) for s in args.lean]
  if not args.no_build:
    for i, (label, path) in enumerate(builds):
      build(ks, label, path, with_c=(i == 0))

  labels = [label for label, _ in builds]
  print(f"{'kernel':20} {'C ms':>8} " + " ".join(f"{l + '/C':>10}" for l in labels), flush=True)
  results = {}
  for k in ks:
    c = time(os.path.join(OUT, "c", k["name"]), k["n"], args.runs)
    row = {"desc": k["desc"], "c_ms": c and c[1] / 1e6}
    cells = []
    for label in labels:
      t = time(os.path.join(OUT, label, k["name"]), k["n"], args.runs)
      if t is None or c is None:
        cells.append(f"{'-':>10}")
        continue
      row[label + "_ms"] = t[1] / 1e6
      mismatch = "!" if t[0] != c[0] else ""
      cells.append(f"{t[1] / c[1]:>9.2f}{mismatch or 'x'}")
    results[k["name"]] = row
    c_ms = f"{c[1] / 1e6:8.1f}" if c else f"{'-':>8}"
    print(f"{k['name']:20} {c_ms} " + " ".join(cells), flush=True)
  print("x: ratio to C; !: result differs from C's", file=sys.stderr)
  if args.json:
    json.dump(results, open(args.json, "w"), indent=1)


if __name__ == "__main__":
  main()
