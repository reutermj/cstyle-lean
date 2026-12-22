#!/usr/bin/env python3
"""Compares the core's answers with GCC's on random C functions.

  docs/compilers/fuzz.py SEED COUNT [--printed [--cerberus [IMAGE]] [--compcert IMAGE]
                                    [--record FILE]] [--keep DIR]
  docs/compilers/fuzz.py --self-test

Run from the repository root, after `lake build`. Writes COUNT random functions, each returning one
expression, storing them to a narrow variable or a bit field, storing a negated or parenthesized
literal alone, or calling a function that writes through the pointers it is passed (`&x`, array
elements and members, while its other arguments read the same variables, or a call of it as an
argument of another, also on the right of `&&` or `||`, in a `for`'s step, in the condition of a
`for` or `do`-`while` and in the value a `switch` tests) and returning its result and every variable
after, or storing values of one type to another in each place C stores one, as a C file and Lean
files of 100 functions each; compiles the C with GCC (-fwrapv, so signed overflow wraps as in the
core) and elaborates the Lean with `lake env lean`; and compares each function's results on four
inputs. A function the core rejects is counted, not compared: rejecting is allowed, a different
answer is not. A function with no result, as when Lean stops early, fails the run as a difference
does.

With --printed, also prints each function the core accepts as C (`c_source%`), compiles that with
GCC and UBSan and, when `clang` is on PATH, with Clang at -O1, and compares the results of each with
the core's, and those of the printed program as its semantics (`CStyle.CSem`) runs it, with
`-fwrapv`. A function the printer rejects is counted, and so are those `prove_printed` proves, and
of them those it proves under ISO C.

With --cerberus and --compcert, also runs each printed function the semantics covers on each input
it covers by Cerberus (`cerberus --exec`, which follows ISO C and reports what it leaves undefined)
and by CompCert's reference interpreter (`ccomp -interp`, whose C wraps signed overflow as
`-fwrapv` does), each in its Docker image, and compares their answers with the semantics', under
ISO C for Cerberus and with `-fwrapv` for CompCert: they must be the same. With --record FILE,
if they agree, it writes the functions and Cerberus's answers to FILE as a Lean test
(`CStyleTest/CSemCerberus.lean`).

Functions of the kind `structs` use structs, arrays of them, pointers to them, members passed by
`&`, and unions and arrays of them read through another member than the one written, with indexes
that may be out of bounds or negative. Functions of the kind `arrays` pass a local array, a member
array and an array parameter to helpers taking `T a[]` and `const struct P a[]`, or the same as
`T *a` subscripted, which index them the same way. C leaves those undefined, so these two kinds are
compared only between the core and the printed C, not with GCC. Functions of the kind `strings`
initialize local and static arrays of `char`, `int8_t` and `uint8_t` from string literals with
escapes, some without room for the zero, and write and read them in bounds. The printed C is
compiled with `-funsigned-char`, as the kernel and ARM64 Linux have `char`, and `arrays` of `char`
declare struct members and a local of a typedef of `char`. Functions of the kind `pre` call a helper
that begins with `assert`s, its preconditions, with arguments that always meet them, so that GCC's
`assert`, from `<assert.h>`, checks them, and the printer must show each call meets them. Functions
of the kind `loops` move counters up and down in loops with `break` and `continue` and index a local
array with them, out of bounds too, and pass an array to a helper looping up to its `strlen`; they
are compared only between the core and the printed C, as `structs` and `arrays` are.

The expressions keep to what C defines (with -fwrapv): shift counts below 8, division by nonzero
literals, no floating value converted to an integer.
"""
import argparse
import collections
import contextlib
import io
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile

# Cerberus (https://github.com/rems-project/cerberus) as its project published it, pinned by
# digest: an image of March 2025, the newest there is.
CERBERUS = ('ghcr.io/rems-project/cerberus/cn@sha256:'
            'df422b15c1e35de1281dda273561e91083e8619453fec0f4c85ad9ac417a9804')

INTS = {
    'uint8_t': (0, 255), 'int8_t': (-128, 127), 'uint16_t': (0, 65535), 'int16_t': (-32768, 32767),
    'uint32_t': (0, 2**32 - 1), 'int32_t': (-2**31 + 1, 2**31 - 1), 'uint64_t': (0, 2**64 - 1),
    'int64_t': (-2**63 + 1, 2**63 - 1),
}
FAMILIES = [
    ['uint8_t'], ['int8_t'], ['uint8_t', 'int8_t'], ['int16_t', 'uint16_t'], ['uint8_t', 'uint32_t'],
    ['int32_t', 'uint8_t'], ['int64_t', 'int32_t'], ['uint64_t', 'uint32_t'], ['uint8_t', 'uint16_t'],
    list(INTS),
]
# Bit fields: member, type, width.
FIELDS = [('a', 'uint32_t', 3), ('b', 'uint64_t', 5), ('c', 'int32_t', 4), ('d', 'uint8_t', 2),
          ('e', 'uint16_t', 12)]
BITS_STRUCT = 'struct BF { ' + ' '.join(f'{t} {m} : {w};' for m, t, w in FIELDS) + ' };\n'
LEAN_HEAD = 'module\npublic import CStyle\nmeta import CStyle\nset_option linter.all false\n' + BITS_STRUCT
# Functions per Lean file: one file of 800 grew past 6 GB as Lean elaborated it.
CHUNK = 100
FLOAT_LITS = ['0.5', '2.5', '1.0', '0.25', '3.0', '0.1', '0.5f', '1.5f']
FLOAT_ARGS = ['0.5', '-3.25', '100.0', '0.1', '7.0', '-0.0', '1e10', '2.5']
# A result of the printed program run by its semantics (`CStyle.CSem`), as `c_main` prints one.
SEM_RESULT = '''def semResult : CStyle.CAst.Res (Option Int × List Int × CStyle.CAst.Globals) → String
  | .ok (some v, _, _) => toString v
  | .ok (none, _, _) => "void"
  | .ub => "undefined"
  | .fuel => "fuel"
  | .outside => "outside"
'''


def int_lit():
  r = random.random()
  if r < .6:
    return str(random.choice([0, 1, 2, 3, 7, 8, 15, 100, 127, 128, 200, 255, 256, 300, 1000, 65535,
                              65536]))
  if r < .8:
    return random.choice(['0xff', '0x80', '0xFFFF', '0xFFFFFFFF', '0x80000000', '0x7FFFFFFF'])
  if r < .9:
    return random.choice(['1u', '255u', '3u', '1ull', '7ll'])
  return '(-%s)' % random.choice(['1', '2', '100', '129', '40000', '0x80000000'])


def lit_alone():
  """A literal stored alone, negated or in parentheses: `-(0x80000000)` is an `unsigned int`."""
  lit = random.choice(['0x80000000', '0xFFFFFFFF', '0x7FFFFFFF', '0x100000000', '0xFFFFFFFFFFFFFFFF',
                       '5', '2147483648', '0xff'])
  return random.choice([f'-{lit}', f'(-{lit})', f'-({lit})', f'-(-{lit})', f'-((-{lit}))',
                        f'({lit})', f'-(({lit}))'])


def const_expr(d):
  """An integer constant: literals, with or without a suffix, and casts and operators on them."""
  r = random.random()
  if d == 0 or r < .3:
    return int_lit()
  if r < .65:
    return f'(({random.choice(list(INTS))}){const_expr(d - 1)})'
  return f'({const_expr(d - 1)} {random.choice(["+", "-", "*", "&", "|", "^"])} {const_expr(d - 1)})'


def cond_arm(d, vs):
  """An arm of `?:`: often a constant, so that two constant arms of different types meet."""
  return const_expr(random.choice([0, 1, 2])) if random.random() < .4 else int_expr(d, vs)


def int_expr(d, vs):
  """An integer expression over the variables `vs`."""
  if d == 0 or random.random() < .15:
    return random.choice(vs) if random.random() < .65 else int_lit()
  r = random.random()
  sub = lambda: int_expr(d - 1, vs)
  if r < .5:
    return f'({sub()} {random.choice(["+", "-", "*", "&", "|", "^"])} {sub()})'
  if r < .62:
    return f'({sub()} {random.choice(["<<", ">>"])} {random.choice("01234567")})'
  if r < .72:
    return f'({sub()} {random.choice("/%")} {random.choice([2, 3, 7, 10, 256])})'
  if r < .82:
    return f'({random.choice("-~")}{sub()})'
  if r < .9:
    return f'(({random.choice(list(INTS))}){sub()})'
  return (f'(({sub()} {random.choice(["<", ">", "==", "<=", "!="])} {sub()}) ? '
          f'{cond_arm(d - 1, vs)} : {cond_arm(d - 1, vs)})')


def float_expr(d, fvs, ivs):
  """A floating expression over the floating variables `fvs` and integer ones `ivs`."""
  if d == 0 or random.random() < .15:
    r = random.random()
    if r < .45 and fvs:
      return random.choice(fvs)
    if r < .7:
      return random.choice(FLOAT_LITS)
    return int_expr(1, ivs)
  r = random.random()
  sub = lambda: float_expr(d - 1, fvs, ivs)
  if r < .6:
    return f'({sub()} {random.choice("+-*")} {sub()})'
  if r < .7:
    return f'({sub()} / {random.choice(["2", "4.0", "0.5", "3"])})'
  if r < .8:
    return f'(-{sub()})'
  if r < .9:
    return f'(({random.choice(["double", "float"])}){sub()})'
  return f'(({sub()} {random.choice(["<", ">", "==", "!="])} {sub()}) ? {sub()} : {sub()})'


def rand_int(t):
  lo, hi = INTS[t]
  return random.choice([lo, hi, random.randint(lo, hi), random.randint(0, 9), hi // 2 + 1])


CALL_TYPES = ['int32_t', 'uint32_t', 'int64_t', 'uint64_t', 'uint8_t', 'int16_t']


def call_expr(d, vs, t):
  """An expression of the type `t` over the variables `vs`, which are of it: unsuffixed small
  literals, so that the core accepts most, with `int_expr`'s sometimes."""
  if random.random() < .2:
    return int_expr(d, vs)
  if d == 0 or random.random() < .2:
    return random.choice(vs) if random.random() < .7 else str(random.randint(0, 9))
  sub = lambda: call_expr(d - 1, vs, t)
  r = random.random()
  if r < .7:
    return f'({sub()} {random.choice(["+", "-", "*", "&", "|", "^"])} {sub()})'
  if r < .85:
    return f'(({t}){sub()})'
  return f'(({sub()} {random.choice(["<", ">", "=="])} {sub()}) ? {sub()} : {sub()})'


def call(i, t):
  """A call of a helper taking one or two pointers and one or two values, passed `&x`, array
  elements and members whose values the other arguments read: (helpers, params, body)."""
  # Each pointer is written through, from the values and what it points to.
  np, nv = random.choice([1, 2]), random.choice([1, 2])
  hp = [(f'{t} *', f'p{k}') for k in range(np)]
  hv = [(t, f'v{k}') for k in range(nv)]
  hparams = hp + hv
  random.shuffle(hparams)
  reads = [f'(*p{k})' for k in range(np)] + [f'v{k}' for k in range(nv)]
  writes = ' '.join(f'*p{k} {random.choice(["=", "+=", "^=", "-="])} {call_expr(2, reads, t)};'
                    for k in range(np))
  helpers = (f'struct S{i} {{ {t} m; {t} n; }};\n'
             f'{t} f{i}_v({t} v) {{ return v * 3 + 1; }}\n'
             f'{t} f{i}_h({", ".join(f"{pt} {pn}" for pt, pn in hparams)}) {{ {writes} '
             f'return {call_expr(2, reads, t)}; }}\n')
  # The objects a pointer may reach, and the values the caller reads.
  # A struct on the heap half the time: the printer refuses `malloc`, and compares only the others.
  heap = random.random() < .5
  targets = ['x', 'y', 'a[0]', 'a[1]', 'a[2]', 's.m', 's.n'] + (['h->m', 'h->n'] if heap else [])
  vs = targets + ['z']
  def value(vs):
    e = call_expr(random.choice([0, 1, 2]), vs, t)
    return f'f{i}_v({e})' if random.random() < .2 else e
  def address(target):
    return random.choice([f'&{target}', f'&{target}', f'(&{target})', f'&({target})'])
  def helper_call(vs, nested):
    """A call of the helper whose values read `vs`, one of them perhaps a call of the helper too,
    made before the others are computed: they read none of what it writes, whose order against
    the call C leaves open. Returns the call and every object it, or the call in it, writes."""
    chosen = random.sample(targets, np)
    args = {f'p{k}': address(chosen[k]) for k in range(np)}
    written = []
    if nested:
      inner, written = helper_call(vs, False)
      vs = [v for v in vs if v not in written]
    vals = [inner] if nested else []
    vals += [value(vs) for _ in range(nv - len(vals))]
    random.shuffle(vals)
    args.update({f'v{k}': vals[k] for k in range(nv)})
    return f'f{i}_h({", ".join(args[pn] for _, pn in hparams)})', chosen + written
  callexpr, written = helper_call(vs, random.random() < .3)
  # The other operand of `>` reads none of what the call writes either.
  unwritten = [v for v in vs if v not in written]
  # The left side of `&&` or `||` may read what the call on its right writes: C reads it first.
  left = lambda: f'{value(vs)} {random.choice(["<", ">", "=="])} {value(vs)}'
  op = random.choice(['&&', '||'])
  stmt = random.choice([f'{t} r = {callexpr};',
                        f'{t} r = 0; r = {callexpr};',
                        f'{t} r = 0; if ({callexpr} > {value(unwritten)}) {{ r = 1; }}',
                        f'{t} r = 0; if ({left()} {op} {callexpr} > {value(unwritten)}) {{ r = 1; }}',
                        f'{t} r = ({left()} {op} {callexpr} < {value(unwritten)}) ? x : z;',
                        f'{t} r = 0; for (uint32_t k = 0; k < 3; r += {callexpr}) '
                        f'{{ k += 1; if (k == 2) continue; r ^= 1; }}',
                        f'{t} r = 0; for (uint32_t k = 0; k < 3 && {callexpr} > {value(unwritten)}; '
                        f'k += 1) {{ r += 1; if (k == 1) continue; r ^= 2; }}',
                        f'{t} r = 0; uint32_t k = 0; do {{ k += 1; r ^= 1; }} '
                        f'while (k < 3 && {callexpr} > {value(unwritten)});',
                        f'{t} r = 0; uint32_t k = 0; do {{ k += 1; if (k == 2) continue; r ^= 1; }} '
                        f'while (k < 3 && {callexpr} > {value(unwritten)});',
                        f'{t} r = 0; switch ({callexpr}) {{ case 0: r = 1; break; '
                        f'case 1: r = 2; break; default: r = 3; break; }}'])
  body = (f'{t} x = px; {t} y = py; {t} z = pz; {t} a[3] = {{ px, py, 7 }}; '
          f'struct S{i} s = {{ py, pz }}; ' +
          (f'struct S{i} *h = malloc(sizeof(struct S{i})); h->m = pz; h->n = px; ' if heap else '') +
          f'{stmt} return ' +
          ' + '.join(f'(uint64_t){v} * {m}ull' for v, m in
                     zip(['r'] + targets + ['z'], [1000003, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31])) +
          ';')
  return helpers, [(t, 'px'), (t, 'py'), (t, 'pz')], body


# Elements of the arrays of unions in `structs`, each giving one member.
STATIC_UNIONS = ['{ .w = 5 }', '{ .lo = 200 }', '{ .p = { 1, 2 } }', '{ .p = { .n = 3 } }']
LOCAL_UNIONS = ['{ .w = py }', '{ .lo = 7 }', '{ .p = { px, pz } }', '{ .p = { .n = py } }']


def structs(i, t):
  """A function on structs and a union of `t`s, with no `malloc`, which the printer supports: locals
  of struct and union type, arrays of structs and of unions indexed out of bounds and below zero, a
  static array of unions, members and elements passed by `&`, pointers to structs read and written
  through, structs passed and returned by value, bit fields of `t` narrower than it: (helpers,
  params, body)."""
  w = random.randint(1, BITS[t] - 1)
  pick = random.choice
  # Braced elements of an array of unions, some left out: each zeroes the bytes outside the member
  # it gives.
  def elems(forms):
    return ', '.join(pick(forms) for _ in range(pick([1, 2, 3])))
  helpers = (f'struct P{i} {{ {t} m; {t} n; }};\n'
             f'struct Q{i} {{ struct P{i} p; {t} k[2]; uint8_t tag; {t} b : {w}; uint8_t f : 3; }};\n'
             f'union U{i} {{ struct P{i} p; {t} w; uint8_t lo; }};\n'
             f'static union U{i} ut{i}[3] = {{ {elems(STATIC_UNIONS)} }};\n'
             f'void f{i}_bump(struct P{i} *p, {t} v) {{ p->m += v; p->n ^= p->m; }}\n'
             f'{t} f{i}_get(const struct P{i} *p) {{ return p->m - p->n; }}\n'
             f'void f{i}_set({t} *x, {t} v) {{ *x = *x * 3 + v; }}\n'
             f'struct P{i} f{i}_mk({t} a, {t} b) {{ struct P{i} r = {{ .m = a, .n = b }}; return r; }}\n'
             f'{t} f{i}_sum(struct P{i} p) {{ return p.m + p.n; }}\n')
  params = ['px', 'py', 'pz']
  idx = ['0', '1', '2', 'j', 'k']
  objs = ['s', 'q.p', 'u.p'] + [f'a[{x}]' for x in idx] + [f'ua[{x}].p' for x in idx]
  reads = (params + [f'{o}.{m}' for o in objs for m in 'mn'] +
           ['q.k[0]', 'q.k[j]', 'u.w', 'q.b', 'q.f', 'ua[j].w', 'ua[k].lo', 'ua[1].w'] +
           [f'ut{i}[j].w', f'ut{i}[1].lo'])
  def e(vs=reads):
    return call_expr(random.choice([0, 1, 2]), vs, t)
  def v():
    return e(params)
  stmts = [
      lambda: f'{pick(objs)}.{pick("mn")} {pick(["=", "+=", "^="])} {e()};',
      lambda: f'{pick(objs)} = f{i}_mk({v()}, {v()});',
      lambda: f'{pick(objs)} = {pick(objs)};',
      lambda: f'f{i}_bump(&{pick(["s", "q.p", "a[0]", "a[2]", "u.p"])}, {v()});',
      lambda: f'f{i}_set(&{pick(["s.m", "a[1].n", "q.k[1]", "q.p.m", "u.w"])}, {v()});',
      lambda: f'q.k[{pick(idx)}] = {e()};',
      lambda: f'q.b {pick(["+=", "-=", "^=", "*="])} {e()};',
      lambda: f'q.f {pick(["=", "+=", "|="])} {pick(["0", "5", "9", "q.f + 1", "q.tag"])};',
      lambda: f'u.lo = (uint8_t){e()};',
      lambda: f'ua[{pick(idx)}].lo = (uint8_t){e()};',
      lambda: f'ua[{pick(idx)}].w {pick(["=", "+="])} {e()};',
      lambda: f'{{ {t} g = f{i}_get(&{pick(["s", "a[1]", "q.p"])}); s.n ^= g; }}',
      # Objects and the static array read beside a call.
      lambda: f'{{ {t} g = f{i}_get(&{pick(["s", "a[1]", "q.p"])}) + {e()}; s.n ^= g; }}',
      lambda: f'if ({e()} > {e()}) {{ {pick(objs)}.m = {e()}; }}',
  ]
  init = pick([f'struct P{i} s = {{ px, py }};', f'struct P{i} s = {{ .n = pz }};',
               f'struct P{i} s = f{i}_mk(py, px);'])
  body = (f'uint32_t j = (uint32_t)pz % 5u; int32_t k = (int32_t)px % 4; {init} '
          f'struct P{i} a[3] = {{ {{ .m = pz }}, {{ px, py }} }}; '
          f'struct Q{i} q = {{ .p = {{ .n = px }}, .tag = 3, .b = 1, .f = 6 }}; '
          f'union U{i} u = {pick(["{ .w = py }", "{ .p = { px, pz } }", "{ .lo = 7 }"])}; '
          f'union U{i} ua[3] = {{ {elems(LOCAL_UNIONS + ["u", f"ut{i}[2]"])} }}; ')
  body += ' '.join(pick(stmts)() for _ in range(random.choice([3, 4, 5, 6])))
  outs = (['s.m', 's.n', 'q.p.m', 'q.p.n', 'q.k[0]', 'q.k[1]', 'q.tag', 'q.b', 'q.f', 'u.w', 'u.lo',
           'u.p.n'] +
          [f'a[{x}].{m}' for x in '012' for m in 'mn'] + [f'f{i}_sum(a[j])'] +
          [f'ua[{x}].{m}' for x in '012' for m in ('w', 'lo', 'p.n')] +
          [f'ut{i}[{x}].w' for x in '012'])
  body += ' return ' + ' + '.join(f'(uint64_t){o} * {2 * n + 3}ull' for n, o in enumerate(outs)) + ';'
  return helpers, [(t, p) for p in params], body


def arrays(i, t):
  """A function passing arrays of `t`s and of structs to helpers that take `T a[]` or a `T *a` they
  subscript, which the printer passes as a pointer and a length: a local array, a member array and a
  helper's own array parameter passed on, indexed in the helpers with values of a random type that
  may be out of bounds or negative; for bytes, also their `strlen` and `strnlen`, which stop at the
  array's end, also in a `for`'s condition: (helpers, params, body). A `t` of `char` makes the
  helpers take `char`s, which only a function C code does not call may."""
  it = random.choice(list(INTS))
  # The function C code calls takes the `char`s as what they are in the core.
  pt = 'int8_t' if t == 'char' else t
  bytes_ = t in ('char', 'int8_t', 'uint8_t')
  # A typedef of `char` too, which is printed `int8_t` as `char` is.
  nt = f'C{i}' if t == 'char' else t
  # An array parameter is spelled `T a[]` or `T *a`, which the core takes as an array when the
  # helper subscripts it. `f_fwd` only passes its own on, so it is `T a[]`.
  def arr(ty, x):
    return random.choice([f'{ty} {x}[]', f'{ty} *{x}'])
  helpers = ((f'typedef char C{i};\n' if t == 'char' else '') +
             f'struct P{i} {{ {t} m; {nt} n; }};\n'
             f'struct Q{i} {{ {t} k[3]; uint8_t tag; }};\n'
             f'void f{i}_put({arr(t, "a")}, {it} x, {t} v) {{ a[x] += v; a[x + 1] ^= a[x]; }}\n'
             f'void f{i}_fwd({t} a[], {it} x, {t} v) {{ f{i}_put(a, x, v); f{i}_put(a, x - 1, v); }}\n'
             f'{t} f{i}_at({arr(f"const struct P{i}", "ps")}, {it} x) {{ return ps[x].m - ps[x].n; }}\n'
             f'{t} f{i}_sum({arr(f"const {t}", "a")}, uint32_t n) {{ {t} s = 0; '
             f'for (uint32_t i = 0; i < n; i += 1) {{ s = s * 3 + a[i]; }} return s; }}\n')
  if bytes_:
    helpers += (f'uint32_t f{i}_count(const {t} a[], {t} c) {{ uint32_t k = 0; '
                f'for (size_t j = 0; j < strlen(a); j += 1) {{ if (a[j] == c) k += 1; }} return k; }}\n'
                f'size_t f{i}_len(const {t} a[], {it} k) {{ return strlen(a) * 16 + strnlen(a, k); }}\n')
  params = ['px', 'py', 'pz']
  idx = ['0', '2', '5', 'x', 'y']
  def v():
    return call_expr(random.choice([0, 1, 2]), params, t)
  pick = random.choice
  stmts = [
      lambda: f'f{i}_put({pick(["a", "q.k"])}, {pick(idx)}, {v()});',
      lambda: f'f{i}_fwd({pick(["a", "q.k"])}, {pick(idx)}, {v()});',
      lambda: f'{{ {t} g = f{i}_at(ps, {pick(idx)}); a[1] ^= g; }}',
      lambda: f'{pick(["a", "q.k"])}[{pick(idx)}] = {v()};',
      lambda: f'ps[{pick(idx)}].m += {v()};',
      # The array a call is passed, read beside it.
      lambda: f'a[{pick(idx)}] += f{i}_sum({pick(["a", "q.k"])}, 3) + a[{pick(idx)}];',
  ]
  body = (f'{it} x = ({it})px; {it} y = ({it})pz; {t} a[4] = {{ px, py }}; '
          f'struct Q{i} q = {{ .tag = 3 }}; '
          f'struct P{i} ps[2] = {{ {{ px, py }}, {{ .n = pz }} }}; ')
  body += ' '.join(pick(stmts)() for _ in range(random.choice([3, 4, 5, 6])))
  body += (f' {nt} s1 = f{i}_sum(a, {pick(["3", "4", "6"])}); '
           f'{t} s2 = f{i}_sum(q.k, {pick(["2", "3", "5"])}); ')
  outs = ['s1', 's2']
  if bytes_:
    body += (f'uint32_t c1 = f{i}_count(a, {v()}); size_t l1 = f{i}_len(q.k, {pick(idx)}); '
             f'size_t l2 = strlen(a) + strnlen(q.k, {pick(idx)}) * 8; ')
    outs += ['c1', 'l1', 'l2']
  outs += ['q.tag'] + [f'a[{n}]' for n in range(4)] + [f'q.k[{n}]' for n in range(3)] + \
      [f'ps[{n}].{m}' for n in range(2) for m in 'mn']
  body += 'return ' + ' + '.join(f'(uint64_t){o} * {2 * n + 3}ull' for n, o in enumerate(outs)) + ';'
  return helpers, [(pt, p) for p in params], body


def pre(i, t):
  """A helper beginning with `assert`s, its preconditions, over an index `a` and a bound `b` of
  type `t` and a `bool` `c`, which indexes a local array, shifts and divides by them without the
  tests the preconditions make needless; and a function calling it with arguments that meet them by
  masks, remainders, constants and enclosing `if`s, always, so that GCC's `assert` never fails:
  (helpers, params, body)."""
  k = random.choice([4, 8, 16])
  signed = INTS[t][0] < 0
  # The index's bound, its relation to `b`, and the flag, as atoms an `assert` joins with `&&`.
  low = ['a >= 0'] if signed else []
  atoms = low + [random.choice([f'a < {k}', f'!(a >= {k})', f'{k} > a']),
                 random.choice(['a <= b', 'b >= a', '!(b < a)']),
                 random.choice(['c', 'c || a < 2', '!(!c)', '!(!c && a >= 2)'])]
  random.shuffle(atoms)
  asserts, cur = [], []
  for a in atoms:
    cur.append(a)
    if random.random() < .5:
      asserts.append(' && '.join(cur))
      cur = []
  if cur:
    asserts.append(' && '.join(cur))
  body_g = ' '.join(f'assert({a});' for a in asserts)
  vals = ', '.join(str(random.randint(0, 9)) for _ in range(random.choice([1, 3, k])))
  helpers = (f'uint64_t f{i}_g({t} a, {t} b, bool c) {{ {body_g} {t} arr[{k}] = {{ {vals} }}; '
             f'arr[a] ^= b; return (uint64_t)arr[a] * 3ull + ((uint64_t)1 << a) + '
             f'(uint64_t)(b - a) + 100ull / ((uint64_t)a + 1ull) + (c ? 7ull : 0ull); }}\n')
  # Whether the flag atom holds of `c` alone: then `c` must be true, unless `a < 2` too.
  flag = next(a for a in atoms if 'c' in a)
  def cast(e):
    return f'({t})({e})'
  def index(x):
    """An index below 2 or below `k`, and whether it is below 2."""
    small = random.random() < .3
    m = 2 if small else k
    if signed:
      return cast(f'{x} & {m - 1}'), small
    return random.choice([cast(f'{x} % {m}'), cast(f'{x} & {m - 1}'), str(random.randint(0, m - 1))]), small
  def bound(y):
    return random.choice([str(random.randint(k - 1, k + 5)),
                          cast(f'({y} & 3) + {k}')])
  def flag_arg(small):
    # `c || a < 2` and `!(!c && a >= 2)` hold for a false `c` where the index is below 2.
    if small and flag in ('c || a < 2', '!(!c && a >= 2)') and random.random() < .5:
      return 'false'
    return 'true'
  def call():
    a, small = index('px')
    return f'f{i}_g({a}, {bound("py")}, {flag_arg(small)})'
  stmts = [lambda: f'r += {call()};',
           lambda: f'r ^= {call()} * 5ull;',
           # The index met by the `if` around the call.
           lambda: (f'if ({"px >= 0 && " if signed else ""}px < {k}) '
                    f'{{ r += f{i}_g(px, {bound("py")}, true); }}'),
           lambda: f'if (py >= {k}) {{ r += f{i}_g({index("px")[0]}, py, true); }}']
  body = 'uint64_t r = 0; ' + ' '.join(random.choice(stmts)() for _ in range(random.choice([1, 2, 3])))
  body += ' return r;'
  return helpers, [(t, 'px'), (t, 'py')], body


# Pieces of string literals and the bytes each stores. A `\x` escape is followed by a character
# that is not a hex digit, which C would read as part of it.
STR_PIECES = [(c, 1) for c in 'abcxyz AZ09.,?'] + [
    ('??=', 3), ('\\n', 1), ('\\t', 1), ('\\"', 1), ('\\\\', 1), ("\\'", 1), ('\\x01z', 2),
    ('\\x7fz', 2), ('\\x80z', 2), ('\\xffz', 2), ('\\x41z', 2), ('\u00e9', 2)]


def str_lit():
  """A string literal of a few pieces of `STR_PIECES`, and the number of bytes it stores."""
  ps = [random.choice(STR_PIECES) for _ in range(random.choice([0, 1, 3, 6, 12]))]
  return '"' + ''.join(p for p, _ in ps) + '"', sum(n for _, n in ps)


def strings(i):
  """A function on arrays of `char`, `int8_t` or `uint8_t` initialized from string literals: a local
  one and a static one, which it only reads, each of the string's length, of more, padded with
  zeros, or of exactly its bytes, without the zero. It writes and reads them in bounds, as C
  defines: (helpers, params, body)."""
  pick = random.choice
  et = pick(['char', 'int8_t', 'uint8_t'])
  lit, k = str_lit()
  glit, gk = str_lit()
  gn = pick([gk + 1, gk + 3, max(gk, 1)])
  n, decl = pick([(k + 1, f'{et} s[] = {lit};'), (k + 1 + pick([1, 4]), None),
                  (max(k, 1), None)])
  decl = decl or f'{et} s[{n}] = {lit};'
  helpers = f'static {et} g{i}[{gn}] = {glit};\n'
  body = (f'{decl} uint64_t acc = 0; uint32_t j = x % {n}u; '
          f's[j] = ({et})y; s[(j + 1u) % {n}u] ^= g{i}[x % {gn}u]; '
          f'for (uint32_t q = 0; q < {n}u; q += 1) {{ acc = acc * 31ull + (uint64_t)s[q]; }} '
          f'for (uint32_t q = 0; q < {gn}u; q += 1) {{ acc = acc * 7ull + (uint64_t)g{i}[q]; }} '
          f'return acc;')
  return helpers, [('uint32_t', 'x'), ('uint32_t', 'y')], body


def loops(i):
  """A function whose loops move two counters up and down, by steps, assignments and tests, and index
  a local array of 8 with them, in bounds and out, with `break` and `continue`, and a helper whose
  `for` over an array parameter stops at its `strlen` and moves its index in the body too; and a
  `do`-`while` whose condition calls a helper that writes the static variable the body indexes with,
  after the body keeps it within bounds, and counts the iterations in another, and a `while` and a
  `for` whose conditions call it, the static indexed after each; the function sets both first, so
  that each call starts from the same state. What the printer
  knows at a loop's top of what the loop writes, and after it, decides which indexes it tests:
  (helpers, params, body)."""
  pick = random.choice
  t = pick(['uint32_t', 'int32_t', 'uint8_t', 'int16_t', 'uint64_t'])
  helpers = (f'uint32_t f{i}_scan(const uint8_t s[], uint32_t d) {{ uint32_t k = 0; '
             f'for (size_t q = 0; q {pick(["<", "<", "<="])} strlen(s); q += 1) {{ k = k * 3u + s[q]; '
             f'{pick(["", "q += d;", "if (d > 1u) q += 1;"])} k += s[q]; }} return k; }}\n'
             f'static uint32_t w{i};\nstatic uint32_t n{i};\n'
             f'bool f{i}_poll(void) {{ w{i} += {pick(["6u", "100u"])}; n{i} += 1u; '
             f'return n{i} < {pick(["2u", "5u"])}; }}\n')
  idx = ['j', 'k', 'j - 1', 'k + 1', 'j + k']
  def step():
    return pick([
        lambda: f'j {pick(["+=", "-="])} {pick(["1", "2", "3"])};',
        lambda: f'k {pick(["+=", "-="])} 1;',
        lambda: f'j = ({t})(x % {pick(["8u", "9u", "12u"])});',
        lambda: f'if (j > 0) {{ j -= 1; }}',
        lambda: f'if (k < 7) {{ k += 1; }} else {{ k = 0; }}',
        lambda: f'acc = acc * 5ull + (uint64_t)a[{pick(idx)}];',
        lambda: f'a[{pick(idx)}] = (uint32_t)j + y;',
        lambda: f'if ((acc + {pick(["1", "2", "3"])}) % 4ull == 0ull) {{ {pick(["break", "continue"])}; }}',
        # The insertion sort's inner loop.
        lambda: f'while (k > 0 && a[k - 1] > y % 8u) {{ a[k] = a[k - 1]; k -= 1; }}',
    ])()
  n = pick(['3u', '5u', '9u', '12u'])
  stmts = ' '.join(step() for _ in range(random.choice([2, 3, 4, 5])))
  loop = pick([
      f'for (uint32_t it = 0; it < {n}; it += 1) {{ {stmts} }}',
      f'uint32_t it = 0; while (it < {n}) {{ it += 1; {stmts} }}',
      f'uint32_t it = 0; do {{ it += 1; {stmts} }} while (it < {n});',
  ])
  body = (f'uint32_t a[8] = {{ x, y, 3, 1, 4, 1, 5, 9 }}; uint64_t acc = 0; '
          f'{t} j = ({t})(x % {pick(["4u", "8u", "9u"])}); {t} k = ({t})(y % 8u); '
          f'uint8_t s[3] = {{ 1, 2, (uint8_t)(x | 1u) }}; '
          f'{loop} acc = acc * 7ull + (uint64_t)a[{pick(idx)}]; '
          f'w{i} = x % 4u; n{i} = 0u; uint32_t r = 0; '
          f'do {{ acc = acc * 3ull + (uint64_t)a[w{i}]; w{i} = r % {pick(["2u", "4u"])}; r += 1u; }} '
          f'while (f{i}_poll()); '
          f'w{i} = x % 4u; n{i} = 0u; while (f{i}_poll()) {{ w{i} = 0u; }} '
          f'acc = acc * 3ull + (uint64_t)a[w{i}]; w{i} = y % 4u; n{i} = 0u; '
          f'for (uint32_t z = 0; f{i}_poll(); z += 1u) {{ w{i} = z % 2u; }} '
          f'acc = acc * 3ull + (uint64_t)a[w{i}]; '
          f'return acc + (uint64_t)j * 3ull + (uint64_t)k + f{i}_scan(s, y % 3u);')
  return helpers, [('uint32_t', 'x'), ('uint32_t', 'y')], body


ARITH = list(INTS) + ['float', 'double']
# Kinds compared only between the core and the printed C: C leaves what they do undefined.
CORE_ONLY = {'structs', 'arrays', 'loops'}
BITS = {'uint8_t': 8, 'int8_t': 8, 'uint16_t': 16, 'int16_t': 16, 'uint32_t': 32, 'int32_t': 32,
        'uint64_t': 64, 'int64_t': 64, 'float': 32, 'double': 64}


def fits(o, t):
  """Whether every value of `o` is a value of `t`, as `ArithTy.fitsIn`: each is (type, bits), the
  bits a bit field's width."""
  (ot, ob), (tt, tb) = o, t
  ofl, tfl = ot in ('float', 'double'), tt in ('float', 'double')
  osg, tsg = ofl or ot.startswith('int'), tfl or tt.startswith('int')
  if tfl:
    return tb >= ob if ofl else ob - osg <= (53 if tb == 64 else 24)
  if ofl:
    return False
  if osg:
    return tsg and tb >= ob
  return tb > ob if tsg else tb >= ob


def mixed(i):
  """A function storing values of one type to another in each place C stores: initializers,
  assignments, arguments, `return`, members, bit fields, elements and `*p`, from variables, members,
  elements, `*p`, calls, casts and `?:`: (helpers, params, return type, body)."""
  pts = [random.choice(ARITH) for _ in range(random.choice([2, 3]))]
  params = [(t, f'x{k}') for k, t in enumerate(pts)]
  st = [random.choice(ARITH), random.choice(ARITH)]
  bt = random.choice(list(INTS))
  bw = random.randint(1, BITS[bt] - 1)
  at = random.choice(ARITH)
  qt = random.choice(ARITH)
  helpers = (f'struct M{i} {{ {st[0]} a; {st[1]} b; {bt} c : {bw}; }};\n' +
             ''.join(f'{t} g{i}_{t}({t} v) {{ return v; }}\n' for t in ARITH))
  # What can be read: (expression, (type, bits)).
  pool = [(v, (t, BITS[t])) for t, v in params]
  places = [('s.a', st[0], BITS[st[0]]), ('s.b', st[1], BITS[st[1]]), ('s.c', bt, bw),
            ('h->a', st[0], BITS[st[0]]), ('h->b', st[1], BITS[st[1]]), ('h->c', bt, bw),
            ('arr[1]', at, BITS[at]), ('*q', qt, BITS[qt])]
  body = (f'struct M{i} s = {{ 0 }}; struct M{i} *h = malloc(sizeof(struct M{i})); '
          f'{at} arr[2] = {{ 0 }}; {qt} *q = malloc(sizeof({qt})); ')

  def holds(src, t, b):
    return src is not None and fits(src, (t, b))

  def target_type(src):
    # Mostly a type that holds the value, so that most functions are accepted.
    fit = [t for t in ARITH if holds(src, t, BITS[t])]
    return random.choice(fit if fit and random.random() < .9 else ARITH)

  def source():
    e, (t, b) = random.choice(pool)
    r = random.random()
    if r < .15:
      return f'g{i}_{t}({e})', (t, BITS[t])
    if r < .25:
      # A cast: between integers, or from a float to a float, which C defines for every value.
      ct = random.choice(['float', 'double'] if t in ('float', 'double') else list(INTS))
      return f'(({ct}){e})', (ct, BITS[ct])
    if r < .3:
      # Arms of one type: `?:` converts its result as an operator does.
      e2, (t2, _) = random.choice([p for p in pool if p[1][0] == t])
      return f'({e2} == {e} ? {e} : {e2})', None
    return e, (t, b)

  def store(src_e, src_t):
    nonlocal body
    r = random.random()
    if r < .5 or src_t is None:
      k = len(pool)
      t = target_type(src_t) if src_t else random.choice(ARITH)
      if random.random() < .5:
        body += f'{t} v{k} = {src_e}; '
      else:
        body += f'{t} v{k} = 0; v{k} = {src_e}; '
      pool.append((f'v{k}', (t, BITS[t])))
    elif r < .65:
      k = len(pool)
      t = target_type(src_t)
      body += f'{t} v{k} = g{i}_{t}({src_e}); '
      pool.append((f'v{k}', (t, BITS[t])))
    else:
      fit = [p for p in places if holds(src_t, p[1], p[2])]
      place, t, b = random.choice(fit if fit and random.random() < .9 else places)
      body += f'{place} = {src_e}; '
      pool.append((place, (t, b)))

  for _ in range(random.choice([2, 3, 4])):
    store(*source())
  e, src = source()
  rts = list(INTS) + ['double']
  fit = [t for t in rts if holds(src, t, BITS[t])]
  rt = random.choice(fit if fit and random.random() < .9 else rts)
  body += f'return {e};'
  return helpers, params, rt, body


def function(i):
  """A random function: (return type, name, [(param type, name)], body, [argument lists], kind,
  helpers it calls)."""
  kind = random.choice(['expr', 'expr', 'expr', 'bool', 'bits', 'float', 'store', 'bitstore',
                        'litstore', 'call', 'mixed', 'mixed', 'structs', 'structs', 'arrays',
                        'arrays', 'strings', 'pre', 'pre', 'loops'])
  helpers = ''
  fam = random.choice(FAMILIES)
  ts = [random.choice(fam) for _ in range(random.choice([1, 2, 2, 3]))]
  params = list(zip(ts, 'xyz'))
  vs = [v for _, v in params]
  depth = lambda: random.choice([1, 2, 2, 3])
  if kind in ('expr', 'bool'):
    rt = random.choice(fam + ['int32_t', 'int64_t']) if kind == 'expr' else 'bool'
    e = int_expr(depth(), vs)
    if kind == 'bool':
      e = f'{e} {random.choice(["<", ">", "==", "!="])} {int_expr(1, vs)}'
    body = f'return {e};'
  elif kind == 'bits':
    params = [(t, f'p{m}') for m, t, _ in FIELDS] + params[:1]
    fvs = [f's.{m}' for m, _, _ in FIELDS] + [f'(s.{m})' for m, _, _ in FIELDS] + vs[:1]
    rt = random.choice(['int32_t', 'int64_t', 'uint32_t', 'bool'])
    e = int_expr(depth(), fvs)
    if rt == 'bool':
      e = f'{e} {random.choice(["<", ">", "==", "!="])} {int_expr(1, fvs)}'
    init = ', '.join(f'p{m}' for m, _, _ in FIELDS)
    body = f'struct BF s = {{ {init} }}; return {e};'
  elif kind == 'float':
    params = [('double', 'u'), ('float', 'w')] + params[:2]
    rt = 'double'
    body = f'return {float_expr(depth(), ["u", "w"], vs[:2])};'
  elif kind == 'litstore':
    rt = random.choice(list(INTS))
    body = f'{rt} r = {lit_alone()}; return r;'
  elif kind == 'store':
    rt = random.choice(['uint8_t', 'int8_t', 'uint16_t', 'int16_t'])
    op = random.choice(['+=', '-=', '*=', '&=', '|=', '^=', '<<=', '>>=', '/=', '%=', '='])
    rhs = (str(random.choice([1, 3, 7, 9])) if op in ('<<=', '>>=', '/=', '%=') else
           int_expr(depth(), vs) if op not in ('+=', '-=', '*=', '=') or random.random() < .7 else
           random.choice(['1.0 / 2.0', f'{random.choice(vs)} * {random.choice(["(1.0 / 2.0)", "0.5"])}']))
    body = f'{rt} r = {int_expr(depth(), vs)}; r {op} {rhs}; return r;'
  elif kind == 'call':
    rt = 'uint64_t'
    helpers, params, body = call(i, random.choice(CALL_TYPES))
  elif kind == 'mixed':
    helpers, params, rt, body = mixed(i)
  elif kind == 'structs':
    rt = 'uint64_t'
    helpers, params, body = structs(i, random.choice(CALL_TYPES))
  elif kind == 'arrays':
    rt = 'uint64_t'
    helpers, params, body = arrays(i, random.choice(CALL_TYPES + ['char']))
  elif kind == 'strings':
    rt = 'uint64_t'
    helpers, params, body = strings(i)
  elif kind == 'pre':
    rt = 'uint64_t'
    helpers, params, body = pre(i, random.choice(list(INTS)))
  elif kind == 'loops':
    rt = 'uint64_t'
    helpers, params, body = loops(i)
  else:
    m, rt, _ = random.choice(FIELDS)
    op = random.choice(['+=', '-=', '*=', '&=', '|=', '^=', '<<=', '='])
    rhs = (str(random.choice([1, 3, 7])) if op == '<<=' else
           int_expr(depth(), vs + [f's.{m}']) if op not in ('+=', '-=', '*=', '=') or random.random() < .7
           else '1.0 / 2.0')
    params = [(t, f'p{n}') for n, t, _ in FIELDS] + params
    init = ', '.join(f'p{n}' for n, _, _ in FIELDS)
    body = f'struct BF s = {{ {init} }}; s.{m} {op} {rhs}; return s.{m};'
  args = []
  for _ in range(4):
    args.append([random.choice(FLOAT_ARGS) if t in ('double', 'float') else rand_int(t)
                 for t, _ in params])
  return rt, f'f{i}', params, body, args, kind, helpers


def source(f):
  """The C of the random function `f`, with its helpers."""
  return f[6] + f'{f[0]} {f[1]}({", ".join(f"{t} {v}" for t, v in f[2])}) {{ {f[3]} }}'


def c_arg(t, v):
  if t == 'float':
    return f'{v}f'
  if t == 'double':
    return v
  return f'{v}ull' if v >= 2**63 else f'({v}ll)'


def lean_arg(t, v):
  if t in ('float', 'double'):
    return f'({v} : {"Float32" if t == "float" else "Float"})'
  return f'({v})'


def c_main(fs):
  """A C `main` printing `R i` and the results of the `i`th function on its arguments."""
  c = 'int main(void) {\n  uint64_t bits;\n'
  for i, f in enumerate(fs):
    if f is None:
      continue
    rt, name, params, _, argss, _, _ = f
    c += f'  printf("R {i}");\n'
    for a in argss:
      c += c_print(f, a, ' ')
    c += '  puts("");\n'
  return c + '}\n'


def c_print(f, a, sep):
  """A C statement printing `sep` and the result of the function `f` on the arguments `a`."""
  rt, name, params = f[:3]
  call = f'{name}({", ".join(c_arg(t, v) for (t, _), v in zip(params, a))})'
  if rt == 'double':
    return f'  {{ double d = {call}; memcpy(&bits, &d, 8); printf("{sep}%llu", (unsigned long long)bits); }}\n'
  if rt.startswith('u'):
    return f'  printf("{sep}%llu", (unsigned long long){call});\n'
  return f'  printf("{sep}%lld", (long long){call});\n'


def results(exe):
  out = subprocess.run([exe], capture_output=True, text=True).stdout
  return {int(m[1]): m[2].split() for m in re.finditer(r'^R (\d+)(.*)$', out, re.M)}


def elaborate(path, parts):
  """Writes `parts`, pairs of a function's number (or None) and Lean text, to `path` as one file
  and elaborates it: Lean's output, and the first error in each numbered part."""
  text, line_of = '', {}
  for i, part in parts:
    first = text.count('\n') + 1
    text += part
    if i is not None:
      for line in range(first, text.count('\n') + 1):
        line_of[line] = i
  open(path, 'w').write(text)
  # Lean stops after `maxErrors` errors, 100 by default; `set_option` in the file does not lift it.
  r = subprocess.run(['lake', 'env', 'lean', '-DmaxErrors=1000000', path], capture_output=True,
                     text=True)
  # 1 is for errors in the file. Otherwise the functions after where it stopped would have no result.
  if r.returncode not in (0, 1):
    sys.exit(f'lean exited with {r.returncode} on {path}\n' + (r.stderr or r.stdout)[-2000:])
  errors = {}
  for m in re.finditer(r'^\S*\.lean:(\d+):\d+: error\S*: (.*)$', r.stdout, re.M):
    if int(m[1]) in line_of:
      errors.setdefault(line_of[int(m[1])], m[2])
  return r.stdout, errors


def sem_calls(f, dialect='wrapv'):
  """The Lean that runs the printed function `f` by the semantics, in the dialect `wrapv` or
  `iso`, on each of its inputs."""
  return ', '.join(f'semResult ((c_ast% [{f[1]}]).call .{dialect} 10000 "{f[1]}" [{", ".join(f"({v})" for v in a)}])'
                   for a in f[4])


def chunks(xs):
  return [xs[k:k + CHUNK] for k in range(0, len(xs), CHUNK)]


def printed_results(fs, accepted, decls, out, seed):
  """The results of the functions `accepted`, printed as C and compiled, and why the printer
  rejected the others."""
  o, rejected = '', {}
  for k, chunk in enumerate(chunks(accepted)):
    o_k, rejected_k = elaborate(
        os.path.join(out, f'printed{seed}_{k}.lean'),
        [(None, LEAN_HEAD.replace('public import CStyle\n', 'public import CStyle\npublic import CStyle.PrintProof\n', 1))] +
        [(None, decls[i]) for i in chunk] +
        [(None, 'open CStyle.Ext.Api\n' + SEM_RESULT)] +
        [part for i in chunk for part in (
            (i, f'#eval IO.println ("<<<{i}\\n" ++ c_source% [{fs[i][1]}] ++ ">>>")\n'),
            (None, f'prove_printed {fs[i][1]}\n'),
            (None, f'#eval show Lean.Elab.Command.CommandElabM Unit from do '
                   f'IO.println s!"P {i} {{(← Lean.getEnv).contains `{fs[i][1]}.printed}} '
                   f'{{(← Lean.getEnv).contains `{fs[i][1]}.printed_iso}}"\n'),
            (None, f'#eval IO.println ("S {i} " ++ " ".intercalate [{sem_calls(fs[i])}])\n'),
            (None, f'#eval IO.println ("I {i} " ++ " ".intercalate [{sem_calls(fs[i], 'iso')}])\n'))])
    o += o_k
    rejected |= rejected_k
  texts = {int(m[1]): m[2] for m in re.finditer(r'<<<(\d+)\n(.*?)>>>', o, re.S)}
  sem = {int(m[1]): m[2].split() for m in re.finditer(r'^S (\d+)(.*)$', o, re.M)}
  # The same runs under ISO C, for Cerberus.
  sem_iso = {int(m[1]): m[2].split() for m in re.finditer(r'^I (\d+)(.*)$', o, re.M)}
  # Whether it is proved, and whether under ISO C.
  proved = {int(m[1]): (m[2] == 'true', m[3] == 'true')
            for m in re.finditer(r'^P (\d+) (true|false) (true|false)$', o, re.M)}
  paths = []
  for i, text in texts.items():
    paths.append(os.path.join(out, f'printed{seed}_{i}.c'))
    open(paths[-1], 'w').write(text)
  main_c = os.path.join(out, f'printed{seed}.c')
  protos = ''.join(f'{f[0]} {f[1]}({", ".join(t for t, _ in f[2])});\n'
                   for i, f in enumerate(fs) if i in texts)
  open(main_c, 'w').write(
      '#include <stdint.h>\n#include <stdbool.h>\n#include <stdio.h>\n#include <string.h>\n' +
      protos + c_main([f if i in texts else None for i, f in enumerate(fs)]))
  # `-funsigned-char`, as in the kernel and on ARM64 Linux: the printed C must not rely on `char`
  # being signed, as the core's is. GCC builds it with UBSan, to stop at what C leaves undefined;
  # Clang builds it as it would ship, since its optimizer reads C differently: it left a static
  # union initialized through a short member undefined past it, where GCC zeroes it.
  builds = {'gcc': ['-Wall', '-Wextra', '-Wno-unused', '-Wno-type-limits', '-Wno-div-by-zero',
                    '-fsanitize=undefined', '-fno-sanitize-recover']}
  if shutil.which('clang'):
    builds['clang'] = ['-Wall', '-Wextra', '-Wno-unused', '-Wno-unused-parameter', '-Wno-type-limits']
  else:
    print('  clang not found: the printed C is compiled with GCC only')
  got = {}
  for cc, flags in builds.items():
    exe = os.path.join(out, f'printed{seed}_{cc}')
    r = subprocess.run([cc, '-std=gnu11', '-O1', '-fwrapv', '-funsigned-char', *flags, main_c, *paths,
                        '-o', exe], capture_output=True, text=True)
    if r.returncode:
      sys.exit(r.stderr[:4000])
    for w in sorted({m[0] for m in re.finditer(r'\[-W[a-z-]+\]', r.stderr)}):
      print(f'  {cc} warns about the printed C:', w)
    got[cc] = results(exe)
  return got, sem, sem_iso, rejected, texts, proved


# The top-level declarations `c_source%` prints before the functions, and the name each declares:
# a struct or union, the check of its size, and a static variable.
DECLS = (r'^(?:struct|union) (\w+) \{\n(?:[^\n]*\n)*?\};\n'
         r'|^_Static_assert\(sizeof\((?:struct|union) (\w+)\)[^\n]*\n'
         r'|^static [^(\n]*?(\w+)(?:\[\d*\])* *(?:=[^\n]*)?;\n')


def used_only(text):
  """The printed C `text` without the types and static variables it declares for other functions,
  which Cerberus would elaborate too: it fails on some, as on an array of unions initialized
  through a member."""
  # `c_source% [f]` prints every declaration of the module, not only those `f` reaches; once it
  # prints only those, this goes. A removal it should not make leaves C the oracles fail to
  # compile, which `compare_oracles` counts as a difference.
  while True:
    decls = collections.defaultdict(list)
    for m in re.finditer(DECLS, text, re.M):
      decls[next(g for g in m.groups() if g)].append(m.span())
    for name, spans in decls.items():
      rest = text
      for a, b in reversed(spans):
        rest = rest[:a] + rest[b:]
      if not re.search(rf'\b{name}\b', rest):
        text = rest
        break
    else:
      return re.sub(r'\n{3,}', '\n\n', text)


def oracle_program(f, text, inputs):
  """The printed function `f` (`text`, as `c_source%` prints it) with a `main` that prints its
  result on the `k`th of its inputs, `k` given as `-DK=k`: one call a run, so that an input whose
  call is undefined stops no other's."""
  c = used_only(text) + '\n#include <stdio.h>\n#include <string.h>\n\nint main(void) {\n  uint64_t bits;\n'
  for n, k in enumerate(inputs):
    c += f'#{"if" if n == 0 else "elif"} K == {k}\n' + c_print(f, f[4][k], '')
  return c + '#endif\n  printf("\\n");\n  return 0;\n}\n'


def run_oracle(image, command, out, cases):
  """Runs `command`, a shell command of the files `$0` (a C program) and `$1` (the input `-DK`
  picks), in the Docker image `image` on every pair in `cases`, 16 at a time, with `out` mounted
  read-only as the working directory: each run's output, by its pair."""
  # Each run writes its output inside the container, printed whole after the last, so that runs
  # in parallel do not interleave and nothing in `out` is left owned by the container's user.
  script = ('eval $(opam env 2>/dev/null); mkdir -p /tmp/r; '
            f'xargs -P 16 -n 2 sh -c \'timeout 120 {command} > /tmp/r/$0-$1 2>&1\' < cases.txt; '
            'while read -r p k; do echo "=== $p $k"; cat "/tmp/r/$p-$k"; done < cases.txt')
  open(os.path.join(out, 'cases.txt'), 'w').write(''.join(f'{p} {k}\n' for p, k in cases))
  r = subprocess.run(['docker', 'run', '--rm', '-v', f'{os.path.abspath(out)}:/w:ro', '-w', '/w',
                      '--entrypoint', 'sh', image, '-c', script], capture_output=True, text=True)
  runs = re.split(r'^=== (\S+) (\d+)\n', r.stdout, flags=re.M)
  got = {(runs[n], int(runs[n + 1])): runs[n + 2] for n in range(1, len(runs) - 2, 3)}
  if r.returncode or len(got) != len(cases):
    sys.exit(f'{image} failed ({r.returncode}):\n' + (r.stderr or r.stdout)[-2000:])
  return got


def cerberus_answer(text):
  """What a run of `cerberus --exec --batch` says: the value printed, or `undefined` and the kind
  of undefined behaviour Cerberus names, as `undefined UB036_exceptional_condition`."""
  if m := re.match(r'(?:Time spent.*\n)?Defined \{.*?stdout: "(.*?)\\n"', text):
    return m[1]
  if re.match(r'(?:Time spent.*\n)?Undefined \{', text):
    m = re.search(r'ub: "(\w+)"', text)
    return f'undefined {m[1] if m else "?"}'
  return 'error: ' + (' '.join(text.split())[:300] or 'no output, as when the run times out')


def compcert_answer(text):
  """What a run of `ccomp -interp` says: the value printed, or `undefined`."""
  if 'ERROR: Undefined behavior' in text:
    return 'undefined'
  lines = text.strip().splitlines()
  return lines[0] if len(lines) == 1 else 'error: ' + (' '.join(text.split())[:300] or 'no output')


def oracle_results(fs, texts, sem, out, seed, cerberus, compcert):
  """The answers of Cerberus and of CompCert's interpreter, those whose image is given, on each
  input of each printed function whose run the semantics covers, {name: {(i, k): answer}}, and
  the program each function was run as, {i: text}."""
  cases, programs = [], {}
  for i in sorted(texts):
    inputs = [k for k, s in enumerate(sem.get(i, [])) if s not in ('outside', 'fuel')]
    if inputs:
      programs[i] = oracle_program(fs[i], texts[i], inputs)
      open(os.path.join(out, f'oracle{seed}_{i}.c'), 'w').write(programs[i])
      cases += [(i, k) for k in inputs]
  files = [(f'oracle{seed}_{i}.c', k) for i, k in cases]
  got = {}
  if cerberus:
    runs = run_oracle(cerberus, 'cerberus --exec --batch -DK=$1 $0', out, files)
    got['cerberus'] = {c: cerberus_answer(runs[p]) for c, p in zip(cases, files)}
  if compcert:
    runs = run_oracle(compcert, 'ccomp -interp -quiet -DK=$1 $0', out, files)
    got['compcert'] = {c: compcert_answer(runs[p]) for c, p in zip(cases, files)}
  return got, programs


# A string literal with the escape `\?`, which the pinned Cerberus fails to decode, with this
# message: the one failure of it on printed C that is known.
ESCAPE = re.compile(r'"(?:[^"\\\n]|\\.)*\\\?')
ESCAPE_FAILURE = 'decode_character_constant'


def judge(name, want, got, program):
  """How the answer `got` of the oracle `name` on a run of `program` compares with the
  semantics' `want`: `same`, `failed` (Cerberus's known failure on `\\?`) or `differ`."""
  if got == want or (want == 'undefined' and got.startswith('undefined ')):
    return 'same'
  if (name == 'cerberus' and got.startswith('error: ') and ESCAPE_FAILURE in got and
      ESCAPE.search(program)):
    return 'failed'
  return 'differ'


def compare_oracles(fs, sems, oracles, programs):
  """Prints how the semantics' answers, `sems[name]` for the oracle `name`, compare with the
  oracles' (see `judge`): the number that differ.

  Cerberus follows ISO C, and is compared with the semantics' ISO dialect; CompCert C wraps
  signed overflow, and is compared with `-fwrapv`. Their answers must be the same: the same
  value, or undefined in both, of whatever kind Cerberus names. A run Cerberus fails on the escape
  `\\?` in a string, which GCC and Clang compile, is counted; any other failure or timeout of
  an oracle is a difference."""
  differ = 0
  for name, answers in oracles.items():
    counts = collections.Counter()
    for (i, k), got in sorted(answers.items()):
      want = sems[name][i][k]
      verdict = judge(name, want, got, programs[i])
      counts[verdict] += 1
      if verdict != 'same':
        f = fs[i]
        print(f'{name.upper()} {"DIFF" if verdict == "differ" else "FAILED"}', source(f),
              f[4][k], 'semantics', want, name, got)
    undefined = sum(a.startswith('undefined') for a in answers.values())
    print(f'  semantics against {name}: {counts["same"]} same ({undefined} undefined), '
          f'{counts["differ"]} differ' +
          (f', {counts["failed"]} that it failed to run on `\\?`' if name == 'cerberus' else '') +
          f', of {len(answers)} inputs of {len({i for i, _ in answers})} functions')
    differ += counts['differ']
  return differ


def self_test():
  """Checks that `compare_oracles` counts as a difference each answer it must, on made-up ones."""
  plain, escape = 'int32_t f0(int32_t x) { return x; }', 'static int8_t g[3] = "\\?";'
  bad = 'error: cerberus: internal error: decode_character_constant, started like an octal constant'
  cases = [  # oracle, semantics, oracle's answer, program, verdict
      ('cerberus', '5', '5', plain, 'same'),
      ('cerberus', 'undefined', 'undefined UB036_exceptional_condition', plain, 'same'),
      ('cerberus', 'undefined', 'undefined UB045a_division_by_zero', plain, 'same'),
      ('cerberus', '5', bad, escape, 'failed'),
      ('cerberus', '5', '6', plain, 'differ'),
      ('cerberus', 'undefined', '6', plain, 'differ'),
      ('cerberus', '5', 'undefined UB036_exceptional_condition', plain, 'differ'),
      ('cerberus', '5', 'undefined UB_CERB002a_out_of_bound_load', plain, 'differ'),
      ('cerberus', 'outside', 'undefined UB036_exceptional_condition', plain, 'differ'),
      ('cerberus', '5', bad, plain, 'differ'),
      ('cerberus', '5', 'error: no output, as when the run times out', escape, 'differ'),
      ('compcert', '5', '5', plain, 'same'),
      ('compcert', 'undefined', 'undefined', plain, 'same'),
      ('compcert', '5', 'undefined', plain, 'differ'),
      ('compcert', 'undefined', '5', plain, 'differ'),
      ('compcert', '5', 'error: Stuck state', escape, 'differ'),
  ]
  for name, want, got, program, verdict in cases:
    assert judge(name, want, got, program) == verdict, (name, want, got, verdict)
  # Each case run through `compare_oracles` as an input of its own, with its own program.
  f = ('int32_t', 'f0', [('int32_t', 'x')], 'return x;', [[k] for k in range(len(cases))], 'expr', '')
  sem = {0: [c[1] for c in cases]}
  for k, (name, _, got, program, verdict) in enumerate(cases):
    with contextlib.redirect_stdout(io.StringIO()):
      n = compare_oracles([f], {name: sem}, {name: {(0, k): got}}, {0: program})
    assert n == (verdict == 'differ'), (name, got, verdict)


def record(path, seed, fs, decls, answers):
  """Writes the functions Cerberus ran, and its answers, as a Lean module whose `#guard`s check
  the semantics against them."""
  answers = {c: a for c, a in answers.items() if not a.startswith('error: ')}
  ran = sorted({i for i, _ in answers})
  name = os.path.splitext(os.path.basename(path))[0]
  text = ('module\npublic import CStyle\nmeta import CStyle\n\n'
          '/-! Random functions run by their semantics (`CStyle.CSem`) under ISO C, against Cerberus\'s\n'
          'answers for their printed C (`cerberus --exec`, in the image pinned in\n'
          '`docs/compilers/fuzz.py`).\n'
          f'Generated by `docs/compilers/fuzz.py {seed} {len(fs)} --printed --cerberus --record\n'
          f'{path}`: do not edit. -/\n\nset_option linter.all false\n\n'
          f'namespace CStyleTest.{name}\n\n' +
          ''.join(decls[i] for i in ran) + '\nopen CStyle.Ext.Api\n\n' + SEM_RESULT +
          '\n/-- Whether the semantics\' answer `s`, under ISO C, agrees with Cerberus\'s `c`: the same\n'
          'value, or undefined in both, of whatever kind Cerberus names. -/\n'
          'def cerberus (s c : String) : Bool := s == c || (s == "undefined" && c.startsWith "undefined ")\n')
  for i in ran:
    f = fs[i]
    text += f'\ndef {f[1]}_ast : CStyle.CAst.Prog := c_ast% [{f[1]}]\n'
    for k in sorted(k for j, k in answers if j == i):
      call = f'{f[1]}_ast.call .iso 10000 "{f[1]}" [{", ".join(f"({v})" for v in f[4][k])}]'
      text += f'#guard cerberus (semResult ({call})) "{answers[(i, k)]}"\n'
  open(path, 'w').write(text + f'\nend CStyleTest.{name}\n')


def main():
  ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
  ap.add_argument('seed', type=int, nargs='?')
  ap.add_argument('count', type=int, nargs='?')
  ap.add_argument('--keep', help='write the C and Lean files here, and keep them')
  ap.add_argument('--printed', action='store_true',
                  help='also compare the functions printed as C by c_source%%')
  ap.add_argument('--cerberus', nargs='?', const=CERBERUS, metavar='IMAGE',
                  help='with --printed, also compare the semantics with Cerberus, in this Docker '
                       'image (by default the one pinned in fuzz.py)')
  ap.add_argument('--compcert', metavar='IMAGE',
                  help="with --printed, also compare the semantics with CompCert's interpreter, in "
                       'this Docker image (built from docs/compilers/compcert.Dockerfile)')
  ap.add_argument('--record', metavar='FILE',
                  help="with --cerberus, write the functions Cerberus ran and its answers to FILE "
                       'as a Lean test of the semantics')
  ap.add_argument('--self-test', action='store_true',
                  help='only check that the comparison with --cerberus and --compcert fails where '
                       'it must, on made-up answers; it runs before every such comparison too')
  args = ap.parse_args()
  if args.self_test:
    self_test()
    print('self-test passed')
    return
  if args.count is None:
    ap.error('SEED and COUNT are needed')
  if (args.cerberus or args.compcert) and not args.printed:
    ap.error('--cerberus and --compcert need --printed')
  if args.record and not args.cerberus:
    ap.error('--record needs --cerberus')
  random.seed(args.seed)
  out = args.keep or tempfile.mkdtemp(prefix='cstyle-fuzz-')
  os.makedirs(out, exist_ok=True)
  fs = [function(i) for i in range(args.count)]

  # `strnlen` is POSIX's.
  c = ('#define _POSIX_C_SOURCE 200809L\n'
       '#include <assert.h>\n#include <stdint.h>\n#include <stdbool.h>\n#include <stdio.h>\n'
       '#include <stdlib.h>\n#include <string.h>\n' + BITS_STRUCT)
  decls = []
  for rt, name, params, body, _, _, helpers in fs:
    decls.append(helpers + f'{rt} {name}({", ".join(f"{t} {v}" for t, v in params)}) {{ {body} }}\n')
    c += decls[-1]
  # What C leaves undefined in these could crash GCC's build: they are not run there.
  c += c_main([None if f[5] in CORE_ONLY else f for f in fs])
  evals = []
  for i, (rt, name, params, _, argss, _, _) in enumerate(fs):
    calls = []
    for a in argss:
      # In Lean, a function takes the static variables it uses before its parameters: `structs`
      # reads `ut{i}`, `strings` `g{i}`. `loops` writes `w{i}` and `n{i}`, which it returns after its
      # result.
      head = {'structs': f'{name} ut{i}', 'strings': f'{name} g{i}',
              'loops': f'{name} w{i} n{i}'}.get(fs[i][5], name)
      call = f'({head} {" ".join(lean_arg(t, v) for (t, _), v in zip(params, a))})'
      if fs[i][5] == 'loops':
        call += '.1'
      calls.append(f'(if {call} then "1" else "0")' if rt == 'bool' else
                   f'toString {call}.toBits' if rt == 'double' else f'toString {call}')
    evals.append(f'#eval "R {i} " ++ " ".intercalate [{", ".join(calls)}]\n')

  cpath, exe = (os.path.join(out, f'fuzz{args.seed}{x}') for x in ('.c', ''))
  open(cpath, 'w').write(c)
  r = subprocess.run(['gcc', '-std=c2x', '-w', '-O0', '-fwrapv', cpath, '-o', exe],
                     capture_output=True, text=True)
  if r.returncode:
    sys.exit(r.stderr[:2000])
  gcc = results(exe)
  o, rejected = '', {}
  for k, chunk in enumerate(chunks(range(len(fs)))):
    # An error in a helper rejects the function too.
    o_k, rejected_k = elaborate(os.path.join(out, f'fuzz{args.seed}_{k}.lean'),
                                [(None, LEAN_HEAD)] + [(i, decls[i]) for i in chunk] +
                                [(None, evals[i]) for i in chunk])
    o += o_k
    rejected |= rejected_k
  core = {int(m[1]): m[2].split() for m in re.finditer(r'"R (\d+)((?: [^ "]+)*)"', o)}
  if not core:
    sys.exit('no results from Lean; does `lake build` pass?\n' + o[:2000])

  same = differ = missing = 0
  for i, f in enumerate(fs):
    if i in rejected or (f[5] in CORE_ONLY and i in core):
      continue
    if i not in core:
      print('NO RESULT', f[:4])
      missing += 1
    elif core[i] != gcc[i]:
      differ += 1
      print('DIFF', source(f),
            f[4], 'gcc', gcc[i], 'core', core[i])
    else:
      same += 1
  print(f'seed {args.seed}: {same} same, {differ} differ, {missing} without a result, '
        f'{len(rejected)} rejected, {sum(f[5] in CORE_ONLY and i in core for i, f in enumerate(fs))} not compared with GCC')
  kinds = collections.Counter(f[5] for f in fs)
  kept = collections.Counter(f[5] for i, f in enumerate(fs) if i not in rejected)
  print('  compared by kind: ' + ', '.join(f'{k} {kept[k]}/{kinds[k]}' for k in sorted(kinds)))
  reasons = collections.Counter(re.sub(r'`[^`]*`', '_', e)[:100] for e in rejected.values())
  for reason, n in reasons.most_common(6):
    print(f'  {n:5} {reason}')
  if args.printed:
    accepted = [i for i in range(len(fs)) if i in core and i not in rejected]
    printed, sem, sem_iso, refused, texts, proved = printed_results(fs, accepted, decls, out, args.seed)
    lost = sorted(set(accepted) - set(texts) - set(refused))
    for i in lost:
      print('NO PRINTED RESULT', fs[i][:4])
    missing += len(lost)
    wrong = 0
    for i in sorted(texts):
      differs = {cc: r.get(i) for cc, r in printed.items() if r.get(i) != core[i]}
      # An input whose run the semantics does not cover (a struct, a string...) is compared by the C
      # alone.
      ran = sem.get(i)
      if ran is None or len(ran) != len(core[i]) or any(x not in (y, 'outside') for x, y in zip(ran, core[i])):
        differs['semantics'] = ran
      if differs:
        wrong += 1
        f = fs[i]
        print('PRINTED DIFF', source(f),
              f[4], 'core', core[i], *(x for cc, r in differs.items() for x in (cc, r)))
    unknown = sorted(set(texts) - set(proved))
    for i in unknown:
      print('NO PROOF RESULT', fs[i][:4])
    missing += len(unknown)
    print(f'  printed as C, compiled by {" and ".join(printed)}: {len(texts) - wrong} same, {wrong} differ, '
          f'{len(refused)} rejected, {len(lost)} without a result; '
          f'{sum(proved[i][0] for i in texts if i in proved)} of {len(texts)} proved by prove_printed '
          f'({sum(proved[i][1] for i in texts if i in proved)} under ISO C), {len(unknown)} without an answer')
    printed_kinds = collections.Counter(fs[i][5] for i in texts)
    print('  printed by kind: ' +
          ', '.join(f'{k} {printed_kinds[k]}/{kept[k]}' for k in sorted(kinds)))
    for reason, n in collections.Counter(re.sub(r'`[^`]*`', '_', e)[:100] for e in refused.values()).most_common(6):
      print(f'  {n:5} {reason}')
    differ += wrong
    if args.cerberus or args.compcert:
      self_test()
      oracles, programs = oracle_results(fs, texts, sem, out, args.seed, args.cerberus, args.compcert)
      wrong = compare_oracles(fs, {'cerberus': sem_iso, 'compcert': sem}, oracles, programs)
      # A difference is a bug to fix, not an answer to record.
      if args.record and not wrong:
        record(args.record, args.seed, fs, decls, oracles['cerberus'])
      differ += wrong
  sys.exit(1 if differ or missing else 0)


if __name__ == '__main__':
  main()
