"""Benchmarks comparing C-style Lean with the same source compiled as C."""

load("@rules_cc//cc:defs.bzl", "cc_binary")
load("@rules_lean//lean:defs.bzl", "lean_binary", "lean_module")

# The flags `leanc` compiles Lean's generated C with, so the C side differs only in the source.
_COPTS = [
    "-O3",
    "-DNDEBUG",
    "-ffp-contract=off",
    "-fvisibility=hidden",
    "-w",
]

def cstyle_bench(name, kernel, cref = None):
    """A kernel built as C-style Lean (`<name>_lean`) and as C (`<name>_c`).

    Args:
      name: the kernel's name.
      kernel: a body valid both as C-style Lean and as C that defines `uint64_t run(uint64_t n)`.
        Lines starting with `//@` are metadata for the runner and are dropped.
      cref: the C to compile instead, for a kernel whose C-style Lean is not C (a tagged union).
    """
    module = "K_" + name
    native.genrule(
        name = name + "_lean_src",
        srcs = ["header.lean.in", kernel, "main.lean.in"],
        outs = [module + ".lean"],
        cmd = "(cat $(location header.lean.in); grep -v '^//@' $(location %s); cat $(location main.lean.in)) > $@" % kernel,
        tags = ["manual"],
    )
    c_body = cref or kernel
    native.genrule(
        name = name + "_c_src",
        srcs = ["prelude.c", c_body, "main.c"],
        outs = [name + ".c"],
        cmd = "(cat $(location prelude.c); grep -v '^//@' $(location %s); cat $(location main.c)) > $@" % c_body,
        tags = ["manual"],
    )
    lean_module(
        name = module,
        src = module + ".lean",
        module = module,
        meta_deps = ["@rules_lean//lean/stdlib:Init"],
        public_deps = ["@rules_lean//lean/stdlib:Init"],
        deps = ["//:CStyle"],
        tags = ["manual"],
    )
    lean_binary(
        name = name + "_lean",
        main = ":" + module,
        tags = ["manual"],
    )
    cc_binary(
        name = name + "_c",
        srcs = [name + ".c"],
        copts = _COPTS,
        tags = ["manual"],
    )
