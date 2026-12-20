"""Benchmarks comparing C-style Lean with the same source compiled as C."""

load("@bazel_skylib//rules:write_file.bzl", "write_file")
load("@rules_cc//cc:defs.bzl", "cc_binary", "cc_library")
load("@rules_lean//lean:defs.bzl", "lean_binary", "lean_module", "lean_test")

# The flags `leanc` compiles Lean's generated C with, so the C side differs only in the source.
_COPTS = [
    "-O3",
    "-DNDEBUG",
    "-ffp-contract=off",
    "-fvisibility=hidden",
    "-w",
]

def cstyle_bench(name, kernel, cref = None, prints = False):
    """A kernel built as C-style Lean (`<name>_lean`) and as C (`<name>_c`), and printed as C.

    `<name>_printed.c` is `run` and the functions it calls printed by `c_source%`, or an `#error`
    with the reason the printer refuses them; `<name>_printed.json` is their `c_source_info%`, from
    which `cstyle_printing_table` writes `bench/printing.md`.

    Args:
      name: the kernel's name.
      kernel: a body valid both as C-style Lean and as C that defines `uint64_t run(uint64_t n)`.
        Lines starting with `//@` are metadata for the runner and are dropped.
      cref: the C to compile instead, for a kernel whose C-style Lean is not C.
      prints: whether `c_source%` prints the kernel. If so, `<name>_printed_difftest` compares
        `run` printed as C, built with UBSan, with `run` compiled by Lean.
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

    _printed(name, kernel, prints)

def _printed(name, kernel, prints):
    gen = name + "_printed_gen"
    native.genrule(
        name = gen + "_src",
        srcs = ["header.lean.in", kernel, "printed.lean.in"],
        outs = ["KP_" + name + ".lean"],
        cmd = "(cat $(location header.lean.in); echo 'import bench.Printed'; grep -v '^//@' $(location %s); cat $(location printed.lean.in)) > $@" % kernel,
    )
    lean_module(
        name = gen + "_main",
        src = "KP_" + name + ".lean",
        module = "KP_" + name,
        meta_deps = [
            "@rules_lean//lean/stdlib:Init",
            ":Printed",
        ],
        public_deps = ["@rules_lean//lean/stdlib:Init"],
        deps = [
            "//:CStyle",
            ":Printed",
        ],
    )
    lean_binary(
        name = gen,
        main = gen + "_main",
    )
    native.genrule(
        name = name + "_printed_src",
        outs = [name + "_printed.c"],
        cmd = "$(execpath :{gen}) > $@".format(gen = gen),
        tools = [":" + gen],
    )
    native.genrule(
        name = name + "_printed_info",
        outs = [name + "_printed.json"],
        cmd = "$(execpath :{gen}) info > $@".format(gen = gen),
        tools = [":" + gen],
    )
    if not prints:
        return

    test = name + "_printed_difftest"
    cc_library(
        name = test + "_c",
        srcs = [name + "_printed.c"],
        copts = [
            # Signed overflow wraps in the core.
            "-fwrapv",
            "-fsanitize=undefined",
            "-fsanitize-trap=undefined",
            "-Drun=cstyle_printed_run",
        ],
    )
    native.genrule(
        name = test + "_lean_src",
        srcs = ["header.lean.in", kernel, "difftest.lean.in"],
        outs = ["KD_" + name + ".lean"],
        cmd = "(cat $(location header.lean.in); grep -v '^//@' $(location %s); cat $(location difftest.lean.in)) > $@" % kernel,
    )
    lean_module(
        name = "KD_" + name,
        src = "KD_" + name + ".lean",
        module = "KD_" + name,
        cc_deps = [":" + test + "_c"],
        meta_deps = ["@rules_lean//lean/stdlib:Init"],
        public_deps = ["@rules_lean//lean/stdlib:Init"],
        deps = ["//:CStyle"],
    )
    lean_test(
        name = test,
        main = ":KD_" + name,
    )

def _cstyle_printing_table_impl(ctx):
    out = ctx.outputs.out
    infos = {f.basename: f for f in ctx.files.infos}
    args = ctx.actions.args()
    args.add(out)
    args.add(",".join(ctx.attr.difftested))
    for k in ctx.files.kernels:
        name = k.basename.removesuffix(".c")
        info = infos.get(name + "_printed.json")
        if not info:
            fail("{}: no {}_printed.json in infos".format(ctx.label, name))
        args.add_all([name, k, info])
    ctx.actions.run(
        executable = ctx.executable._table,
        arguments = [args],
        inputs = ctx.files.kernels + ctx.files.infos,
        outputs = [out],
        mnemonic = "CStylePrintingTable",
        progress_message = "Writing %{output}",
    )
    return [DefaultInfo(files = depset([out]))]

cstyle_printing_table = rule(
    implementation = _cstyle_printing_table_impl,
    doc = """`out`: for each kernel, whether `c_source%` prints it and why not, from
`<kernel>_printed.json`. Fails on an outcome it does not expect: a kernel that prints and is not in
`difftested`, or one in `difftested` that does not print. A printer error that is not a refusal
fails the build of the kernel's `c_source_info%` before.""",
    attrs = {
        "difftested": attr.string_list(doc = "The kernels with a difftest."),
        "infos": attr.label_list(allow_files = [".json"], doc = "Each kernel's `c_source_info%`."),
        "kernels": attr.label_list(allow_files = [".c"], doc = "The kernels, `<kernel>.c`."),
        "out": attr.output(mandatory = True, doc = "The table, in Markdown."),
        "_table": attr.label(
            default = Label("//bench:printing_table_bin"),
            executable = True,
            cfg = "exec",
        ),
    },
)
