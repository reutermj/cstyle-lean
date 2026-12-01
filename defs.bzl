"""Bazel support for C-style Lean."""

load("@bazel_skylib//rules:write_file.bzl", "write_file")
load("@rules_cc//cc:cc_library.bzl", "cc_library")
load("@rules_cc//cc:cc_test.bzl", "cc_test")
load("@rules_lean//lean:defs.bzl", "lean_binary", "lean_module")

def cstyle_c_structs(name, module, module_name, structs, visibility = None, **kwargs):
    """The C side of structs declared with C's layout (`packed`, or with bit fields).

    Creates:
      <name>: a cc_library with `<name>.h`, the structs' C declarations and the conversions between
        them and their Lean representation, for C code that shares them with Lean.
      <name>_layout_test: a cc_test, built by the registered C compiler for the target, that checks
        that every member is where Lean puts it.

    Args:
      name: Name of the cc_library; also the header's name.
      module: The lean_module target declaring the structs.
      module_name: That module's Lean name, e.g. `Net.Packets`.
      structs: The structs' Lean names, e.g. `["Header", "Net.Frame"]`.
      visibility: Visibility of the cc_library.
      **kwargs: Passed to the test, e.g. `target_compatible_with`.
    """
    gen = name + "_gen"
    header = name + ".h"
    test_src = name + "_layout_test.c"

    write_file(
        name = gen + "_src",
        out = gen + "_main.lean",
        content = [
            "module",
            "",
            "import CStyle",
            "import " + module_name,
            "",
            "public def main : List String → IO Unit",
            "  | [\"header\"] => IO.print (CStyle.cHeader [{}])".format(", ".join([s + ".cDecl" for s in structs])),
            "  | [\"test\", header] => IO.print (CStyle.cTest header [{}])".format(", ".join([s + ".cCheck" for s in structs])),
            "  | _ => throw (IO.userError \"usage: header | test <header>\")",
            "",
        ],
    )

    lean_module(
        name = gen + "_main",
        src = gen + "_main.lean",
        module = "CStyleGen_" + name,
        meta_deps = ["@rules_lean//lean/stdlib:Init"],
        public_deps = ["@rules_lean//lean/stdlib:Init"],
        deps = [
            module,
            Label("//:CStyle"),
        ],
    )

    lean_binary(
        name = gen,
        main = gen + "_main",
    )

    native.genrule(
        name = name + "_header",
        outs = [header],
        cmd = "$(execpath :{gen}) header > $@".format(gen = gen),
        tools = [":" + gen],
    )

    native.genrule(
        name = name + "_test_src",
        outs = [test_src],
        cmd = "$(execpath :{gen}) test {header} > $@".format(
            gen = gen,
            header = (native.package_name() + "/" + header) if native.package_name() else header,
        ),
        tools = [":" + gen],
    )

    cc_library(
        name = name,
        hdrs = [header],
        deps = ["@rules_lean//lean:lean_h"],
        visibility = visibility,
    )

    cc_test(
        name = name + "_layout_test",
        srcs = [test_src],
        deps = [":" + name],
        **kwargs
    )
