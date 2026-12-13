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

def cstyle_c_api(name, module, module_name, visibility = None, **kwargs):
    """The C header of a module's API: the prototypes of its `export`s and the types they use.

    Creates:
      <name>: a cc_library with `<name>.h`, the prototype of each function the module declares
        with `export`, after the C declarations of the types they use.
      <name>_header_test: a cc_test that compiles the header as C, which checks the size of each
        struct with C's layout.

    Args:
      name: Name of the cc_library; also the header's name.
      module: The lean_module target declaring the exports.
      module_name: That module's Lean name, e.g. `Net.Api`.
      visibility: Visibility of the cc_library.
      **kwargs: Passed to the test, e.g. `target_compatible_with`.
    """
    gen = name + "_gen"
    header = name + ".h"
    path = (native.package_name() + "/" + header) if native.package_name() else header

    write_file(
        name = gen + "_src",
        out = gen + "_main.lean",
        content = [
            "module",
            "",
            "import CStyle",
            "import " + module_name,
            "",
            "public def main : IO Unit := IO.print (c_header% {})".format(module_name),
            "",
        ],
    )

    lean_module(
        name = gen + "_main",
        src = gen + "_main.lean",
        module = "CStyleGen_" + name,
        meta_deps = [
            "@rules_lean//lean/stdlib:Init",
            Label("//:CStyle"),
        ],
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
        cmd = "$(execpath :{gen}) > $@".format(gen = gen),
        tools = [":" + gen],
    )

    cc_library(
        name = name,
        hdrs = [header],
        visibility = visibility,
    )

    # Included twice: the header compiles as C, and `#pragma once` keeps the second inclusion out.
    write_file(
        name = name + "_test_src",
        out = name + "_header_test.c",
        content = [
            "#include \"{}\"".format(path),
            "#include \"{}\"".format(path),
            "",
            "int main(void) { return 0; }",
            "",
        ],
    )

    cc_test(
        name = name + "_header_test",
        srcs = [name + "_header_test.c"],
        copts = ["-std=c11", "-Wall", "-Wextra", "-Werror"],
        deps = [":" + name],
        **kwargs
    )

def cstyle_c_impl(name, module, module_name, visibility = None):
    """The C functions of a module's implementations (`implements`).

    Each is the C function of its export's name and prototype, which calls the implementation. A
    program calling them links the library and initializes the module, as for any Lean module:
    a Lean program does so itself.

    Creates:
      <name>: a cc_library with `<name>.c`, generated by `c_glue%`.

    Args:
      name: Name of the cc_library.
      module: The lean_module target with the implementations. Its `cc_deps` are the platform's
        functions its implementations call.
      module_name: That module's Lean name, e.g. `Net.Driver`.
      visibility: Visibility of the cc_library.
    """
    gen = name + "_gen"

    write_file(
        name = gen + "_src",
        out = gen + "_main.lean",
        content = [
            "module",
            "",
            "import CStyle",
            "import " + module_name,
            "",
            "public def main : IO Unit := IO.print (c_glue% {})".format(module_name),
            "",
        ],
    )

    lean_module(
        name = gen + "_main",
        src = gen + "_main.lean",
        module = "CStyleGen_" + name,
        meta_deps = [
            "@rules_lean//lean/stdlib:Init",
            Label("//:CStyle"),
        ],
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
        name = name + "_src",
        outs = [name + ".c"],
        cmd = "$(execpath :{gen}) > $@".format(gen = gen),
        tools = [":" + gen],
    )

    cc_library(
        name = name,
        srcs = [name + ".c"],
        deps = ["@rules_lean//lean:lean_h"],
        # Nothing in Lean refers to these functions: C calls them.
        alwayslink = True,
        visibility = visibility,
    )
