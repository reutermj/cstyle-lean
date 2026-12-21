"""Bazel support for C-style Lean."""

load("@bazel_skylib//rules:build_test.bzl", "build_test")
load("@bazel_skylib//rules:write_file.bzl", "write_file")
load("@rules_cc//cc:cc_library.bzl", "cc_library")
load("@rules_cc//cc:cc_test.bzl", "cc_test")
load("@rules_lean//lean:defs.bzl", "lean_binary", "lean_module", "lean_test")
load("//checks:defs.bzl", "cstyle_symbol_test")

# Whether CStyle's modules are precompiled: built as shared libraries that `lean` loads while it
# compiles their importers, so C-style code elaborates natively rather than in the interpreter.
# `--@cstyle_lean//:precompile=false` turns it off.
PRECOMPILE = select({
    Label("//:precompiled"): True,
    "//conditions:default": False,
})

def cstyle_c_structs(name, module, module_name, structs, visibility = None, **kwargs):
    """The C side of structs and unions declared with C's layout.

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
        with `export`, after the C declarations of the types they use and the constants of those
        types.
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
            "open CStyle.Ext.Api",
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

def cstyle_c_impl(name, module, module_name, api = None, visibility = None):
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
      api: The name of a `cstyle_c_api` in this package, whose header declares the exports: the
        functions are compiled against it, and the library depends on it. Without it, `<name>.c`
        declares the types the prototypes use itself.
      visibility: Visibility of the cc_library.
    """
    gen = name + "_gen"
    glue = "c_glue% " + module_name
    deps = ["@rules_lean//lean:lean_h"]
    if api:
        api = api.removeprefix(":")
        glue += ' "{}"'.format(_package_path(api + ".h"))
        deps.append(":" + api)

    write_file(
        name = gen + "_src",
        out = gen + "_main.lean",
        content = [
            "module",
            "",
            "import CStyle",
            "import " + module_name,
            "",
            "open CStyle.Ext.Api",
            "",
            "public def main : IO Unit := IO.print ({})".format(glue),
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
        deps = deps,
        # Nothing in Lean refers to these functions: C calls them.
        alwayslink = True,
        visibility = visibility,
    )

_C_TARGETS = ["hosted", "freestanding", "kernel"]

def cstyle_c_source(name, module, module_name, targets, api = None, impl = None, visibility = None, **kwargs):
    """A module's implementations (`implements`) printed as C, which needs nothing of Lean: the
    building block of `cstyle_api`'s `c_targets`, for a module that is not an API's.

    The C functions are the same as `cstyle_c_impl`'s, for C that cannot link Lean's runtime, such
    as a kernel module's. A construct that cannot be printed is an error naming it.

    Creates, for each of `targets`:
      "hosted":
        <name>: a cc_library with `<name>.c`, generated by `c_source%`, for a program with libc,
          built by the toolchain's usual command line.
        <name>_hosted_test: a test that `<name>.c` builds with the toolchain's libc and needs no
          function but the platform functions it calls and libc's (see `cstyle_symbol_test`).
      "freestanding":
        <name>_freestanding: a cc_library of the same file compiled with `-ffreestanding`, for a
          program with no libc.
        <name>_freestanding_test: a test that `<name>.c` builds with `-ffreestanding -fwrapv` and
          only the compiler's own headers, and that the object needs no function but the platform
          functions it calls and the `memcpy`, `memmove`, `memset` and `memcmp` that GCC and Clang
          require of a freestanding environment: no Lean.
      "kernel":
        <name>_kernel: the sources a kernel module builds, in the directory `<name>_kernel/`:
          `<name>.c`, which includes `api`'s header by its bare name, and that header. They need
          the kernel's headers, and nothing here compiles them.
    And for any target:
      <name>_ilp32_test: a test that `<name>.c` fails to compile for a 32-bit target, on its
        assertion that the target is LP64.
      <name>_difftest: with `impl`, a test making the same random calls of both, the functions
        printed and the functions Lean compiled. The functions printed are built with UBSan,
        trapping.

    Args:
      name: Name of the hosted cc_library.
      module: The lean_module target with the implementations. For `<name>_difftest`, its `cc_deps`
        must not define the platform's functions: the test does, with random answers.
      module_name: That module's Lean name, e.g. `Net.Driver`.
      targets: The targets to print the C for, among "hosted", "freestanding" and "kernel".
      api: The name of a `cstyle_c_api` in this package, whose header declares the exports: the C
        includes it. Without it, the C declares the types it uses itself.
      impl: The `cstyle_c_impl` of the same module, to compare with.
      visibility: Visibility of the cc_libraries and the kernel sources.
      **kwargs: Passed to the tests, e.g. `target_compatible_with`.
    """
    for t in targets:
        if t not in _C_TARGETS:
            fail("cstyle_c_source: unknown target {}: the targets are {}".format(repr(t), ", ".join(_C_TARGETS)))
    if not targets:
        fail("cstyle_c_source: give at least one target")

    hosted = "c_source% " + module_name
    kernel = "c_source% " + module_name
    deps = []
    headers = []
    if api:
        api = api.removeprefix(":")
        hosted += ' "{}"'.format(_package_path(api + ".h"))
        kernel += ' "{}"'.format(api + ".h")
        deps.append(":" + api)
        headers.append(":" + api + ".h")
    cases = {"hosted": hosted, "info": "c_source_info% " + module_name}
    if "kernel" in targets:
        cases["kernel"] = kernel
    if impl:
        cases["difftest"] = "c_difftest% " + module_name
    gen = _print_terms(name, module, module_name, cases)

    native.genrule(
        name = name + "_src",
        outs = [name + ".c"],
        cmd = "$(execpath {}) hosted > $@".format(gen),
        tools = [gen],
    )

    native.genrule(
        name = name + "_info",
        outs = [name + ".json"],
        cmd = "$(execpath {}) info > $@".format(gen),
        tools = [gen],
    )

    if "hosted" in targets:
        cc_library(
            name = name,
            srcs = [name + ".c"],
            # Signed overflow wraps in the core.
            copts = ["-fwrapv"],
            deps = deps,
            visibility = visibility,
        )
        cstyle_symbol_test(
            name = name + "_hosted_test",
            src = name + ".c",
            hdrs = headers,
            info = name + ".json",
            target = "hosted",
            **kwargs
        )

    if "freestanding" in targets:
        cc_library(
            name = name + "_freestanding",
            srcs = [name + ".c"],
            copts = ["-ffreestanding", "-fwrapv"],
            deps = deps,
            visibility = visibility,
        )
        cstyle_symbol_test(
            name = name + "_freestanding_test",
            src = name + ".c",
            hdrs = headers,
            info = name + ".json",
            target = "freestanding",
            **kwargs
        )

    # The printer assumes LP64: a 32-bit build must stop on the file's assertion.
    cstyle_symbol_test(
        name = name + "_ilp32_test",
        src = name + ".c",
        hdrs = headers,
        expect_compile_error = "CStyle's C is for LP64 targets",
        target = "ilp32",
        **kwargs
    )

    if "kernel" in targets:
        kdir = name + "_kernel/"
        native.genrule(
            name = name + "_kernel_src",
            outs = [kdir + name + ".c"],
            cmd = "$(execpath {}) kernel > $@".format(gen),
            tools = [gen],
            visibility = visibility,
        )
        srcs = [kdir + name + ".c"]
        if api:
            native.genrule(
                name = name + "_kernel_header",
                srcs = [":" + api + ".h"],
                outs = [kdir + api + ".h"],
                cmd = "cp $< $@",
                visibility = visibility,
            )
            srcs.append(kdir + api + ".h")
        native.filegroup(
            name = name + "_kernel",
            srcs = srcs,
            visibility = visibility,
        )

    if impl:
        test = name + "_difftest"
        native.genrule(
            name = test + "_src",
            outs = [test + ".c"],
            cmd = "$(execpath {}) difftest > $@".format(gen),
            tools = [gen],
        )
        cc_library(
            name = test + "_c",
            srcs = [test + ".c"],
            copts = [
                "-fwrapv",
                # `char` is unsigned in the kernel and on ARM64 Linux: the printed C must not
                # rely on its being signed, as on the hosts the test runs on.
                "-funsigned-char",
                "-fsanitize=undefined",
                "-fsanitize-trap=undefined",
            ],
        )
        write_file(
            name = test + "_run_src",
            out = test + "_run.lean",
            content = [
                "module",
                "",
                "import " + module_name,
                "",
                '@[extern "cstyle_difftest"]',
                "opaque cstyleDifftest : UInt32 → UInt32 → BaseIO UInt32",
                "",
                "public def main : IO UInt32 := cstyleDifftest 200000 1",
                "",
            ],
        )
        lean_module(
            name = test + "_run",
            src = test + "_run.lean",
            module = "CStyleRun_" + test,
            cc_deps = [
                impl,
                ":" + test + "_c",
            ],
            meta_deps = ["@rules_lean//lean/stdlib:Init"],
            public_deps = ["@rules_lean//lean/stdlib:Init"],
            deps = [module],
        )
        lean_test(
            name = test,
            main = test + "_run",
            **kwargs
        )

def _print_terms(name, module, module_name, cases):
    """A program, `:<name>_gen`, that prints the string the Lean term `cases[arg]`, about the
    module `module_name`, stands for, given the argument `arg`. Returns its label."""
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
            "open CStyle.Ext.Api",
            "",
            "public def main : List String → IO Unit",
        ] + ['  | ["{}"] => IO.print ({})'.format(arg, term) for arg, term in cases.items()] + [
            '  | _ => throw (IO.userError "usage: {}")'.format(" | ".join(cases.keys())),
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
    return ":" + gen

def _package_path(file):
    """The path of `file`, in the current package, from the workspace root."""
    return (native.package_name() + "/" + file) if native.package_name() else file

def cstyle_api(name, spec, spec_module, modules = {}, implementation = None, implementation_module = None, c_targets = [], visibility = None, **kwargs):
    """An API written in four parts (docs/writing-an-api.md): its header, its implementation's C
    functions, its implementation printed as C for each target, and the checks that let a reviewer
    skip its proofs.

    Creates:
      <name>: the cc_library of `<name>.h`, the exports' prototypes (see `cstyle_c_api`), with
        `<name>_header_test`.
      <name>_impl: with `implementation`, the cc_library of its C functions, compiled against
        `<name>.h` (see `cstyle_c_impl`). A C program calling them also links the implementation's
        Lean module, and initializes it.
      <name>_c...: for each of `c_targets`, the implementation printed as C that needs nothing of
        Lean, including `<name>.h`, with the tests of that target (see `cstyle_c_source`):
          "hosted": <name>_c, the cc_library of `<name>_c.c`, for a program with libc, and
            <name>_c_hosted_test.
          "freestanding": <name>_c_freestanding, the cc_library of the same file compiled with
            `-ffreestanding`, and <name>_c_freestanding_test.
          "kernel": <name>_c_kernel, a kernel module's sources in `<name>_c_kernel/`: `<name>_c.c`,
            which includes `<name>.h` by its bare name, and `<name>.h`.
        With any, <name>_c_ilp32_test checks that a 32-bit build fails, and <name>_c_difftest
        makes the same random calls of the printed C and of `<name>_impl`. Printing builds the implementation's module, not the refinement proofs
        when they are in a module of their own.
      <name>_check: a lean_module that builds only if the checks of `#check_api` pass: every
        declaration of the modules depends on Lean's standard axioms alone (no `sorry`, no
        `native_decide`), every `prop_` and `witness_` function is proved by `#property` or
        `#witness`, and, with `implementation`, every export is proved refined by `refines`.
      <name>_check_test: a test that builds `<name>_check`.

    Args:
      name: Name of the header's cc_library; also the header's name.
      spec: The lean_module target declaring the exports, with their specs.
      spec_module: That module's Lean name, e.g. `Net.Spec`.
      modules: The other modules to check, properties and proof helpers, as
        `{target: Lean name}`, e.g. `{":Properties": "Net.Properties"}`.
      implementation: The lean_module target with the implementations, and the refinements unless
        they are in `modules`. Without it, exports are not required to have one.
      implementation_module: That module's Lean name.
      c_targets: The targets to print the implementation as C for, among "hosted", "freestanding"
        and "kernel". Needs `implementation`.
      visibility: Visibility of the cc_libraries and the kernel sources.
      **kwargs: Passed to the tests, e.g. `target_compatible_with`.
    """
    if (implementation == None) != (implementation_module == None):
        fail("cstyle_api: give both implementation and implementation_module, or neither")
    if c_targets and not implementation:
        fail("cstyle_api: c_targets prints the implementation, so needs implementation")

    cstyle_c_api(
        name = name,
        module = spec,
        module_name = spec_module,
        visibility = visibility,
        **kwargs
    )

    if implementation:
        cstyle_c_impl(
            name = name + "_impl",
            module = implementation,
            module_name = implementation_module,
            api = name,
            visibility = visibility,
        )

    if c_targets:
        cstyle_c_source(
            name = name + "_c",
            module = implementation,
            module_name = implementation_module,
            targets = c_targets,
            api = name,
            impl = ":" + name + "_impl",
            visibility = visibility,
            **kwargs
        )

    # The checks read each module's private declarations, which `import all` loads.
    checked = [spec_module] + modules.values()
    imports = [spec] + modules.keys()
    clause = ""
    if implementation:
        imports.append(implementation)
        clause = " implementation " + implementation_module
    check = name + "_check"
    write_file(
        name = check + "_src",
        out = check + ".lean",
        content = [
            "module",
            "",
            "import CStyle",
        ] + ["import all " + m for m in checked + ([implementation_module] if implementation else [])] + [
            "",
            "open CStyle.Ext.Api",
            "",
            "#check_api " + ", ".join(checked) + clause,
            "",
        ],
    )

    lean_module(
        name = check,
        src = check + ".lean",
        module = "CStyleCheck_" + name,
        meta_deps = ["@rules_lean//lean/stdlib:Init"],
        deps = [Label("//:CStyle")],
        all_deps = imports,
    )

    build_test(
        name = check + "_test",
        targets = [":" + check],
        **kwargs
    )
