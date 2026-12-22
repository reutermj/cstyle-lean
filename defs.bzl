"""Bazel support for C-style Lean."""

load("@bazel_skylib//rules:build_test.bzl", "build_test")
load("@bazel_skylib//rules:write_file.bzl", "write_file")
load("@rules_cc//cc:cc_library.bzl", "cc_library")
load("@rules_cc//cc:cc_test.bzl", "cc_test")
load("@rules_lean//lean:defs.bzl", "LeanModuleInfo", "lean_binary", "lean_module", "lean_test")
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

# Printed C is built for the C environment of the target platform: freestanding for a platform
# saying so (see //environment), hosted otherwise. Signed overflow wraps in the core.
_PRINTED_COPTS = select({
    Label("//environment:is_freestanding"): ["-ffreestanding", "-fwrapv"],
    "//conditions:default": ["-fwrapv"],
})

_PRINTED_TARGET = select({
    Label("//environment:is_freestanding"): "freestanding",
    "//conditions:default": "hosted",
})

def _printed_c(name, src, info, hdrs, deps, visibility, kwargs):
    """The cc_library of printed C, and its tests.

    Both `name` and `<name>_symbol_test` are for the C environment of the target platform;
    `<name>_freestanding_test` checks the file for a freestanding one whatever the platform, and
    `<name>_ilp32_test` that a 32-bit build fails. `hdrs` are the libraries of the headers
    `src` includes.
    """
    cc_library(
        name = name,
        srcs = [src],
        copts = _PRINTED_COPTS,
        deps = hdrs + deps,
        visibility = visibility,
    )
    cstyle_symbol_test(
        name = name + "_symbol_test",
        src = src,
        info = info,
        target = _PRINTED_TARGET,
        deps = hdrs,
        **kwargs
    )

    # The platform picks one environment; a hosted build checks the freestanding one too.
    cstyle_symbol_test(
        name = name + "_freestanding_test",
        src = src,
        info = info,
        target = "freestanding",
        deps = hdrs,
        **kwargs
    )

    # The printer assumes LP64: a 32-bit build must stop on the file's assertion.
    cstyle_symbol_test(
        name = name + "_ilp32_test",
        src = src,
        expect_compile_error = "CStyle's C is for LP64 targets",
        target = "ilp32",
        deps = hdrs,
        **kwargs
    )

def _difftest(name, src, glue, run_src, modules, kwargs):
    """The differential test `name` of printed C against the code Lean compiles.

    The program `src` of `c_difftest%`, built with UBSan, trapping, makes the same random calls of
    the functions printed and of `glue`'s, which call the functions Lean compiled from `modules`.
    `run_src` is the Lean program running it.
    """
    cc_library(
        name = name + "_c",
        srcs = [src],
        copts = [
            "-fwrapv",
            # `char` is unsigned in the kernel and on ARM64 Linux: the printed C must not
            # rely on its being signed, as on the hosts the test runs on.
            "-funsigned-char",
            "-fsanitize=undefined",
            "-fsanitize-trap=undefined",
        ],
    )
    lean_module(
        name = name + "_run",
        src = run_src,
        module = "CStyleRun_" + name,
        cc_deps = [
            glue,
            ":" + name + "_c",
        ],
        meta_deps = ["@rules_lean//lean/stdlib:Init"],
        public_deps = ["@rules_lean//lean/stdlib:Init"],
        deps = modules,
    )
    lean_test(
        name = name,
        main = name + "_run",
        **kwargs
    )

def _difftest_run_lines(module_names):
    """The Lean program running a differential test of the functions of `module_names`."""
    return ["module", ""] + ["import " + m for m in module_names] + [
        "",
        '@[extern "cstyle_difftest"]',
        "opaque cstyleDifftest : UInt32 → UInt32 → BaseIO UInt32",
        "",
        "public def main : IO UInt32 := cstyleDifftest 200000 1",
        "",
    ]

def cstyle_c_source(
        name,
        module,
        module_name,
        api = None,
        impl = None,
        visibility = None,
        **kwargs):
    """A module's implementations (`implements`) printed as C, which needs nothing of Lean, for a
    module that is not an API's (an API's comes from `cstyle_api`).

    The C functions are the same as `cstyle_c_impl`'s, for C that cannot link Lean's runtime, such
    as a kernel module's. A construct that cannot be printed is an error naming it.

    Creates:
      <name>: a cc_library with `<name>.c`, generated by `c_source%`, built for the C environment of
        the target platform (see //environment): with `-ffreestanding` on a freestanding one.
      <name>_symbol_test: a test that `<name>.c` builds for that environment and needs no function
        but the platform functions it calls and what the environment provides (see
        `cstyle_symbol_test`): libc when hosted; when freestanding, only the compiler's own headers
        and the `memcpy`, `memmove`, `memset` and `memcmp` that GCC and Clang require. No Lean.
      <name>_freestanding_test: the same for a freestanding environment, whatever the platform, so
        that a hosted build checks both.
      <name>_ilp32_test: a test that `<name>.c` fails to compile for a 32-bit target, on its
        assertion that the target is LP64.
      <name>_difftest: with `impl`, a test making the same random calls of both, the functions
        printed and the functions Lean compiled. The functions printed are built with UBSan,
        trapping.

    `<name>.c` and `<name>.json`, what `c_source_info%` says of it, are files of the package.

    Args:
      name: Name of the cc_library.
      module: The lean_module target with the implementations. For `<name>_difftest`, its `cc_deps`
        must not define the platform's functions: the test does, with random answers.
      module_name: That module's Lean name, e.g. `Net.Driver`.
      api: The name of a `cstyle_c_api` in this package, whose header declares the exports: the C
        includes it. Without it, the C declares the types it uses itself.
      impl: The `cstyle_c_impl` of the same module, to compare with.
      visibility: Visibility of the cc_library.
      **kwargs: Passed to the tests, e.g. `target_compatible_with`.
    """
    term = "c_source% " + module_name
    hdrs = []
    if api:
        api = api.removeprefix(":")
        term += ' "{}"'.format(_package_path(api + ".h"))
        hdrs.append(":" + api)
    cases = {"hosted": term, "info": "c_source_info% " + module_name}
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

    _printed_c(name, name + ".c", name + ".json", hdrs, [], visibility, kwargs)

    if impl:
        test = name + "_difftest"
        native.genrule(
            name = test + "_src",
            outs = [test + ".c"],
            cmd = "$(execpath {}) difftest > $@".format(gen),
            tools = [gen],
        )
        write_file(
            name = test + "_run_src",
            out = test + "_run.lean",
            content = _difftest_run_lines([module_name]),
        )
        _difftest(test, test + ".c", impl, test + "_run.lean", [module], kwargs)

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

def _header_path(module):
    """The path C includes the header of the API whose spec is `module` by: `Net/Socket.h`.

    `c_header%` names other APIs' headers the same way.
    """
    return module.replace(".", "/") + ".h"

def _cstyle_api_source_impl(ctx):
    spec = ctx.attr.spec[LeanModuleInfo].module
    modules = [m[LeanModuleInfo].module for m in ctx.attr.modules]
    header = _header_path(spec)
    listed = ", ".join(modules)
    kind = ctx.attr.kind
    if kind == "print":
        terms = {
            "header": "c_header% " + spec,
            "c": 'c_source% {} "{}"'.format(listed, header),
            "info": 'c_source_info% {} "{}"'.format(listed, header),
            "glue": 'c_glue% {} "{}"'.format(listed, header),
            "difftest": "c_difftest% " + listed,
        }
        lines = ["module", "", "import CStyle"] + ["import " + m for m in modules] + [
            "",
            "open CStyle.Ext.Api",
            "",
            "/-- Writes the file of the API `{}` its first argument names to the second. -/".format(spec),
            "public def main : List String → IO Unit",
        ] + [
            '  | ["{}", out] => IO.FS.writeFile out ({})'.format(k, t)
            for k, t in terms.items()
        ] + [
            '  | _ => throw (IO.userError "usage: {} <file>")'.format(" | ".join(terms.keys())),
            "",
        ]
    elif kind == "check":
        # The checks read each module's private declarations, which `import all` loads.
        lines = ["module", "", "import CStyle"] + ["import all " + m for m in modules] + [
            "",
            "open CStyle.Ext.Api",
            "",
            "#check_api " + listed,
            "",
        ]
    elif kind == "difftest":
        lines = _difftest_run_lines(modules)
    else:
        # Included twice: the header compiles as C, and `#pragma once` keeps the second one out.
        lines = [
            '#include "{}"'.format(header),
            '#include "{}"'.format(header),
            "",
            "int main(void) { return 0; }",
            "",
        ]
    ctx.actions.write(ctx.outputs.out, "\n".join(lines))

_cstyle_api_source = rule(
    implementation = _cstyle_api_source_impl,
    doc = "A source file generated for an API, from its modules' names.",
    attrs = {
        "kind": attr.string(
            mandatory = True,
            values = ["print", "check", "difftest", "header_test"],
            doc = "The program writing the API's generated files; the module running " +
                  "`#check_api`; the program running the differential test; or the C file " +
                  "including the header.",
        ),
        "modules": attr.label_list(providers = [LeanModuleInfo], doc = "All the API's modules."),
        "out": attr.output(mandatory = True),
        "spec": attr.label(providers = [LeanModuleInfo], mandatory = True),
    },
)

def _cstyle_api_files_impl(ctx):
    spec = ctx.attr.spec[LeanModuleInfo].module
    header = ctx.actions.declare_file(ctx.label.name + "_include/" + _header_path(spec))
    outputs = {
        "c": ctx.outputs.c,
        "difftest": ctx.outputs.difftest,
        "glue": ctx.outputs.glue,
        "header": header,
        "info": ctx.outputs.info,
    }
    for kind, out in outputs.items():
        ctx.actions.run(
            executable = ctx.executable.tool,
            arguments = [kind, out.path],
            outputs = [out],
            mnemonic = "CStylePrint",
            progress_message = "Generating %{output}, of the API " + spec,
        )
    return [
        DefaultInfo(files = depset([header, ctx.outputs.c])),
        OutputGroupInfo(**{kind: depset([out]) for kind, out in outputs.items()}),
    ]

_cstyle_api_files = rule(
    implementation = _cstyle_api_files_impl,
    doc = """The files an API's program (`_cstyle_api_source`'s "print") writes: its header, in
`<name>_include/` at the path of its spec module, and its implementation printed as C, with what
`c_source_info%` says of it, the C functions calling the code Lean compiled, and the differential
test comparing the two.""",
    attrs = {
        "c": attr.output(mandatory = True),
        "difftest": attr.output(mandatory = True),
        "glue": attr.output(mandatory = True),
        "info": attr.output(mandatory = True),
        "spec": attr.label(providers = [LeanModuleInfo], mandatory = True),
        "tool": attr.label(executable = True, cfg = "exec", mandatory = True),
    },
)

def _cstyle_program_output_impl(ctx):
    ctx.actions.run(
        executable = ctx.executable.tool,
        arguments = [ctx.outputs.out.path],
        outputs = [ctx.outputs.out],
        mnemonic = "CStyleWrite",
        progress_message = "Generating %{output}",
    )
    return [DefaultInfo(files = depset([ctx.outputs.out]))]

cstyle_program_output = rule(
    implementation = _cstyle_program_output_impl,
    doc = """The file `out` that the program `tool` writes, given its path as its one argument: such
as a C test that a Lean program prints.""",
    attrs = {
        "out": attr.output(mandatory = True),
        "tool": attr.label(executable = True, cfg = "exec", mandatory = True),
    },
)

def cstyle_api(name, spec, srcs = None, deps = [], visibility = None, **kwargs):
    """An API (docs/writing-an-api.md): its C library, and the checks that let a reviewer skip its
    proofs.

    The API's spec is the module named like it, `spec`, e.g. `Claim.lean`; its other modules,
    properties, proofs, implementation and refinement, nest under it in `Claim/`, as Lean names
    submodules. What each module is comes from what it declares, not from its name, so `srcs` lists
    them all. Gazelle's per-module `lean_module` targets, named by path (`Claim`, `Claim/Proofs`),
    are the API's modules: `Claim/` has no BUILD file of its own, with
    `# gazelle:lean_package_tree` above it. The spec's target is `Claim`, so `name`, that of the C
    library, is another, such as `claim_api`.

    Creates:
      <name>: the cc_library of the API's header and its implementation printed as C, which needs
        nothing of Lean, for the C environment of the target platform (see //environment): with
        `-ffreestanding` on a freestanding one. The header is included by the path of the spec
        module: `Net.Claim` is `"Net/Claim.h"`. It declares the exports, the types in their
        prototypes and the constants of those types, and includes the headers of other APIs for
        their types. The C file holds the implementations, the functions and static variables
        they use and the types the header does not declare. Before an API has an implementation,
        the C file is empty.
      <name>_header_test: compiles the header as C.
      <name>_symbol_test: `<name>.c` builds for the platform's C environment and needs nothing it
        lacks, <name>_freestanding_test: the same for a freestanding environment whatever the
        platform, and <name>_ilp32_test: it fails to build for a 32-bit target (see
        `cstyle_c_source`).
      <name>_difftest: the printed C makes the same random calls as the code Lean compiles.
      <name>_check_test: builds `<name>_check`, a Lean module that builds only if the checks of
        `#check_api` pass on all of `srcs`: every declaration depends on Lean's standard axioms
        alone (no `sorry`, no `native_decide`), every `prop_` and `witness_` function is proved by
        `#property` or `#witness`, and, once a module has an implementation, every export is
        proved refined by `refines`.

    `<name>.c` and `<name>.json`, what `c_source_info%` says of it, are files of the package, and
    `<name>_hdr` is the header, for a consumer that builds C its own way, such as a kernel's.

    Printing the C builds all of `srcs`, proofs included: Bazel cannot tell which modules the
    implementation needs before reading them.

    Args:
      name: The name of the C library, and the prefix of the other targets.
      spec: The file of the API's spec, e.g. `Claim.lean`.
      srcs: The API's Lean files: by default `spec` and every `.lean` file in the directory named
        like it, `Claim/`, and below.
      deps: The `cstyle_api`s of the APIs whose specs this one's imports, whose headers its header
        includes.
      visibility: Visibility of the cc_library and the files above.
      **kwargs: Passed to the tests, e.g. `target_compatible_with`.
    """
    if not spec.endswith(".lean"):
        fail("cstyle_api: spec is the spec's file, such as `Claim.lean`")
    stem = spec.removesuffix(".lean")
    if srcs == None:
        srcs = [spec] + native.glob([stem + "/**/*.lean"], allow_empty = True)
    if spec not in srcs:
        fail("cstyle_api: the spec, {}, is one of srcs".format(spec))
    for sub in native.subpackages(include = [stem, stem + "/**"], allow_empty = True):
        fail(("cstyle_api: {} has a BUILD file, so its modules are not this package's: " +
              "remove it, with `# gazelle:lean_package_tree` in this BUILD file or one above")
            .format(sub))
    modules = [":" + s.removesuffix(".lean") for s in srcs]
    spec = ":" + stem

    for kind, out in [
        ("print", name + "_gen.lean"),
        ("check", name + "_check.lean"),
        ("difftest", name + "_difftest_run.lean"),
        ("header_test", name + "_header_test.c"),
    ]:
        _cstyle_api_source(
            name = out.replace(".", "_") + "_src",
            kind = kind,
            modules = modules,
            out = out,
            spec = spec,
        )

    gen = name + "_gen"
    lean_module(
        name = gen + "_main",
        src = gen + ".lean",
        module = "CStyleGen_" + name,
        meta_deps = [
            "@rules_lean//lean/stdlib:Init",
            Label("//:CStyle"),
        ],
        public_deps = ["@rules_lean//lean/stdlib:Init"],
        deps = modules + [Label("//:CStyle")],
    )
    lean_binary(
        name = gen,
        main = gen + "_main",
    )

    files = name + "_files"
    _cstyle_api_files(
        name = files,
        c = name + ".c",
        difftest = name + "_difftest.c",
        glue = name + "_glue.c",
        info = name + ".json",
        spec = spec,
        tool = ":" + gen,
        visibility = visibility,
    )
    native.filegroup(
        name = name + "_hdr",
        srcs = [":" + files],
        output_group = "header",
        visibility = visibility,
    )

    header = name + "_header"
    cc_library(
        name = header,
        hdrs = [":" + name + "_hdr"],
        strip_include_prefix = files + "_include",
        deps = deps,
    )
    cc_test(
        name = name + "_header_test",
        srcs = [name + "_header_test.c"],
        copts = ["-std=c11", "-Wall", "-Wextra", "-Werror"],
        deps = [":" + header],
        **kwargs
    )

    _printed_c(name, name + ".c", name + ".json", [":" + header], deps, visibility, kwargs)

    glue = name + "_glue"
    cc_library(
        name = glue,
        srcs = [glue + ".c"],
        deps = [
            ":" + header,
            "@rules_lean//lean:lean_h",
        ],
        # Nothing in Lean refers to these functions: C calls them.
        alwayslink = True,
    )
    _difftest(
        name + "_difftest",
        name + "_difftest.c",
        ":" + glue,
        name + "_difftest_run.lean",
        modules,
        kwargs,
    )

    check = name + "_check"
    lean_module(
        name = check,
        src = check + ".lean",
        module = "CStyleCheck_" + name,
        meta_deps = ["@rules_lean//lean/stdlib:Init"],
        deps = [Label("//:CStyle")],
        all_deps = modules,
    )
    build_test(
        name = check + "_test",
        targets = [":" + check],
        **kwargs
    )
