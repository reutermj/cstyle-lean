"""The test that printed C needs nothing but what its target provides."""

load("@rules_cc//cc:action_names.bzl", "ACTION_NAMES")
load("@rules_cc//cc:find_cc_toolchain.bzl", "find_cc_toolchain", "use_cc_toolchain")
load("@rules_cc//cc/common:cc_common.bzl", "cc_common")

_TARGETS = ["hosted", "freestanding", "kernel"]

# As the kernel compiles: signed overflow wraps in the core.
_COPTS = ["-std=gnu11", "-O2", "-fwrapv", "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror"]

def _standin_dir(f, dir):
    """The path of `dir`, a directory of stand-in headers in the package of the header `f`."""
    return "/".join([p for p in [f.owner.workspace_root, f.owner.package, dir] if p])

def _compile(ctx, cc_toolchain, feature_configuration, obj):
    src = ctx.file.src
    target = ctx.attr.target
    inputs = [src] + ctx.files.hdrs
    if target == "hosted":
        # The toolchain's own command line, with its libc.
        variables = cc_common.create_compile_variables(
            feature_configuration = feature_configuration,
            cc_toolchain = cc_toolchain,
            source_file = src.path,
            output_file = obj.path,
            user_compile_flags = _COPTS,
            quote_include_directories = depset([".", ctx.bin_dir.path]),
        )
        args = cc_common.get_memory_inefficient_command_line(
            feature_configuration = feature_configuration,
            action_name = ACTION_NAMES.c_compile,
            variables = variables,
        )
        env = cc_common.get_environment_variables(
            feature_configuration = feature_configuration,
            action_name = ACTION_NAMES.c_compile,
            variables = variables,
        )
    else:
        # No libc: only the stand-ins for the headers the target has. A kernel module is compiled
        # with -D__KERNEL__, as Kbuild does, and finds the API's header next to its source, as
        # Kbuild does: nothing else is on its include path.
        dir = "kernel" if target == "kernel" else "include"
        standins = getattr(ctx.files, "_" + dir + "_headers")
        inputs += standins
        args = _COPTS + ["-ffreestanding", "-nostdinc", "-I" + _standin_dir(standins[0], dir)]
        if target == "kernel":
            args.append("-D__KERNEL__")
        else:
            args += ["-iquote", ".", "-iquote", ctx.bin_dir.path]
        args += ["-c", src.path, "-o", obj.path]
        env = {}
    ctx.actions.run(
        executable = cc_common.get_tool_for_action(
            feature_configuration = feature_configuration,
            action_name = ACTION_NAMES.c_compile,
        ),
        arguments = args,
        env = env,
        inputs = depset(inputs, transitive = [cc_toolchain.all_files]),
        outputs = [obj],
        mnemonic = "CStylePrintedCompile",
        progress_message = "Compiling printed C %{input} for a " + target + " target",
    )

def _cstyle_symbol_test_impl(ctx):
    cc_toolchain = find_cc_toolchain(ctx)
    feature_configuration = cc_common.configure_features(
        ctx = ctx,
        cc_toolchain = cc_toolchain,
        requested_features = ctx.features,
        unsupported_features = ctx.disabled_features,
    )
    obj = ctx.actions.declare_file(ctx.label.name + ".o")
    _compile(ctx, cc_toolchain, feature_configuration, obj)

    check = ctx.attr._check[DefaultInfo]
    executable = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.symlink(output = executable, target_file = ctx.executable._check, is_executable = True)
    runfiles = ctx.runfiles(files = [obj, ctx.file.info]).merge(check.default_runfiles)
    return [
        DefaultInfo(executable = executable, runfiles = runfiles),
        RunEnvironmentInfo(environment = {
            "CSTYLE_EXPECT": ",".join(ctx.attr.expect),
            "CSTYLE_INFO": ctx.file.info.short_path,
            "CSTYLE_OBJECT": obj.short_path,
            "CSTYLE_TARGET": ctx.attr.target,
        }),
    ]

cstyle_symbol_test = rule(
    implementation = _cstyle_symbol_test_impl,
    doc = """A test that printed C builds for a target and needs nothing it lacks.

`src` is compiled with the registered C compiler for `target`: "hosted" by the toolchain's own
command line, with its libc; "freestanding" with `-ffreestanding -nostdinc` and only the stand-ins
in `freestanding/include` for `<stdint.h>`, `<stdbool.h>` and `<stddef.h>`; "kernel" likewise with
`-D__KERNEL__` and only the stand-in in `freestanding/kernel` for `<linux/types.h>`. All with
`-O2 -fwrapv -Wall -Wextra -Werror`. The test fails if the object needs a function that is not a
platform function the file calls (`info`'s `externs`) or one the target provides: libc's when
hosted, `memcpy`, `memmove`, `memset` and `memcmp`, which compilers call, otherwise. A function of
Lean's runtime, `lean_*`, fails on every target.
""",
    attrs = {
        "expect": attr.string_list(
            doc = "The symbols the check must report, for the tests of the check itself: the test " +
                  "passes when it reports exactly these.",
        ),
        "hdrs": attr.label_list(
            allow_files = [".h"],
            doc = "The headers `src` includes: an API's, by its path from the workspace root, or " +
                  "for a kernel module, by its bare name next to `src`.",
        ),
        "info": attr.label(
            allow_single_file = [".json"],
            mandatory = True,
            doc = "`c_source_info%` of the printed file.",
        ),
        "src": attr.label(allow_single_file = [".c"], mandatory = True, doc = "The printed C."),
        "target": attr.string(mandatory = True, values = _TARGETS, doc = "What `src` is built for."),
        "_check": attr.label(
            default = Label("//checks:symbol_check"),
            executable = True,
            cfg = "target",
        ),
        "_include_headers": attr.label(default = Label("//freestanding:include")),
        "_kernel_headers": attr.label(default = Label("//freestanding:kernel")),
    },
    fragments = ["cpp"],
    test = True,
    toolchains = use_cc_toolchain(),
)
