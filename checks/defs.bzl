"""The test that printed C needs nothing but what its target provides."""

load("@rules_cc//cc:action_names.bzl", "ACTION_NAMES")
load("@rules_cc//cc:find_cc_toolchain.bzl", "find_cc_toolchain", "use_cc_toolchain")
load("@rules_cc//cc/common:cc_common.bzl", "cc_common")

# A kernel module is built by the kernel's own build, against its headers: separate work.
_TARGETS = ["hosted", "freestanding"]

# As the kernel compiles: signed overflow wraps in the core.
_COPTS = ["-std=gnu11", "-O2", "-fwrapv", "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror"]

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
        # No libc: -nostdlibinc leaves the compiler's own headers, of which a freestanding
        # environment has <stdint.h>, <stddef.h> and <stdbool.h>, and drops the system's.
        args = _COPTS + [
            "-ffreestanding",
            "-nostdlibinc",
            "-iquote",
            ".",
            "-iquote",
            ctx.bin_dir.path,
            "-c",
            src.path,
            "-o",
            obj.path,
        ]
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
command line, with its libc; "freestanding" with `-ffreestanding -nostdlibinc`, which finds only
the compiler's own headers, such as `<stdint.h>`, `<stddef.h>` and `<stdbool.h>`, and none of a
libc. Both with `-O2 -fwrapv -Wall -Wextra -Werror`. The test fails if the object needs a function
that is not a platform function the file calls (`info`'s `externs`) or one the target provides:
libc's when hosted; otherwise `memcpy`, `memmove`, `memset` and `memcmp`, which GCC and Clang
require of a freestanding environment and call for a struct copy. A function of Lean's runtime,
`lean_*`, fails on every target.
""",
    attrs = {
        "expect": attr.string_list(
            doc = "The symbols the check must report, for the tests of the check itself: the test " +
                  "passes when it reports exactly these.",
        ),
        "hdrs": attr.label_list(
            allow_files = [".h"],
            doc = "The headers `src` includes: an API's, by its path from the workspace root.",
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
    },
    fragments = ["cpp"],
    test = True,
    toolchains = use_cc_toolchain(),
)
