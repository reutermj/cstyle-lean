"""The test that printed C needs nothing but what its target provides."""

load("@rules_cc//cc:action_names.bzl", "ACTION_NAMES")
load("@rules_cc//cc:find_cc_toolchain.bzl", "find_cc_toolchain", "use_cc_toolchain")
load("@rules_cc//cc/common:cc_common.bzl", "cc_common")
load("@rules_cc//cc/common:cc_info.bzl", "CcInfo")

# A kernel module is built by the kernel's own build, against its headers: separate work.
# "ilp32" is freestanding for a 32-bit x86 target, which printed C must refuse to build.
_TARGETS = ["hosted", "freestanding", "ilp32"]

# As the kernel compiles: signed overflow wraps in the core.
_COPTS = ["-std=gnu11", "-O2", "-fwrapv", "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror"]

def _compile_command(ctx, cc_toolchain, feature_configuration, obj_path):
    """The compiler, its arguments, environment and inputs, compiling `src` to `obj_path`."""
    src = ctx.file.src
    target = ctx.attr.target
    deps = [d[CcInfo].compilation_context for d in ctx.attr.deps]
    headers = depset(transitive = [c.headers for c in deps])
    includes = depset(transitive = [c.includes for c in deps]).to_list()
    quote_includes = [".", ctx.bin_dir.path] + depset(
        transitive = [c.quote_includes for c in deps],
    ).to_list()
    system_includes = depset(transitive = [c.system_includes for c in deps]).to_list()
    if target == "hosted":
        # The toolchain's own command line, with its libc.
        variables = cc_common.create_compile_variables(
            feature_configuration = feature_configuration,
            cc_toolchain = cc_toolchain,
            source_file = src.path,
            output_file = obj_path,
            user_compile_flags = _COPTS,
            include_directories = depset(includes),
            quote_include_directories = depset(quote_includes),
            system_include_directories = depset(system_includes),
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
        args = _COPTS + (["--target=i686-unknown-linux-gnu"] if target == "ilp32" else [])
        args += ["-ffreestanding", "-nostdlibinc"]
        for d in includes:
            args += ["-I", d]
        for d in quote_includes:
            args += ["-iquote", d]
        for d in system_includes:
            args += ["-isystem", d]
        args += [
            "-c",
            src.path,
            "-o",
            obj_path,
        ]
        env = {}
    return struct(
        tool = cc_common.get_tool_for_action(
            feature_configuration = feature_configuration,
            action_name = ACTION_NAMES.c_compile,
        ),
        args = args,
        env = env,
        inputs = depset([src], transitive = [headers, cc_toolchain.all_files]),
    )

def _cstyle_symbol_test_impl(ctx):
    cc_toolchain = find_cc_toolchain(ctx)
    feature_configuration = cc_common.configure_features(
        ctx = ctx,
        cc_toolchain = cc_toolchain,
        requested_features = ctx.features,
        unsupported_features = ctx.disabled_features,
    )
    check = ctx.attr._check[DefaultInfo]
    executable = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.symlink(output = executable, target_file = ctx.executable._check, is_executable = True)
    progress = "Compiling printed C %{input} for a " + ctx.attr.target + " target"

    if ctx.attr.expect_compile_error:
        # The compile must fail, which would fail the build: the check runs the compiler and logs
        # how it ended, and the test reads the log.
        log = ctx.actions.declare_file(ctx.label.name + ".log")
        cmd = _compile_command(ctx, cc_toolchain, feature_configuration, log.path + ".o")
        ctx.actions.run(
            executable = ctx.executable._compile_probe,
            arguments = ["compile", log.path, cmd.tool] + cmd.args,
            env = cmd.env,
            inputs = cmd.inputs,
            outputs = [log],
            mnemonic = "CStylePrintedCompileProbe",
            progress_message = progress,
        )
        return [
            DefaultInfo(executable = executable, runfiles = ctx.runfiles(files = [log]).merge(check.default_runfiles)),
            RunEnvironmentInfo(environment = {
                "CSTYLE_COMPILE_ERROR": ctx.attr.expect_compile_error,
                "CSTYLE_COMPILE_LOG": log.short_path,
            }),
        ]

    if not ctx.file.info:
        fail("cstyle_symbol_test: give `info`, the `c_source_info%` of the printed file")
    obj = ctx.actions.declare_file(ctx.label.name + ".o")
    cmd = _compile_command(ctx, cc_toolchain, feature_configuration, obj.path)
    ctx.actions.run(
        executable = cmd.tool,
        arguments = cmd.args,
        env = cmd.env,
        inputs = cmd.inputs,
        outputs = [obj],
        mnemonic = "CStylePrintedCompile",
        progress_message = progress,
    )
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
libc; "ilp32" as freestanding, for 32-bit x86 (`--target=i686-unknown-linux-gnu`), where printed C
must fail to compile (`expect_compile_error`). All with `-O2 -fwrapv -Wall -Wextra -Werror`. The
test fails if the object needs a function that is not a platform function the file calls
(`info`'s `externs`) or one the target provides: libc's when hosted; otherwise `memcpy`, `memmove`,
`memset` and `memcmp`, which GCC and Clang require of a freestanding environment and call for a
struct copy. A function of Lean's runtime, `lean_*`, fails on every target.

With `expect_compile_error`, for the tests of the check itself and for a target printed C must not
build for, the test passes only if compiling `src` fails and the compiler prints that text.
""",
    attrs = {
        "expect": attr.string_list(
            doc = "The symbols the check must report, for the tests of the check itself: the test " +
                  "passes when it reports exactly these.",
        ),
        "expect_compile_error": attr.string(
            doc = "What the compiler must print, failing to compile `src`, for the tests of the " +
                  "check itself and for \"ilp32\": the test passes only then, and checks no symbols.",
        ),
        "deps": attr.label_list(
            providers = [CcInfo],
            doc = "The libraries whose headers `src` includes, such as an API's header, found as " +
                  "a `cc_library` depending on them finds them.",
        ),
        "info": attr.label(
            allow_single_file = [".json"],
            doc = "`c_source_info%` of the printed file. Needed unless `expect_compile_error`.",
        ),
        "src": attr.label(allow_single_file = [".c"], mandatory = True, doc = "The printed C."),
        "target": attr.string(mandatory = True, values = _TARGETS, doc = "What `src` is built for."),
        "_check": attr.label(
            default = Label("//checks:symbol_check"),
            executable = True,
            cfg = "target",
        ),
        "_compile_probe": attr.label(
            default = Label("//checks:symbol_check"),
            executable = True,
            cfg = "exec",
        ),
    },
    fragments = ["cpp"],
    test = True,
    toolchains = use_cc_toolchain(),
)
