# A kernel module from a proved implementation

`nh_claim` is a Linux kernel module built with DKMS from the worked example of
[docs/writing-an-api.md](../../docs/writing-an-api.md): `nh_claim_core` hands out the cores of a
host's devices, and its implementation is proved to do what its spec says. The module's machines
never need Lean: `src/` holds ordinary C, checked in.

| File in `src/` | Written by | What it is |
|---|---|---|
| `claim_api.h` | Lean (`c_header%`) | The API's types and `nh_claim_core`'s prototype |
| `claim_api_c.c` | Lean (`c_source%`) | The implementation, printed as C |
| `nh_claim.h` | hand | What other modules call, and the status codes |
| `nh_claim_mod.c` | hand | A lock around `nh_claim_core`, exported as `nh_claim_core_locked` |
| `Kbuild`, `Makefile`, `dkms.conf` | hand | The build |

## Building and installing

```sh
make -C src                                  # against the running kernel's headers
make -C src KDIR=/lib/modules/<version>/build
make -C src clean

sudo cp -r src /usr/src/nh_claim-0.1          # with DKMS, rebuilt for each new kernel
sudo dkms install nh_claim/0.1
```

Git ignores what Kbuild writes in `src/`, but `cp -r` would copy it: run `make -C src clean`
first.

It builds with `W=1` and no warnings against Linux 6.1 and 6.12. Kbuild compiles with
`-fno-strict-overflow`, which the printed C needs: signed overflow wraps in the core.

## What is proved, and what is trusted

The spec and its properties (`CStyleTest/ClaimApi/`) are what a reviewer reads. `refines` proves
that the implementation, a Lean function, does what the spec says for any sequence of calls. From
there to the module, these are trusted, and tested rather than proved (see
[docs/printing-c.md](../../docs/printing-c.md)):

- the translation of the implementation to C and its printing, which `claim_api_c_difftest` in
  `CStyleTest/ClaimApi` tests against the code Lean compiles;
- the C compiler;
- the hand-written files, which are short so that they can be read.

What callers may rely on is what the properties say, no more. `prop_claims_are_exclusive`: two
successful claims on the same device hand out different handles. No property compares the handles
of different devices, so callers must not assume they differ.

## What callers must do

The proofs are about calls made one at a time, with each pointer argument its own object. The
module takes care of the first: `nh_claim_core_locked` holds a mutex around each call, so it may
sleep and must not be called in atomic context. Callers still must not pass `NULL` for `out`.
Nothing else in the module may call `nh_claim_core` itself.

## Keeping it current

The two files Lean writes are the kernel target of the worked example's `cstyle_api`
(`c_targets = ["kernel"]`, in [CStyleTest/ClaimApi/BUILD.bazel](../../CStyleTest/ClaimApi/BUILD.bazel)),
`claim_api_c_kernel`. `./bazel test //examples/kernel_module:all` regenerates them and fails if
the copies in `src/` differ, or if `nh_claim.h`'s status codes no longer match the spec's. To
update them:

```sh
./bazel build //CStyleTest/ClaimApi:claim_api_c_kernel
cp bazel-bin/CStyleTest/ClaimApi/claim_api_c_kernel/* examples/kernel_module/src/
```
