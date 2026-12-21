# Writing an API in four parts

This is one way to build a C API with cstyle-lean, one the library supports directly: an API that
is specified, proved and implemented fast. It is not the only way to use cstyle-lean. Code that
wants only C syntax in Lean, proofs in another shape, or no proofs at all is supported as well,
and no feature of the library depends on this pattern.

The pattern has four parts:

1. **API and spec**, in one declaration: what one call does.
2. **Properties**: what the API promises, most often about sequences of calls.
3. **Proof helpers**: lemmas and tactics that prove the properties.
4. **Fast implementation**, proved equivalent to the spec, so every property holds for it too.

The spec says how one call behaves: it is operational, and it runs. The properties say what is
guaranteed: they are declarative. Everything a reviewer reads, parts 1 and 2, is plain C, and
what the API promises is as little as callers need, so the implementation stays free to optimize.

The worked example is in [CStyleTest/ClaimApi/](../CStyleTest/ClaimApi): a host with devices,
each with cores, and `nh_claim_core`, which hands out a free core.

The pattern's syntax is an extension of C, `CStyle.Ext.Api`, which each file of the API opens
after its imports:

```lean
module

public import CStyle

open CStyle.Ext.Api
```

Without it the file is plain C: model parameters, `export`, `implements`, `#property`, `#witness`,
`refines` and `#check_api` are errors that say to open it, and `a < b > (c)` is two comparisons.

## 1. API and spec in one declaration

The model is plain C structs: the state the API's behaviour depends on (devices, cores, driver
state), only as elaborate as it takes to say what is meant. An API function takes the model as a
[model parameter](../README.md#model-parameters), and its body is the spec:

```lean
typedef struct nh_core nh_core;
typedef struct nh_device nh_device;
typedef int32_t nh_status;

typedef struct {
  bool claimed;
} nh_core_state;

typedef struct {
  nh_core_state cores[4];
  uint32_t num_cores;
} nh_dev_state;

-- The model: the devices a host has, and their cores.
typedef struct {
  nh_dev_state devices[2];
  uint32_t num_devices;
} nh_host;

-- Claims the first free core of `device` and hands it out in `out`.
export nh_status nh_claim_core<nh_host *host>(nh_device *device, nh_core **out) {
  uint32_t d = nh_device_index<host>(device);
  if (d >= host->num_devices) return NH_BAD_DEVICE;
  for (uint32_t i = 0; i < host->devices[d].num_cores && i < 4; i += 1) {
    if (!host->devices[d].cores[i].claimed) {
      host->devices[d].cores[i].claimed = true;
      *out = nh_core_handle(d, i);
      return NH_OK;
    }
  }
  return NH_BUSY;
}
```

- `export`: part of the public API. Its C prototype, without the model parameters, is
  `nh_claim_core.cExport`, for the generated header.
- `extern` with a model parameter and a body: a platform call, such as a driver's; the body is our
  model of what the platform does.
- No keyword: a spec helper, such as `nh_device_index`, not part of the API. One without model
  parameters calling an `extern` without its model is an implementation's helper instead, making
  the real platform call.

Write specs as plain C, with the simplest data structures that say what is meant, and no attention
to speed: that is the implementation's job. Specs are deterministic. They run, so tests can call
them, and witnesses (below) are proved by running them.

Promise as little as callers need. A handle such as `nh_core *` is an identity: two handles are
equal when they stand for the same object. The spec has to mint handles somehow, as
`nh_core_handle` does from a device and a core index, but nothing outside the spec should depend
on that numbering, so properties never cast a handle to `uintptr_t`. Using a handle after it has
been released is a caller's mistake: leave it unspecified, a precondition, rather than giving it
a defined result that every implementation then has to check for.

Example: [CStyleTest/ClaimApi/Spec.lean](../CStyleTest/ClaimApi/Spec.lean).

## 2. Properties

Each property is a C function returning `bool`, true when the property holds. Read it as a test
that passes for every input. A precondition is an early `return true`. Properties take the model by
value and pass its address to calls, so they return a plain `bool`:

```lean
-- Two successful claims on a device never return the same core.
bool prop_claims_are_exclusive(nh_host host, nh_device *dev) {
  nh_core *a = NULL;
  nh_core *b = NULL;
  if (nh_claim_core<&host>(dev, &a) != NH_OK) return true;
  if (nh_claim_core<&host>(dev, &b) != NH_OK) return true;
  return a != b;
}

#property prop_claims_are_exclusive by ...
```

`#property` generates the theorem, that the function returns true for every value of its
parameters:

```lean
prop_claims_are_exclusive.holds (host : nh_host) (dev : nh_device.«*») :
  prop_claims_are_exclusive host dev = true
```

So nobody writes or reviews the statement: the C function is the whole statement, and any
assumption is an early return in the C, where reviewers look.

A property with early returns could hold only because they always return: two claims that never
both succeed make `prop_claims_are_exclusive` true and say nothing. A witness shows they do not.
It is a C function with no parameters, a concrete case, proved by running it with `#witness`.
Every property with early returns gets one that reaches its final return:

```lean
bool witness_two_claims_succeed(void) {
  nh_host host = two_devices();
  nh_core *a = NULL;
  nh_core *b = NULL;
  if (nh_claim_core<&host>(device(0), &a) != NH_OK) return false;
  if (nh_claim_core<&host>(device(0), &b) != NH_OK) return false;
  return a != b;
}

#witness witness_two_claims_succeed
```

A property of the form "for every input there is an output such that" is usually a plain "for
every input" one, because specs are deterministic: call the spec and check its result. A property
that needs an existential with no value to compute it from gets its own form when a real API
needs one.

Example: [CStyleTest/ClaimApi/Properties.lean](../CStyleTest/ClaimApi/Properties.lean), with a
second property, that a successful claim hands out a core that is not `NULL`.

## 3. Proof helpers

Lemmas, tactics, simp sets, invariants and, with part 4, the abstraction function. They may be as
technical as they need: nobody reviewing the API has to read them. Two requirements:

- Property and refinement statements stay generated and readable, however the helpers look.
- Proofs build fast. A slow proof is a bug, as a slow test is.

The example's helpers describe what a successful claim does (`nh_claim_core_ok`, proved with
`mvcgen` and a loop invariant), everything a claim can do (`nh_claim_core_cases`, which the
refinement proof uses), and that cores have distinct handles, none of them `NULL`: see
[CStyleTest/ClaimApi/Proofs.lean](../CStyleTest/ClaimApi/Proofs.lean).

## 4. Fast implementation

The implementation is the code C runs: an [`implements`](../README.md#implementations) of each
export, with the export's C prototype and no model parameter, over the implementation's own state,
its [static variables](../README.md#static-variables), with any optimization. Here cores are never
released, so the claimed cores of a device are always its first few, and a count replaces the
spec's loop:

```lean
static uint32_t num_devices = 2;
static uint32_t num_cores[2] = {2, 1};
-- Cores are claimed in order: those below `next_core[d]` are claimed.
static uint32_t next_core[2];

implements nh_status nh_claim_core(nh_device *device, nh_core **out) {
  uintptr_t id = (uintptr_t)device;
  if (id == 0 || id > (uintptr_t)num_devices) return NH_BAD_DEVICE;
  uint32_t d = (uint32_t)(id - 1);
  if (next_core[d] >= num_cores[d] || next_core[d] >= 4) return NH_BUSY;
  *out = nh_core_handle(d, next_core[d]);
  next_core[d] += 1;
  return NH_OK;
}
```

What the implementation's state means in the spec's model is a C function, the abstraction
function, which reads the static variables and builds a model. An invariant of the state, a C
function returning `bool`, is optional:

```lean
nh_dev_state dev_state(uint32_t n, uint32_t next) {
  nh_dev_state s = {.num_cores = n};
  s.cores[0].claimed = next > 0;
  s.cores[1].claimed = next > 1;
  s.cores[2].claimed = next > 2;
  s.cores[3].claimed = next > 3;
  return s;
}

nh_host abs(void) {
  nh_host h = {.num_devices = num_devices};
  h.devices[0] = dev_state(num_cores[0], next_core[0]);
  h.devices[1] = dev_state(num_cores[1], next_core[1]);
  return h;
}

-- The model has room for two devices of four cores.
bool inv(void) {
  return num_devices <= 2 && num_cores[0] <= 4 && num_cores[1] <= 4;
}
```

The refinement goes in a module of its own, which imports the implementation with `import all` to
read its static variables:

```lean
import all CStyleTest.ClaimApi.Implementation

refines initially two_devices with abs, inv by ...
refines nh_claim_core with abs, inv by ...
```

So the implementation builds, and prints as C, without waiting for the proofs: someone changing it
can build and benchmark the C at once, and the proofs, which `#check_api` requires, gate the
merge. `abs` and `inv` stay in the implementation's module, where the static variables are; a
refinement in the implementation's module works too.

[`refines`](../README.md#refinement) generates the refinement theorems, and the tactic after `by`
proves them:

- `refines initially two_devices` (`two_devices.refines`): `abs` of the initial state, the static
  variables' initial values, is the spec's initial model, `two_devices()`, and `inv` holds of it.
- `refines nh_claim_core` (`nh_claim_core.refines`): from every state where `inv` holds, for every
  argument, the implementation returns what the spec returns run on `abs` of the state, and writes
  the same through `out`; `abs` of its new state is the spec's new model; and `inv` still holds.

Together they say that any sequence of calls on the implementation returns what the same calls on
the spec return (`CStyle.runCalls_refines`), so every property of part 2 holds for the
implementation too. The example proves both: `claims_refine` for a sequence of claims from the
initial state, and `impl_claims_are_exclusive`, `prop_claims_are_exclusive` for the
implementation, from the spec's property and the refinement theorem alone.

A platform call in the implementation, an `extern` called without its model argument, is the real
platform when C runs it; in the proofs it is the `extern`'s model, and `abs` and `inv` take the
platform's models as model parameters. [CStyleTest/Refines.lean](../CStyleTest/Refines.lean) has
one.

The proofs are proof helpers, part 3, and may be as technical as they need. The abstraction
function and the invariant are helpers too, though written in C: the theorems tie `abs` to the
spec's initial model and to every call, and `inv` has to hold initially and be kept, so a wrong
one fails the proof instead of weakening it, and nobody reviews them. Give the invariant only what
the proof needs (here, that the model's arrays hold every device and core). Lemmas about the spec,
such as one listing what a claim can do, serve the refinement proof as they serve the properties'.

Example: [CStyleTest/ClaimApi/Implementation.lean](../CStyleTest/ClaimApi/Implementation.lean),
proved in [CStyleTest/ClaimApi/Refinement.lean](../CStyleTest/ClaimApi/Refinement.lean).
[CStyleTest/RefinesClaim.lean](../CStyleTest/RefinesClaim.lean) has a second implementation of the
same spec, over a bitmask per device, which finds the first free core with a few bit operations.

## Reviewing code in this pattern

What a C developer reviews, because no machine can:

1. **The API**: prototypes, types, error codes, ownership.
2. **The model state**: does it capture everything the behaviour depends on? And the initial
   model, the one `refines initially` names: is it the state C finds before its first call?
3. **`extern` models**: does each match what the platform really does? This is the main point of
   trust: the proofs are only as good as these models.
4. **Spec bodies**: does one call do the right thing, edge cases included?
5. **Properties**: are they the right promises, with nothing missing that callers rely on? Are the
   early returns so strong that a property says nothing? Each needs a witness that reaches its
   final return.

What they can skip, because the build checks it:

- property and refinement statements, which `#property` and `refines` generate;
- proof helpers and proofs: no `sorry`, and only Lean's standard axioms;
- the abstraction function and the invariant: C functions, but a wrong one fails the refinement
  proof rather than weakening it;
- the implementation's correctness: review it only for performance and maintainability.

That requires the build to fail on a `sorry` or a non-standard axiom, on a property without
`#property`, and on an export without a refinement proof: `#check_api` checks all three, and the
Bazel rules below run it.

## Checks

`#check_api` fails unless the modules it names pass the checks a reviewer relies on:

```lean
import all Net.Spec
import all Net.Properties
import all Net.Refinement
import all Net.Implementation

open CStyle.Ext.Api

#check_api Net.Spec, Net.Properties, Net.Refinement, Net.Implementation
```

- every declaration depends on Lean's standard axioms alone (`propext`, `Classical.choice`,
  `Quot.sound`): no `sorry`, no `native_decide`, no `axiom` of the API's own;
- every C function named `prop_…` is proved by `#property`, and every one named `witness_…` by
  `#witness`;
- if a module has an implementation (`implements`), every `export` of the modules is proved
  refined by `refines`. Without one, as for an API with no implementation yet, exports need no
  refinement.

It reads each module's private declarations, such as the theorems `refines` generates, so a
`module` running it imports them with `import all`. Run it in a file of its own, which Lake builds
as any other: the build fails when a check does.

## Bazel

`cstyle_api` in [defs.bzl](../defs.bzl) builds an API in this pattern and runs its checks:

```starlark
load("@cstyle_lean//:defs.bzl", "cstyle_api")

cstyle_api(
    name = "net_api",
    spec = ":Spec",
    spec_module = "Net.Spec",
    modules = {
        ":Properties": "Net.Properties",
        ":Proofs": "Net.Proofs",
        ":Refinement": "Net.Refinement",
    },
    implementation = ":Implementation",
    implementation_module = "Net.Implementation",
    c_targets = ["hosted", "freestanding", "kernel"],
)
```

| Target | What it is |
|---|---|
| `net_api` | The `cc_library` of `net_api.h`, the exports' prototypes and the types they use, for C callers; `net_api_header_test` compiles it as C. |
| `net_api_impl` | The `cc_library` of the implementation's C functions, compiled against `net_api.h`, so C checks that they match the prototypes callers see. A program calling them links the implementation's Lean module too, and initializes it. |
| `net_api_c`, `net_api_c_freestanding`, `net_api_c_kernel` | With `c_targets`, the implementation printed as C that needs nothing of Lean, for a program with libc, one without, and a kernel module ([printing C](printing-c.md)), with the hosted and freestanding targets' tests and `net_api_c_difftest`. Printing builds the implementation's module, not the refinement proofs in `Net.Refinement`. |
| `net_api_check` | A Lean module running `#check_api` on all the modules; `net_api_check_test` builds it, so `bazel test //...` fails when a check does. |

Leave out `implementation` for an API with parts 1 to 3 only: there is no `net_api_impl` or
printed C, and exports need no refinement. The rules are a convenience: each part builds as any
Lean module without them, and `cstyle_c_api`, `cstyle_c_impl`, `cstyle_c_source` and `#check_api`
work on their own.

The worked example is built this way, in
[CStyleTest/ClaimApi/BUILD.bazel](../CStyleTest/ClaimApi/BUILD.bazel). The ticket dispenser in
[CStyleTest/TicketApi/](../CStyleTest/TicketApi) is a smaller API with all four parts, with a C
program calling it through its header.
