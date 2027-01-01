# Writing an API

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

The worked example is [CStyleTest/Claim.lean](../CStyleTest/Claim.lean) and the modules in
[CStyleTest/Claim/](../CStyleTest/Claim): a host with devices, each with cores, and
`nh_claim_core`, which hands out a free core.

## Layout

The spec is the API's own module, named like it, and the other parts nest under it, as Lean names
submodules:

```
net/Claim.lean              Net.Claim: the API and its spec (exports, their types, constants)
net/Claim/Properties.lean   Net.Claim.Properties
net/Claim/Proofs.lean       Net.Claim.Proofs
net/Claim/Impl.lean         Net.Claim.Impl
net/Claim/Refinement.lean   Net.Claim.Refinement
```

The names under `Claim/` and how deep they go are free: what each module is comes from what it
declares, not from its name. The spec is the module named like the API; a module with `implements`
is an implementation, one with `refines` a refinement, one with `#property` properties, and the
rest are proof helpers. A module may be more than one of these: the ticket dispenser in
[CStyleTest/Ticket/](../CStyleTest/Ticket) proves its refinement in its implementation's module.
`#check_api` checks all of them ([checks](#checks)), and the C an API builds comes from them all
([Bazel](#bazel)).

The pattern's syntax is an extension of C, `CStyle.Ext.Api`, which each file of the API opens
after its imports:

```lean
module

public import CStyle

open CStyle.Ext.Api
```

Without it the file is plain C: model parameters, `export`, `implements`, `#property`, `#witness`,
`#pins`, `refines`, `#header`, `#provide`, `#check_api` and `#check_pins` are errors that say to open it, and `a < b > (c)` is two comparisons.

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

Example: [CStyleTest/Claim.lean](../CStyleTest/Claim.lean).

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

Example: [CStyleTest/Claim/Properties.lean](../CStyleTest/Claim/Properties.lean), with a
second property, that a successful claim hands out a core that is not `NULL`.

`#property` proves that the spec does what the properties say, not that they say enough: a spec
with a mistake may satisfy them all. [`#pins`](../README.md#properties) proves that they leave no
other function, and `#check_pins` that everything the properties call is pinned as well, but for the
exceptions it lists. Pin the functions whose behaviour the properties are meant to fix entirely.
A property that promises little on purpose, such as `prop_claims_are_exclusive`, pins nothing.

## 3. Proof helpers

Lemmas, tactics, simp sets, invariants and, with part 4, the abstraction function. They may be as
technical as they need: nobody reviewing the API has to read them. Two requirements:

- Property and refinement statements stay generated and readable, however the helpers look.
- Proofs build fast. A slow proof is a bug, as a slow test is.

The example's helpers describe what a successful claim does (`nh_claim_core_ok`, proved with
`mvcgen` and a loop invariant), everything a claim can do (`nh_claim_core_cases`, which the
refinement proof uses), and that cores have distinct handles, none of them `NULL`: see
[CStyleTest/Claim/Proofs.lean](../CStyleTest/Claim/Proofs.lean).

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

The refinement can go in a module of its own, which imports the implementation with `import all`
to read its static variables:

```lean
import all CStyleTest.Claim.Impl

refines initially two_devices with abs, inv by ...
refines nh_claim_core with abs, inv by ...
```

So changing a proof does not rebuild the implementation, and the implementation's module builds
without waiting for the proofs. `abs` and `inv` stay in the implementation's module, where the
static variables are; a refinement in the implementation's module works too.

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
the proof needs (here, that the model's arrays hold every device and core). The printed C relies
on the invariant too: it holds where an implementation begins, so `num_devices <= 2` leaves out the
test of the device index ([printing C](printing-c.md#the-refinements-invariant)). Lemmas about the
spec, such as one listing what a claim can do, serve the refinement proof as they serve the
properties'.

Example: [CStyleTest/Claim/Impl.lean](../CStyleTest/Claim/Impl.lean), proved in
[CStyleTest/Claim/Refinement.lean](../CStyleTest/Claim/Refinement.lean).
[CStyleTest/RefinesClaim.lean](../CStyleTest/RefinesClaim.lean) has a second implementation of the
same spec, over a bitmask per device, which finds the first free core with a few bit operations.

## Rules for any implementation

Some rules are not about your library: a standard says what every server must do. Written over your
spec, `f<store *s>(...)`, such a rule names your model, so who reads it has to ask whether it says what
the standard says or what your model does. Written over a [header](../README.md#headers), it names
nothing of yours:

```lean
#header kv_store {
  typedef struct kv_store kv_store;
  kv_store kv_new(void);
  void kv_put(kv_store *store, uint32_t key, uint32_t word);
  enum kv_status kv_get(const kv_store *store, uint32_t key, uint32_t *word);
}

-- A word that was stored can be read.
bool prop_get_after_put(kv_store store, uint32_t key, uint32_t word) {
  kv_put(&store, key, word);
  uint32_t got = 0;
  return kv_get(&store, key, &got) == KV_OK && got == word;
}
```

| Use | When |
|---|---|
| A model parameter, `f<store *s>(...)` | There is one spec, and it is yours: parts 1 to 4 above. The properties may use everything the model holds. This is the usual case. |
| A header | The rules come from somewhere else, such as a standard, or hold for more than one type, such as one store and a cluster of them. They can use only what the calls show. |
| An incomplete struct without `#header` | The struct is a [handle](../README.md#handles), which a caller passes on and nobody looks into. |

A second implementation of your own spec needs no header: prove it with `refines`.

Put the header and its rules in modules of their own, which import no provider, and the `#provide`
beside the model:

```
std/Store.lean              the header and the rules: what the standard says
net/Store.lean              the model and its functions, and `#provide kv_store with store`
net/Store/Proofs.lean       `#property prop_get_after_put of store by ...`
```

The functions of the provider cannot have the names of the prototypes, as in C, where a program has one
`kv_get`: put them in a namespace, `store.kv_get`.

In a proof, unfold the rule and the model's functions, as in any other. `simp` knows that `kv_get` of a
`store` is `store.kv_get`. By hand it is `rw [store.provides.kv_store.kv_get]`.

A rule is about every value of the provider's type. Where that makes it false, for a state that no call
leads to, give `#provide ... where is_possible by ...`. Do so only if a rule needs it: each rule then
says less, and a reviewer has one more function to read.

The build checks the rules by the types they are claimed of:

```lean
#check_api Std.Store, Net.Store, Net.Store.Proofs of store, cluster where is_possible
```

A witness is run with one provider, whichever it is. It shows that the conditions of a rule can be met by
some provider, not by each: where a rule begins with `if (!has_key(&store, key)) return true;`, it holds
of a store that never has a key, and says nothing of it. To show that `store` does have one, write a
witness that names `store`.

`#check_pins` asks for no pin of a function about any provider, such as a helper of the rules, as it is a
different function for each. It asks for the ordinary functions in it. So the helpers are for a reviewer
to read, as the rules are.

What a reviewer reads:

- the header, the rules and their helpers;
- that line: each rule holds for every `store`, and for every `cluster` where `is_possible` is true;
- `is_possible`, which says what the rules leave out. The build proves that a new store satisfies it
  and that the calls keep it so;
- the `#provide`: are these the library's own functions? That each fits its prototype, the build
  checks.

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
   Where `#check_pins` runs, read its exceptions, and the functions after `when` and `upto`: for
   the rest, nothing is missing.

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

`#check_api`, given all the modules of an API, fails unless they pass the checks a reviewer relies
on:

```lean
import all Net.Claim
import all Net.Claim.Properties
import all Net.Claim.Proofs
import all Net.Claim.Impl
import all Net.Claim.Refinement

open CStyle.Ext.Api

#check_api Net.Claim, Net.Claim.Properties, Net.Claim.Proofs, Net.Claim.Impl, Net.Claim.Refinement
```

- every declaration depends on Lean's standard axioms alone (`propext`, `Classical.choice`,
  `Quot.sound`): no `sorry`, no `native_decide`, no `axiom` of the API's own;
- every C function named `prop_…` is proved by `#property`, and every one named `witness_…` by
  `#witness`;
- every rule about a [header's](#rules-for-any-implementation) struct is proved of each type after
  `of`, or of some type if there is no `of`;
- if a module has an implementation (`implements`), every `export` of the modules is proved
  refined by `refines`. Without one, as for an API with no implementation yet, exports need no
  refinement.

It reads each module's private declarations, such as the theorems `refines` generates, so a
`module` running it imports them with `import all`. Run it in a file of its own, which Lake builds
as any other: the build fails when a check does.

## Bazel

`cstyle_api` in [defs.bzl](../defs.bzl) builds an API's C library and runs its checks:

```starlark
load("@cstyle_lean//:defs.bzl", "cstyle_api")

cstyle_api(
    name = "claim_api",
    spec = "Claim.lean",
)
```

Its `srcs` are by default the spec and every `.lean` file under `Claim/`, at any depth: all the
API's modules, whatever their names. They are the `lean_module` targets Gazelle generates, one per
file, named by path (`Claim`, `Claim/Proofs`). For those to be targets of the package holding the
spec, `Claim/` has no BUILD file of its own, and a BUILD file at or above the package has the
directive `# gazelle:lean_package_tree`. The spec's target is `Claim`, so the C library has a name
of its own.

| Target | What it is |
|---|---|
| `claim_api` | The `cc_library` of the API's header and its implementation printed as C, for C callers: it needs nothing of Lean ([printing C](printing-c.md)). It is built for the C environment of the target platform: hosted by default, freestanding on a platform saying so. |
| `claim_api_header_test` | Compiles the header as C. |
| `claim_api_symbol_test` | Checks that the printed C needs nothing the platform's C environment lacks. |
| `claim_api_freestanding_test` | The same for a freestanding environment, whatever the platform, so a hosted build checks both. |
| `claim_api_ilp32_test` | Checks that the printed C refuses to build for a 32-bit target ([printing C](printing-c.md#targets)). |
| `claim_api_difftest` | Makes the same random calls of the printed C and of the code Lean compiles. |
| `claim_api_check_test` | Builds a Lean module running `#check_api` on all the modules, so `bazel test //...` fails when a check does. |

The header is included by the path of the spec module, `Net.Claim` as `"Net/Claim.h"`. It holds
the exports' prototypes, without their model parameters, the types in their signatures (typedefs,
incomplete structs for handles, structs passed by value or pointer) and the constants of those
types: never a model, and never a spec's body. A type that another API's header declares is that
API's: the header includes the other API's header instead of declaring it again, and `deps` lists
the other API's `cstyle_api`, so that the include graph, the import graph and the Bazel graph
agree. A type of another module that no such header declares, such as another API's model or a
type of a module without exports, is declared in every header that uses it, inside
`#ifndef CSTYLE_TYPE_<name>`, named after its C name (`CSTYLE_TAG_<tag>` for a struct, union or
enum C names only by its tag), so that a file including several of them declares it once.

The C file holds the implementations (`implements`) and everything they reach: the functions they
call, as `static` wherever they are declared, a spec helper among them, the static variables, and
the types the header does not declare. Functions that only proofs use, such as the abstraction
function and the invariant, are not in it. An API without an implementation yet has a header and
an empty C file, and its exports need no refinement.

Printing the C builds every module of the API, the proofs included: Bazel cannot tell which modules
the implementation needs before reading them.

The files of the library are also targets, for a consumer that builds C its own way, such as a
kernel's: `claim_api.c`, and `claim_api_hdr`, the header.
[examples/kernel_module](../examples/kernel_module) builds a kernel module from them.

The rules are a convenience: each module builds as any Lean module without them, and
`cstyle_c_api`, `cstyle_c_impl`, `cstyle_c_source` and `#check_api` work on their own.

The worked example is built this way, in [CStyleTest/BUILD.bazel](../CStyleTest/BUILD.bazel). The
ticket dispenser, [CStyleTest/Ticket.lean](../CStyleTest/Ticket.lean) and
[CStyleTest/Ticket/](../CStyleTest/Ticket), is a smaller API, with a C program calling its library.
