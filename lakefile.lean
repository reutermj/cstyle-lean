import Lake
open Lake DSL

package cstyle

-- Compiled to native code that Lean loads while it elaborates C-style code, instead of running
-- the macros and elaborators in its interpreter: files that import CStyle compile faster, after a
-- slower first build. `-Kprecompile=false`, or `options = {precompile = "false"}` on a project's
-- `[[require]]`, turns it off.
def precompile : Bool := get_config? precompile != some "false"

-- The translator: its code runs only while Lean compiles C-style code, so its generated C is
-- compiled at -O0, in a fifteenth of the time -O3 takes, keeping most of the speedup. Without NDEBUG,
-- because with it `lean.h` forces its helpers inline, which triples the time -O0 takes.
@[default_target]
lean_lib CStyle where
  precompileModules := precompile
  moreLeancArgs := #["-O0", "-UNDEBUG"]

-- The modules whose functions compiled C-style programs call, at the default -O3. Lake builds a
-- module with the last library declared that contains it, so these come out of `CStyle`.
lean_lib CStyleRuntime where
  roots := #[`CStyle.Runtime, `CStyle.Words, `CStyle.Laws]
  precompileModules := precompile

-- The Lake build checks the tests that run at compile time; the C layout and FFI tests need the C
-- toolchain and run under Bazel.
@[default_target]
lean_lib CStyleTest where
  roots := #[
    `CStyleTest.Basics,
    `CStyleTest.Check,
    `CStyleTest.CheckFails,
    `CStyleTest.Checked,
    `CStyleTest.CheckFails.Impl,
    `CStyleTest.Claim,
    `CStyleTest.Claim.Proofs,
    `CStyleTest.Claim.Properties,
    `CStyleTest.Claim.Impl,
    `CStyleTest.Claim.Refinement,
    `CStyleTest.Conformance,
    `CStyleTest.CSemCerberus,
    `CStyleTest.Counters,
    `CStyleTest.Counters.A,
    `CStyleTest.Counters.B,
    `CStyleTest.Everyday,
    `CStyleTest.ExtApi,
    `CStyleTest.ExtLean,
    `CStyleTest.Forms,
    `CStyleTest.Handles,
    `CStyleTest.HeaderApi,
    `CStyleTest.HeaderConstNames,
    `CStyleTest.HeaderConstsApi,
    `CStyleTest.HeaderConstsClash,
    `CStyleTest.HeaderConstsLocal,
    `CStyleTest.HeaderOwners,
    `CStyleTest.HeaderOwners.A,
    `CStyleTest.HeaderOwners.B,
    `CStyleTest.HeaderOwners.C,
    `CStyleTest.HeaderOwners.Types,
    `CStyleTest.Headers,
    `CStyleTest.Heap,
    `CStyleTest.Implements,
    `CStyleTest.Imports,
    `CStyleTest.ImportsA,
    `CStyleTest.ImportsB,
    `CStyleTest.Large,
    `CStyleTest.Loops,
    `CStyleTest.Models,
    `CStyleTest.Namespaces,
    `CStyleTest.OutParams,
    `CStyleTest.PinFails,
    `CStyleTest.Pins,
    `CStyleTest.PlainC,
    `CStyleTest.Pointers,
    `CStyleTest.Printed,
    `CStyleTest.PrintedChecks,
    `CStyleTest.PrintedModules,
    `CStyleTest.PrintedText,
    `CStyleTest.PrintedSem,
    `CStyleTest.PrintedStrict,
    `CStyleTest.PrintedInvariant,
    `CStyleTest.PrintedProofs,
    `CStyleTest.Properties,
    `CStyleTest.Queue,
    `CStyleTest.Refines,
    `CStyleTest.RefinesClaim,
    `CStyleTest.RefinesImport,
    `CStyleTest.RefinesSem,
    `CStyleTest.RefinesShadow,
    `CStyleTest.Store,
    `CStyleTest.Store.Cache,
    `CStyleTest.Store.Check,
    `CStyleTest.Store.Conditions,
    `CStyleTest.Store.Errors,
    `CStyleTest.Store.Hidden,
    `CStyleTest.Store.Names,
    `CStyleTest.Store.Proofs,
    `CStyleTest.Store.Slot,
    `CStyleTest.Store.Static,
    `CStyleTest.Store.Table,
    `CStyleTest.Store.Trusting,
    `CStyleTest.Store.Unproved,
    `CStyleTest.Store.Values,
    `CStyleTest.Ticket,
    `CStyleTest.Ticket.Properties,
    `CStyleTest.Ticket.Impl,
    `CStyleTest.Statics,
    `CStyleTest.StaticsA,
    `CStyleTest.Tagged,
    `CStyleTest.Typedefs,
    `CStyleTest.Unions]
