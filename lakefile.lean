import Lake
open Lake DSL

package cstyle

-- Compiled to native code that Lean loads while it elaborates C-style code, instead of running
-- the macros and elaborators in its interpreter: files that import CStyle compile faster, after a
-- slower first build. `-Kprecompile=false`, or `options = {precompile = "false"}` on a project's
-- `[[require]]`, turns it off.
@[default_target]
lean_lib CStyle where
  precompileModules := get_config? precompile != some "false"

-- The Lake build checks the tests that run at compile time; the C layout and FFI tests need the C
-- toolchain and run under Bazel.
@[default_target]
lean_lib CStyleTest where
  roots := #[
    `CStyleTest.Basics,
    `CStyleTest.Check,
    `CStyleTest.CheckFails,
    `CStyleTest.ClaimApi.Spec,
    `CStyleTest.ClaimApi.Proofs,
    `CStyleTest.ClaimApi.Properties,
    `CStyleTest.ClaimApi.Implementation,
    `CStyleTest.Conformance,
    `CStyleTest.Everyday,
    `CStyleTest.ExtApi,
    `CStyleTest.ExtLean,
    `CStyleTest.Forms,
    `CStyleTest.Handles,
    `CStyleTest.HeaderApi,
    `CStyleTest.Headers,
    `CStyleTest.Heap,
    `CStyleTest.Implements,
    `CStyleTest.Imports,
    `CStyleTest.ImportsA,
    `CStyleTest.ImportsB,
    `CStyleTest.Large,
    `CStyleTest.Loops,
    `CStyleTest.Models,
    `CStyleTest.OutParams,
    `CStyleTest.PlainC,
    `CStyleTest.Pointers,
    `CStyleTest.Properties,
    `CStyleTest.Refines,
    `CStyleTest.RefinesClaim,
    `CStyleTest.TicketApi.Spec,
    `CStyleTest.TicketApi.Properties,
    `CStyleTest.TicketApi.Implementation,
    `CStyleTest.Statics,
    `CStyleTest.StaticsA,
    `CStyleTest.Tagged,
    `CStyleTest.Typedefs,
    `CStyleTest.Unions]
