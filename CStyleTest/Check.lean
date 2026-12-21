module

import CStyle
import all CStyleTest.CheckFails
import all CStyleTest.CheckFails.Impl
import all CStyleTest.TicketApi.Spec
import all CStyleTest.TicketApi.Properties
import all CStyleTest.TicketApi.Implementation
import CStyleTest.Models

/-! `#check_api`: what a reviewer of an API can skip, because the build checks it. -/

open CStyle.Ext.Api

-- The ticket dispenser passes: its proofs use the standard axioms, its properties and witnesses
-- are proved, and each export is refined.
#check_api CStyleTest.TicketApi.Spec, CStyleTest.TicketApi.Properties,
  CStyleTest.TicketApi.Implementation

/--
error: the API's checks fail:
  `ck_small` is an axiom
  `version_one` depends on `version_one._native.native_decide.ax_1_1`
  `prop_count_small` is a property without `#property prop_count_small`
  `witness_count` is a witness without `#witness witness_count`
  `ck_count` is an export without `refines ck_count`
  `ck_version` is an export without `refines ck_version`
-/
#guard_msgs in
#check_api CStyleTest.CheckFails, CStyleTest.CheckFails.Impl

-- Without a module with an implementation, exports need no refinement.
/--
error: the API's checks fail:
  `ck_small` is an axiom
  `version_one` depends on `version_one._native.native_decide.ax_1_1`
  `prop_count_small` is a property without `#property prop_count_small`
  `witness_count` is a witness without `#witness witness_count`
-/
#guard_msgs in
#check_api CStyleTest.CheckFails

-- The checks read private declarations, such as the theorems `refines` generates.
/--
error: `CStyleTest.Models` is imported without its private declarations, which the checks read: import it with `import all CStyleTest.Models`
-/
#guard_msgs in
#check_api CStyleTest.Models

/-- error: `CStyleTest.Basics` is not imported -/
#guard_msgs in
#check_api CStyleTest.Basics
