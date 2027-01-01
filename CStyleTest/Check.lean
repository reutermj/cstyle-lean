module

import CStyle
import all CStyleTest.CheckFails
import all CStyleTest.CheckFails.Impl
import all CStyleTest.Ticket
import all CStyleTest.Ticket.Properties
import all CStyleTest.Ticket.Impl
import CStyleTest.Models

/-! `#check_api`: what a reviewer of an API can skip, because the build checks it. -/

open CStyle.Ext.Api

-- The ticket dispenser passes: its proofs use the standard axioms, its properties and witnesses
-- are proved, and each export is refined.
#check_api CStyleTest.Ticket, CStyleTest.Ticket.Properties,
  CStyleTest.Ticket.Impl

/--
error: the API's checks fail:
  `ck_small` is an axiom
  `version_one` depends on `version_one._native.native_decide.ax_1_1`
  `prop_count_small` is a property without `#property prop_count_small`
  `prop_is_three.holds` does not state what `#property prop_is_three` does
  `witness_count` is a witness without `#witness witness_count`
  `witness_is_false.holds` does not state what `#witness witness_is_false` does
  `ck_count` is an export without `refines ck_count`
  `ck_size.refines` was not proved by `refines ck_size`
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
  `prop_is_three.holds` does not state what `#property prop_is_three` does
  `witness_count` is a witness without `#witness witness_count`
  `witness_is_false.holds` does not state what `#witness witness_is_false` does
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
