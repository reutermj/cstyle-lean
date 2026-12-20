module

public import CStyle
import CStyleTest.ClaimApi.Implementation

/-! A refinement outside the module of its implementation reads the implementation's static
variables, which only `import all` loads. CStyleTest/ClaimApi/Refinement.lean is one that does. -/

open CStyle.Ext.Api

/-- error: cannot read the static variable `num_devices` of `nh_claim_core.impl`: a refinement goes in the module of its implementation, or in one importing it with `import all` -/
#guard_msgs in
refines nh_claim_core with abs, inv by
  decide
