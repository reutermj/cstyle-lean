module

public import CStyleTest.CheckFails

/-! The implementation of `CStyleTest.CheckFails`, without its refinement: a module with
`implements` makes `#check_api` require one for every export. -/

open CStyle.Ext.Api

implements uint32_t ck_version(void) {
  return 1;
}
