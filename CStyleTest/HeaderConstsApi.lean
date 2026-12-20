module

public import CStyle

/-! An API whose constants its header declares, for the printed C that includes the header (see
CStyleTest/HeaderConstsLocal.lean and CStyleTest/HeaderConstsClash.lean). -/

open CStyle.Ext.Api

typedef int32_t hc_status;

-- In a namespace, so that a module implementing the API can declare its own `HC_FAIL`.
namespace HcCodes
const hc_status HC_OK = 0;
const hc_status HC_FAIL = 1;
end HcCodes

export hc_status hc_run(uint32_t x) {
  return (hc_status)(x & 1);
}
