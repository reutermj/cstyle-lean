module

public import CStyle

/-! A module of types without exports, for `CStyleTest.HeaderOwners`. -/

open CStyle.Ext.Api

typedef struct {
  int32_t x;
  int32_t y;
} ho_point;

-- Two types whose Lean names differ only where C has no dot, `HoNs.ho_pair` and `HoNs_ho_pair`,
-- and whose C names are `ho_pair` and `HoNs_ho_pair`; and a struct C names by its tag alone.
namespace HoNs
typedef struct ho_pair {
  int32_t a;
} ho_pair;
end HoNs

typedef struct HoNs_ho_pair {
  int64_t b;
} HoNs_ho_pair;

struct ho_tagged {
  int32_t c;
};
