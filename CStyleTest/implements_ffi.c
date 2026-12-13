// C calling the implementations in `CStyleTest.Implements` through their exports' prototypes.
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct nh_core nh_core;
typedef int32_t nh_status;

nh_status nh_claim_core(int32_t fd, nh_core **out);
uint32_t nh_claims(void);
nh_status nh_claim_pair(int32_t fd, nh_core **a, nh_core **b);
void nh_counts(uint32_t *total, bool *any);
uint32_t nh_free(void);

// The first failed check's number, or 0.
uint32_t run_implements_ffi(uint32_t unused) {
  (void)unused;
  nh_core *c = NULL;
  // The helpers' calls are the real driver's: two cores free on each device.
  if (nh_free() != 4) return 9;
  // The real driver's cores, 5 and 6 on device 0, in the handle `fd * 16 + slot + 1`.
  if (nh_claim_core(0, &c) != 0 || c != (nh_core *)(uintptr_t)6) return 1;
  if (nh_claim_core(0, &c) != 0 || c != (nh_core *)(uintptr_t)7) return 2;
  // None left: busy, and `*out` is left as it was.
  if (nh_claim_core(0, &c) != 1 || c != (nh_core *)(uintptr_t)7) return 3;
  if (nh_claim_core(1, &c) != 0 || c != (nh_core *)(uintptr_t)22) return 4;
  if (nh_claim_core(7, &c) != 2) return 5;
  // The static variable kept its count between calls.
  if (nh_claims() != 3) return 6;
  // Device 1's last core, then none: `*b` is left as it was.
  nh_core *a = NULL;
  nh_core *b = (nh_core *)(uintptr_t)99;
  if (nh_claim_pair(1, &a, &b) != 1 || a != (nh_core *)(uintptr_t)23 || b != (nh_core *)(uintptr_t)99)
    return 7;
  uint32_t total = 0;
  bool any = false;
  nh_counts(&total, &any);
  if (total != 4 || !any) return 8;
  if (nh_free() != 0) return 10;
  return 0;
}
