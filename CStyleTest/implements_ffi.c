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

typedef struct { int32_t x; int32_t y; } nh_pt;
typedef struct { uint32_t r[3]; bool dirty; } nh_regs;
typedef struct { uint8_t data[300]; } nh_page;
typedef struct { nh_pt at; uint64_t base; bool ro; } nh_view;

nh_pt nh_add(nh_pt a, nh_pt *b);
nh_regs nh_bump(nh_regs a, nh_regs *b);
nh_page nh_fill(nh_page a, uint8_t v, nh_page *b);
nh_view nh_shift(nh_view a, nh_view *b);

// The driver's count of the struct calls.
extern uint32_t nh_drv_calls;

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
  // Structs, passed by value and through pointers both ways, in each of Lean's representations.
  nh_pt pb = {10, 20};
  nh_pt pr = nh_add((nh_pt){1, 2}, &pb);
  if (pr.x != 2 || pr.y != 2 || pb.x != 11 || pb.y != 22) return 11;
  nh_regs rb = {{1, 2, 3}, false};
  nh_regs rr = nh_bump((nh_regs){{5, 6, 7}, false}, &rb);
  if (rr.r[0] != 9 || rr.r[1] != 7 || rr.r[2] != 7 || rr.dirty || rb.r[0] != 1 || rb.r[1] != 2 ||
      rb.r[2] != 8 || !rb.dirty)
    return 12;
  static nh_page fa, fb;
  fa.data[0] = 40;
  fa.data[299] = 3;
  fb.data[7] = 1;
  nh_page fr = nh_fill(fa, 2, &fb);
  if (fr.data[0] != 40 || fr.data[150] != 2 || fr.data[299] != 3 || fr.data[1] != 0 ||
      fb.data[299] != 42 || fb.data[7] != 1 || fb.data[0] != 0)
    return 13;
  nh_view vb = {{1, 1}, 0, false};
  nh_view vr = nh_shift((nh_view){{4, 5}, 100, false}, &vb);
  if (vr.at.x != 4 || vr.at.y != 5 || vr.base != 101 || !vr.ro || vb.at.x != 5 || vb.at.y != 1 ||
      vb.base != 101 || vb.ro)
    return 14;
  if (nh_drv_calls != 4) return 15;
  return 0;
}
