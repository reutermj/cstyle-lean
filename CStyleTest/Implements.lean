module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Implementations: the code C runs for an export, with the export's C prototype, its own state in
static variables, and real platform calls. -/

open CStyle.Ext.Api

typedef struct nh_core nh_core;
typedef int32_t nh_status;

const nh_status NH_OK = 0;
const nh_status NH_BUSY = 1;
const nh_status NH_BAD_DEVICE = 2;

-- The model: how many cores each of two devices has, and how many are claimed.
typedef struct {
  uint32_t cores[2];
  uint32_t claimed[2];
} nh_host;

-- A platform call: the driver reserves the next core of device `fd`, `*slot`.
extern int32_t nh_drv_reserve<nh_host *host>(int32_t fd, uint32_t *slot) {
  if (fd < 0 || fd >= 2) return -1;
  if (host->claimed[fd] >= host->cores[fd]) return -1;
  *slot = host->claimed[fd];
  host->claimed[fd] += 1;
  return 0;
}

nh_core *nh_core_handle(int32_t fd, uint32_t slot) {
  return (nh_core *)(uintptr_t)((uint32_t)fd * 16 + slot + 1);
}

-- The spec.
export nh_status nh_claim_core<nh_host *host>(int32_t fd, nh_core **out) {
  if (fd < 0 || fd >= 2) return NH_BAD_DEVICE;
  uint32_t slot = 0;
  if (nh_drv_reserve<host>(fd, &slot) != 0) return NH_BUSY;
  *out = nh_core_handle(fd, slot);
  return NH_OK;
}

export uint32_t nh_claims<nh_host *host>(void) {
  return host->claimed[0] + host->claimed[1];
}

-- The implementation: the driver call is the real one, and it counts claims itself.
static uint32_t claims = 0;

implements nh_status nh_claim_core(int32_t fd, nh_core **out) {
  if (fd < 0 || fd >= 2) return NH_BAD_DEVICE;
  uint32_t slot = 0;
  if (nh_drv_reserve(fd, &slot) != 0) return NH_BUSY;
  claims += 1;
  *out = nh_core_handle(fd, slot);
  return NH_OK;
}

implements uint32_t nh_claims(void) {
  return claims;
}

-- The implementation is `f.impl`, taking the model of the platform it calls first, hidden, then
-- its static variables, then the C parameters.
example : nh_host → uint32_t → int32_t → nh_core.«*» →
    nh_status × nh_host × uint32_t × nh_core.«*» := nh_claim_core.impl
example : uint32_t → uint32_t := nh_claims.impl

nh_host one_core(void) {
  nh_host h = {};
  h.cores[0] = 1;
  return h;
}

-- In Lean the platform call is its model, so proofs see what the driver does: the first claim of
-- the one core succeeds, the second finds it taken.
example : (nh_claim_core.impl one_core 5 0 c_null%).1 = NH_OK := by decide
example : let (_, h, _) := nh_claim_core.impl one_core 5 0 c_null%
    (nh_claim_core.impl h 6 0 c_null%).1 = NH_BUSY := by decide

/-! An implementation calling another export calls its implementation, as C would, passing on the
platform's model. -/

export nh_status nh_claim_pair<nh_host *host>(int32_t fd, nh_core **a, nh_core **b) {
  nh_core *x = NULL;
  if (nh_claim_core<host>(fd, &x) != NH_OK) return NH_BUSY;
  *a = x;
  return nh_claim_core<host>(fd, b);
}

implements nh_status nh_claim_pair(int32_t fd, nh_core **a, nh_core **b) {
  nh_core *x = NULL;
  if (nh_claim_core(fd, &x) != NH_OK) return NH_BUSY;
  *a = x;
  return nh_claim_core(fd, b);
}

example : nh_host → uint32_t → int32_t → nh_core.«*» → nh_core.«*» →
    nh_status × nh_host × uint32_t × nh_core.«*» × nh_core.«*» := nh_claim_pair.impl

/-! A `void` function writing through pointers to scalars. -/

export void nh_counts<nh_host *host>(uint32_t *total, bool *any) {
  *total = host->claimed[0] + host->claimed[1];
  *any = *total > 0;
}

implements void nh_counts(uint32_t *total, bool *any) {
  *total = claims;
  *any = claims > 0;
}

-- A static variable it only reads is passed by value.
example : uint32_t → uint32_t → Bool → void × uint32_t × Bool := nh_counts.impl
#guard nh_counts.impl 3 0 false == ((), 3, true)

/-! Helpers: a function without a keyword making a platform call makes it as an implementation
does, taking the model hidden. So does a function calling it. -/

-- A platform call reading the driver: how many cores device `fd` has free.
extern uint32_t nh_drv_free<nh_host *host>(int32_t fd) {
  if (fd < 0 || fd >= 2) return 0;
  return host->cores[fd] - host->claimed[fd];
}

static uint32_t lookups = 0;

uint32_t free_cores(int32_t fd) {
  lookups += 1;
  return nh_drv_free(fd);
}

uint32_t free_total(void) {
  uint32_t a = free_cores(0);
  uint32_t b = free_cores(1);
  return a + b;
}

export uint32_t nh_free<nh_host *host>(void) {
  return nh_drv_free<host>(0) + nh_drv_free<host>(1);
}

implements uint32_t nh_free(void) {
  return free_total();
}

-- Each takes the model first, hidden, then the static variables it uses, and returns them as it
-- does pointers it is passed.
example : nh_host → uint32_t → int32_t → uint32_t × nh_host × uint32_t := free_cores
example : nh_host → uint32_t → uint32_t × nh_host × uint32_t := nh_free.impl

-- In Lean the helper's platform call is the model: one core free on device 0, none on device 1.
example : (nh_free.impl one_core 0).1 = 1 := by decide
-- It looked twice.
example : (nh_free.impl one_core 0).2.2 = 2 := by decide

-- A `static` helper is one too.
static uint32_t free_second(void) {
  return nh_drv_free(1);
}

example : nh_host → uint32_t × nh_host := free_second

-- A spec function may call a helper with the model, as it would the `extern`, and passes the
-- static variables it uses.
uint32_t free_of<nh_host *host>(int32_t fd) {
  uint32_t n = 0;
  n = free_cores<host>(fd);
  return n;
}

example : (free_of one_core 0 0).1 = 1 := by decide

/-! Structs with C's layout cross as copies of their bytes, however Lean holds them: a point in a
`uint64_t`, registers with an array member in words, a page in a `ByteArray`, and a view, of whole
members, as a structure of them. Each is passed by value and through a pointer, read and written,
and returned. -/

typedef struct { int32_t x; int32_t y; } nh_pt;
typedef struct { uint32_t r[3]; bool dirty; } nh_regs;
typedef struct { uint8_t data[300]; } nh_page;
typedef struct { nh_pt at; uint64_t base; bool ro; } nh_view;

-- The model of the platform these calls make: how many it has made.
typedef struct { uint32_t calls; } nh_bus;

extern nh_pt nh_drv_add<nh_bus *bus>(nh_pt a, nh_pt *b) {
  bus->calls += 1;
  b->x += a.x;
  b->y += a.y;
  nh_pt r = {.x = a.y, .y = a.x};
  return r;
}

export nh_pt nh_add<nh_bus *bus>(nh_pt a, nh_pt *b) {
  nh_pt r = nh_drv_add<bus>(a, b);
  r.y += 1;
  return r;
}

implements nh_pt nh_add(nh_pt a, nh_pt *b) {
  nh_pt r = nh_drv_add(a, b);
  r.y += 1;
  return r;
}

extern nh_regs nh_drv_bump<nh_bus *bus>(nh_regs a, nh_regs *b) {
  bus->calls += 1;
  b->r[2] += a.r[0];
  b->dirty = true;
  a.r[1] += 1;
  return a;
}

export nh_regs nh_bump<nh_bus *bus>(nh_regs a, nh_regs *b) {
  nh_regs r = nh_drv_bump<bus>(a, b);
  r.r[0] = 9;
  return r;
}

implements nh_regs nh_bump(nh_regs a, nh_regs *b) {
  nh_regs r = nh_drv_bump(a, b);
  r.r[0] = 9;
  return r;
}

extern nh_page nh_drv_fill<nh_bus *bus>(nh_page a, uint8_t v, nh_page *b) {
  bus->calls += 1;
  b->data[299] = a.data[0] + v;
  a.data[150] = v;
  return a;
}

export nh_page nh_fill<nh_bus *bus>(nh_page a, uint8_t v, nh_page *b) {
  return nh_drv_fill<bus>(a, v, b);
}

implements nh_page nh_fill(nh_page a, uint8_t v, nh_page *b) {
  return nh_drv_fill(a, v, b);
}

extern nh_view nh_drv_shift<nh_bus *bus>(nh_view a, nh_view *b) {
  bus->calls += 1;
  b->at.x += a.at.x;
  b->base = a.base + 1;
  a.ro = true;
  return a;
}

export nh_view nh_shift<nh_bus *bus>(nh_view a, nh_view *b) {
  nh_view r = nh_drv_shift<bus>(a, b);
  r.base += 1;
  return r;
}

implements nh_view nh_shift(nh_view a, nh_view *b) {
  nh_view r = nh_drv_shift(a, b);
  r.base += 1;
  return r;
}

-- In Lean the structs are values of their Lean types, and the platform call is its model.
example : nh_bus → nh_pt → nh_pt → nh_pt × nh_bus × nh_pt := nh_add.impl
example : nh_bus → nh_view → nh_view → nh_view × nh_bus × nh_view := nh_shift.impl

nh_pt pt(int32_t x, int32_t y) {
  nh_pt p = {.x = x, .y = y};
  return p;
}

example : let (r, bus, b) := nh_add.impl default (pt 1 2) (pt 10 20)
    r = pt 2 2 ∧ bus.calls = 1 ∧ b = pt 11 22 := by decide

/-! Errors -/

uint32_t helper(void) {
  return 1;
}

/-- error: `helper` is not an `export`: an implementation implements one declared before it -/
#guard_msgs in
implements uint32_t helper(void) {
  return 2;
}

/-- error: an implementation has the C prototype of its export, `uint32_t nh_claims(void);`, not `int32_t nh_claims(void);` -/
#guard_msgs in
implements int32_t nh_claims(void) {
  return 0;
}

/-- error: `nh_claims` has an implementation already -/
#guard_msgs in
implements uint32_t nh_claims(void) {
  return 0;
}

export uint32_t nh_version(void) {
  return 1;
}

/-- error: an implementation has no model parameters: it runs on the real platform, keeping its own state in static variables -/
#guard_msgs in
implements uint32_t nh_version<nh_host *host>(void) {
  return 1;
}

/-- error: an implementation needs a body -/
#guard_msgs in
implements uint32_t nh_version(void);

export uint32_t nh_host_of<nh_host *host>(int32_t fd) {
  return host->cores[0] + (uint32_t)fd;
}

/-- error: `host` is a model parameter of `nh_drv_reserve`, which this implementation takes hidden to call it: a parameter or local of the same name would hide it -/
#guard_msgs in
implements uint32_t nh_host_of(int32_t fd) {
  uint32_t host = 0;
  nh_drv_reserve(fd, &host);
  return host;
}

export uint32_t nh_sum<nh_host *host>(uint32_t xs[], uint32_t n) {
  return xs[0] + n + host->cores[0];
}

#guard nh_sum.cExport == "uint32_t nh_sum(uint32_t xs[], uint32_t n);"

/-- error: `uint32_t xs[]` cannot cross between C and Lean: only scalars, handles, structs with C's layout and pointers to them can, a pointer only to be read and written through -/
#guard_msgs in
implements uint32_t nh_sum(uint32_t xs[], uint32_t n) {
  return xs[0] + n;
}

section
open CStyle.Ext.Lean
lean struct nh_log {
  uint32_t lines[];
};
end

-- A struct without C's layout does not cross.
export uint32_t nh_log_size<nh_bus *bus>(struct nh_log log) {
  return bus->calls + log.lines[0];
}

/-- error: `struct nh_log log` cannot cross between C and Lean: only scalars, handles, structs with C's layout and pointers to them can, a pointer only to be read and written through -/
#guard_msgs in
implements uint32_t nh_log_size(struct nh_log log) {
  return 0;
}

-- A spec function, with model parameters, passes the model, as before.
/-- error: `nh_drv_reserve` takes 1 model argument first: call it `nh_drv_reserve<...>(...)` -/
#guard_msgs in
int32_t reserve_any<nh_host *host>(int32_t fd) {
  uint32_t slot = 0;
  return nh_drv_reserve(fd, &slot);
}

/-- error: `host` is a model parameter of `nh_drv_free`, which this helper takes hidden to call it: a parameter or local of the same name would hide it -/
#guard_msgs in
uint32_t free_host(int32_t host) {
  return nh_drv_free(host);
}

uint32_t free_late(int32_t fd);

/-- error: functions calling each other through prototypes cannot make platform calls: `free_late` does -/
#guard_msgs in
uint32_t free_late(int32_t fd) {
  return nh_drv_free(fd);
}
