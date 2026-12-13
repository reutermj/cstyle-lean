module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Implementations: the code C runs for an export, with the export's C prototype, its own state in
static variables, and real platform calls. -/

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
  host->claimed[fd]++;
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
  claims++;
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

/-- error: `uint32_t xs[]` cannot cross between C and Lean: only scalars, handles and pointers to them can, a pointer only to be read and written through -/
#guard_msgs in
implements uint32_t nh_sum(uint32_t xs[], uint32_t n) {
  return xs[0] + n;
}

-- Outside an implementation a platform call passes the model, as before.
/-- error: `nh_drv_reserve` takes 1 model argument first: call it `nh_drv_reserve<...>(...)` -/
#guard_msgs in
int32_t reserve_any(int32_t fd) {
  uint32_t slot = 0;
  return nh_drv_reserve(fd, &slot);
}
