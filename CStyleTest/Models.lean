module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Model parameters: an API function declares the state its spec runs over, `<nh_host *host>`,
which it takes first, and which its C prototype leaves out. -/

open CStyle.Ext.Api CStyle.Ext.Lean

typedef struct nh_core nh_core;
typedef struct nh_device nh_device;
typedef int32_t nh_status;

const nh_status NH_OK = 0;
const nh_status NH_BUSY = 1;
const nh_status NH_BAD_DEVICE = 2;

typedef struct {
  bool claimed;
} nh_core_state;

typedef struct {
  nh_core_state cores[4];
  uint32_t num_cores;
} nh_dev_state;

-- The model: the devices a host has, and their cores.
typedef struct {
  nh_dev_state devices[2];
  uint32_t num_devices;
} nh_host;

-- A spec helper: a model parameter, not part of the API. The device a handle stands for, or
-- `num_devices` for none.
uint32_t nh_device_index<const nh_host *host>(nh_device *device) {
  uintptr_t id = (uintptr_t)device;
  if (id == 0 || id > (uintptr_t)host->num_devices) return host->num_devices;
  return (uint32_t)(id - 1);
}

nh_core *nh_core_handle(uint32_t device, uint32_t i) {
  return (nh_core *)(uintptr_t)(device * 4 + i + 1);
}

-- The API: `nh_status nh_claim_core(nh_device *device, nh_core **out);` in C.
export nh_status nh_claim_core<nh_host *host>(nh_device *device, nh_core **out) {
  uint32_t d = nh_device_index<host>(device);
  if (d >= host->num_devices) return NH_BAD_DEVICE;
  -- `cores` holds 4, whatever `num_cores` says.
  for (uint32_t i = 0; i < host->devices[d].num_cores && i < 4; i += 1) {
    if (!host->devices[d].cores[i].claimed) {
      host->devices[d].cores[i].claimed = true;
      *out = nh_core_handle(d, i);
      return NH_OK;
    }
  }
  return NH_BUSY;
}

-- `export` without a model parameter: part of the API all the same.
export uint32_t nh_version(void) {
  return 3;
}

-- A platform call, whose body is its model.
extern int32_t nh_drv_reserve<nh_host *host>(int32_t fd, uint32_t *slot) {
  if (fd < 0 || (uint32_t)fd >= host->num_devices) return -1;
  *slot = host->devices[fd].num_cores;
  return 0;
}

-- The spec is a Lean function taking the model first.
-- References come back after the result, the model first. `device`, a handle passed on to a call,
-- is not one: nothing can be written through a handle.
example : nh_host → nh_device.«*» → nh_core.«*» →
    nh_status × nh_host × nh_core.«*» := nh_claim_core

#guard nh_claim_core.cExport == "nh_status nh_claim_core(nh_device *device, nh_core **out);"
#guard nh_version.cExport == "uint32_t nh_version(void);"

export uint32_t nh_total(const uint32_t xs[], uint32_t n) {
  uint32_t t = 0;
  for (uint32_t i = 0; i < n; i += 1) t += xs[i];
  return t;
}

#guard nh_total.cExport == "uint32_t nh_total(const uint32_t xs[], uint32_t n);"

-- `(void)`: the model alone.
export uint32_t nh_num_devices<const nh_host *host>(void) {
  return host->num_devices;
}

#guard nh_num_devices.cExport == "uint32_t nh_num_devices(void);"
#guard nh_num_devices default == 0
#guard nh_drv_reserve.cExtern == "int32_t nh_drv_reserve(int32_t fd, uint32_t *slot);"

-- An `extern`'s prototype spells `char` as `int8_t`, as an export's does: the platform's C must
-- agree with the core that it is signed.
extern char nh_drv_tag(char c) { return c; }

#guard nh_drv_tag.cExtern == "int8_t nh_drv_tag(int8_t c);"
#guard nh_claim_core.cModelParams == "1"

nh_host two_devices(void) {
  nh_host h = {.num_devices = 2};
  h.devices[0].num_cores = 2;
  h.devices[1].num_cores = 1;
  return h;
}

nh_device *device(uint32_t i) {
  return (nh_device *)(uintptr_t)(i + 1);
}

-- What each claim returns, and the handle it hands out.
uint32_t claims(uint32_t dev) {
  nh_host h = two_devices();
  nh_core *c = NULL;
  uint32_t r = 0;
  for (uint32_t k = 0; k < 4; k += 1) {
    nh_status s = nh_claim_core<&h>(device(dev), &c);
    r = r * 10 + (uint32_t)s;
  }
  return r * 100 + (uint32_t)(uintptr_t)c;
}

#guard claims 0 == 1102  -- OK, OK, BUSY, BUSY; the last handle is core 1's
#guard claims 1 == 11105
#guard claims 5 == 222200

uint32_t reserve(int32_t fd) {
  nh_host h = two_devices();
  uint32_t slot = 9;
  if (nh_drv_reserve<&h>(fd, &slot) < 0) return 100;
  return slot;
}

#guard reserve 0 == 2
#guard reserve 1 == 1
#guard reserve 2 == 100

-- A model argument holding a comparison needs parentheses.
bool pick<bool flag>(uint32_t x) {
  return flag && x > 0;
}

bool picks(uint32_t a, uint32_t b) {
  return pick<(a < b)>(1);
}

#guard picks 1 2
#guard !picks 2 1

-- In a Lean term.
#guard c!(pick<true>(1))
#guard c!(nh_device_index<two_devices()>(device(1))) == 1

-- A `static` function keeps its model parameters private, as it is.
static uint32_t scaled<uint32_t k>(uint32_t x) {
  return k * x;
}

static uint32_t six(void) {
  return scaled<3>(2);
}

#guard six == 6

/-! Functions calling each other, declared first with their model parameters. -/

bool is_even<uint32_t bias>(uint32_t n);

bool is_odd<uint32_t bias>(uint32_t n) {
  if (n == bias) return false;
  return is_even<bias>(n - 1);
}

bool is_even<uint32_t bias>(uint32_t n) {
  if (n == bias) return true;
  return is_odd<bias>(n - 1);
}

#guard is_even 0 10
#guard is_odd 2 5

/-! C's reading of `a < b > (c)`, comparisons, needs parentheses: written bare it is a call. -/

bool compares(uint32_t a, uint32_t b, bool c) {
  return (a < b) > (c);
}

#guard !compares 1 2 true
#guard compares 1 2 false

/-! Errors -/

/-- error: `a` has no model parameters, so `a<...>(...)` cannot call it; C's comparisons `a < b > (c)` need parentheses: `(a < b) > (c)` -/
#guard_msgs in
bool bare(uint32_t a, uint32_t b, bool c) {
  return a < b > (c);
}

/-- error: `nh_core_handle` has no model parameters, so `nh_core_handle<...>(...)` cannot call it; C's comparisons `a < b > (c)` need parentheses: `(a < b) > (c)` -/
#guard_msgs in
nh_core *no_model(void) {
  return nh_core_handle<1>(0, 0);
}

/-- error: `nh_claim_core` takes 1 model argument first: call it `nh_claim_core<...>(...)` -/
#guard_msgs in
nh_status forgot(nh_device *dev) {
  nh_core *c = NULL;
  return nh_claim_core(dev, &c);
}

/-- error: `pick` takes 1 model argument, not 2 -/
#guard_msgs in
bool too_many(void) {
  return pick<true, false>(1);
}

/-- error: `count` takes 1 model argument first: call it `count<...>(...)` -/
#guard_msgs in
uint32_t count<uint32_t step>(uint32_t n) {
  if (n == 0) return 0;
  return count(n - 1);
}

/-- error: `nh_core_handle` has no model parameters, so `nh_core_handle<...>(...)` cannot call it; C's comparisons `a < b > (c)` need parentheses: `(a < b) > (c)` -/
#guard_msgs in
example := c!(nh_core_handle<1>(0, 0))

/-- error: an `extern` function's body is its model: it needs one -/
#guard_msgs in
extern int32_t nh_drv_open<nh_host *host>(int32_t fd);

bool twice<uint32_t a>(uint32_t n);

/-- error: `twice` has 2 model parameters here, but 1 in its prototype -/
#guard_msgs in
bool twice<uint32_t a, uint32_t b>(uint32_t n) {
  return n == a + b;
}
