module

public import CStyle

/-! The worked example of docs/writing-an-api.md: the API and its spec, in one declaration, in the
module named like the API, whose other modules nest under it in `CStyleTest/Claim/`. A host has
devices, each with cores, and `nh_claim_core` hands out a free core of a device. The model is the
state the API's behaviour depends on, as plain C structs. -/

open CStyle.Ext.Api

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

-- A spec helper, not part of the API. The device a handle stands for, or `num_devices` for none.
uint32_t nh_device_index<const nh_host *host>(nh_device *device) {
  uintptr_t id = (uintptr_t)device;
  if (id == 0 || id > (uintptr_t)host->num_devices) return host->num_devices;
  return (uint32_t)(id - 1);
}

-- The handle for core `i` of a device. Callers may only compare handles: properties promise
-- nothing about their numbering, so an implementation is free to number them its own way.
nh_core *nh_core_handle(uint32_t device, uint32_t i) {
  return (nh_core *)(uintptr_t)(device * 4 + i + 1);
}

-- Claims the first free core of `device` and hands it out in `out`.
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
