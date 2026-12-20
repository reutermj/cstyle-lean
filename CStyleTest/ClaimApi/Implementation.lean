module

public import CStyle
public import CStyleTest.ClaimApi.Spec

/-! Part 4 of the worked example in docs/writing-an-api.md: a fast implementation, proved
equivalent to the spec in `CStyleTest.ClaimApi.Refinement`. Cores are never released, so the
claimed cores of a device are always its first few, and a count replaces the spec's loop. -/

open CStyle.Ext.Api

static uint32_t num_devices = 2;
static uint32_t num_cores[2] = {2, 1};
-- Cores are claimed in order: those below `next_core[d]` are claimed.
static uint32_t next_core[2];

implements nh_status nh_claim_core(nh_device *device, nh_core **out) {
  uintptr_t id = (uintptr_t)device;
  if (id == 0 || id > (uintptr_t)num_devices) return NH_BAD_DEVICE;
  uint32_t d = (uint32_t)(id - 1);
  if (next_core[d] >= num_cores[d] || next_core[d] >= 4) return NH_BUSY;
  *out = nh_core_handle(d, next_core[d]);
  next_core[d] += 1;
  return NH_OK;
}

/-! ### What its state means in the spec's model

The refinement's abstraction function and invariant read the static variables, so they are C
functions of this module; the proof is in a module of its own. -/

nh_dev_state dev_state(uint32_t n, uint32_t next) {
  nh_dev_state s = {.num_cores = n};
  s.cores[0].claimed = next > 0;
  s.cores[1].claimed = next > 1;
  s.cores[2].claimed = next > 2;
  s.cores[3].claimed = next > 3;
  return s;
}

nh_host abs(void) {
  nh_host h = {.num_devices = num_devices};
  h.devices[0] = dev_state(num_cores[0], next_core[0]);
  h.devices[1] = dev_state(num_cores[1], next_core[1]);
  return h;
}

-- The model has room for two devices of four cores.
bool inv(void) {
  return num_devices <= 2 && num_cores[0] <= 4 && num_cores[1] <= 4;
}
