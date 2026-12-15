module

public import CStyle
public import CStyleTest.ClaimApi.Spec
import CStyleTest.ClaimApi.Proofs

/-! Part 2 of the worked example in docs/writing-an-api.md: properties, what the API promises.
Each is a C function returning `bool`, true when the property holds, and `#property` states that
it holds for every value of its parameters. A precondition is an early `return true`. Properties
take the model by value and pass its address to calls, so they return a plain `bool`. -/

open CStyle.Ext.Api

-- Two successful claims on a device never return the same core.
bool prop_claims_are_exclusive(nh_host host, nh_device *dev) {
  nh_core *a = NULL;
  nh_core *b = NULL;
  if (nh_claim_core<&host>(dev, &a) != NH_OK) return true;
  if (nh_claim_core<&host>(dev, &b) != NH_OK) return true;
  return a != b;
}

#property prop_claims_are_exclusive by
  intro host dev
  simp only [prop_claims_are_exclusive]
  generalize hr1 : nh_claim_core host dev (CStyle.CHandle.ofId 0) = r1
  by_cases h1 : r1.1 = NH_OK
  · obtain ⟨i, hi, hd, -, hh, ho⟩ := nh_claim_core_ok host dev _ (hr1 ▸ h1)
    rw [hr1] at hh ho
    rw [hh]
    generalize hr2 :
      nh_claim_core (claimed host (nh_device_index host dev) i) dev (CStyle.CHandle.ofId 0) = r2
    by_cases h2 : r2.1 = NH_OK
    · obtain ⟨j, hj, -, hc', -, ho'⟩ := nh_claim_core_ok _ dev _ (hr2 ▸ h2)
      rw [hr2] at ho'
      rw [nh_device_index_claimed] at hc' ho'
      have hij : i ≠ j := by
        rintro rfl
        simp [claimed_core _ _ _ hd hi] at hc'
      simp [h1, h2, ho, ho']
      exact fun e => hij (nh_core_handle_inj _ _ _ hd hi hj e)
    · simp [h1, h2]
  · simp [h1]

-- A successful claim hands out a core.
bool prop_claim_hands_out_a_core(nh_host host, nh_device *dev) {
  nh_core *c = NULL;
  if (nh_claim_core<&host>(dev, &c) != NH_OK) return true;
  return c != NULL;
}

#property prop_claim_hands_out_a_core by
  intro host dev
  simp only [prop_claim_hands_out_a_core]
  generalize hr : nh_claim_core host dev (CStyle.CHandle.ofId 0) = r
  by_cases h : r.1 = NH_OK
  · obtain ⟨i, hi, hd, -, -, ho⟩ := nh_claim_core_ok host dev _ (hr ▸ h)
    rw [hr] at ho
    simp [h, ho, nh_core_handle_id_ne_zero _ _ hd hi]
  · simp [h]

-- The theorem `#property` states: the property holds for every value of its parameters.
/-- info: prop_claims_are_exclusive.holds (host : nh_host) (dev : nh_device.«*») : prop_claims_are_exclusive host dev = true -/
#guard_msgs in
#check prop_claims_are_exclusive.holds

/-! Witnesses: properties with no parameters, proved by running them. Each property with early
returns gets one that reaches its last `return`, to show the early returns leave something to
prove. -/

-- A host with two devices, of two cores and one.
nh_host two_devices(void) {
  nh_host h = {.num_devices = 2};
  h.devices[0].num_cores = 2;
  h.devices[1].num_cores = 1;
  return h;
}

nh_device *device(uint32_t i) {
  return (nh_device *)(uintptr_t)(i + 1);
}

bool witness_two_claims_succeed(void) {
  nh_host host = two_devices();
  nh_core *a = NULL;
  nh_core *b = NULL;
  if (nh_claim_core<&host>(device(0), &a) != NH_OK) return false;
  if (nh_claim_core<&host>(device(0), &b) != NH_OK) return false;
  return a != b;
}

#witness witness_two_claims_succeed

bool witness_claim_succeeds(void) {
  nh_host host = two_devices();
  nh_core *c = NULL;
  if (nh_claim_core<&host>(device(1), &c) != NH_OK) return false;
  return c != NULL;
}

#witness witness_claim_succeeds

-- The build checks the proofs use only Lean's standard axioms.
/-- info: 'prop_claims_are_exclusive.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_claims_are_exclusive.holds

/-- info: 'prop_claim_hands_out_a_core.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_claim_hands_out_a_core.holds
