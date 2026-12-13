module

public import CStyle
-- The `#guard`s run CStyle's runtime functions while this module compiles.
meta import CStyle

/-! Refinement: `refines` generates the theorem that an implementation is equivalent to its spec,
here one calling the platform, which proofs read as the platform's model. `RefinesClaim` has an
implementation over a bitmask, of `Models`' spec. -/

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

-- A platform call: the driver reserves the next core of device `dev`, `*slot`.
extern bool nh_drv_reserve<nh_host *host>(uint32_t dev, uint32_t *slot) {
  if (dev >= 2) return false;
  if (host->claimed[dev] >= host->cores[dev]) return false;
  *slot = host->claimed[dev];
  host->claimed[dev]++;
  return true;
}

nh_core *nh_core_handle(uint32_t dev, uint32_t slot) {
  return (nh_core *)(uintptr_t)(dev * 16 + slot + 1);
}

-- The spec.
export nh_status nh_claim_core<nh_host *host>(uint32_t dev, nh_core **out) {
  if (dev >= 2) return NH_BAD_DEVICE;
  uint32_t slot = 0;
  if (!nh_drv_reserve<host>(dev, &slot)) return NH_BUSY;
  *out = nh_core_handle(dev, slot);
  return NH_OK;
}

export uint32_t nh_claims<nh_host *host>(void) {
  return host->claimed[0] + host->claimed[1];
}

-- The implementation: it asks the driver first, and counts claims itself.
static uint32_t claims = 0;

implements nh_status nh_claim_core(uint32_t dev, nh_core **out) {
  uint32_t slot = 0;
  if (!nh_drv_reserve(dev, &slot)) {
    if (dev >= 2) return NH_BAD_DEVICE;
    return NH_BUSY;
  }
  claims++;
  *out = nh_core_handle(dev, slot);
  return NH_OK;
}

implements uint32_t nh_claims(void) {
  return claims;
}

-- What the implementation's state means in the spec's model: the platform's state is the model.
nh_host abs<const nh_host *host>(void) {
  return *host;
}

-- The count it keeps is the platform's.
bool inv<const nh_host *host>(void) {
  return claims == host->claimed[0] + host->claimed[1];
}

refines nh_claim_core with abs, inv by
  simp [inv] at hinv
  simp [nh_claim_core, nh_claim_core.impl, nh_claim_core.impl.nh_drv_reserve, nh_drv_reserve, abs,
    inv]
  by_cases h1 : 2 ≤ dev
  · simp [h1, hinv]
  · by_cases h2 : host.cores[dev.toNat]! ≤ host.claimed[dev.toNat]!
    · simp [h1, h2, NH_BUSY, hinv]
    · have hd : dev.toNat < 2 := by
        have h := UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp h1)
        simpa using h
      simp [h1, h2, NH_OK, hinv]
      have hs := nh_host.claimed_size host
      generalize host.claimed = a at *
      generalize dev.toNat = i at *
      have hn : ∀ n : Nat, CStyle.CIndex.toNat n = n := fun _ => rfl
      simp only [hn]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [getElem!_pos, Array.getElem_modify, hs] <;> ac_rfl

refines nh_claims with abs, inv by
  simpa [nh_claims, nh_claims.impl, abs, inv] using hinv

/-! The generated statements: for every state where the invariant holds and every argument, the
implementation returns what the spec does, run on `abs` of the state, and writes the same through
each pointer; `abs` of its new state is the spec's new model; and the invariant still holds. The
platform's model, `host`, is part of the implementation's state, which it takes hidden. -/

example (host : nh_host) (claims dev : uint32_t) (out : nh_core.«*»)
    (hinv : inv host claims = true) :
    let got := nh_claim_core.impl host claims dev out
    let want := nh_claim_core (abs host) dev out
    got.1 = want.1 ∧ got.2.2.2 = want.2.2 ∧ abs got.2.1 = want.2.1 ∧
      inv got.2.1 got.2.2.1 = true :=
  nh_claim_core.refines host claims dev out hinv

-- One that writes no state has nothing to say about it.
example (claims : uint32_t) (host : nh_host) (hinv : inv host claims = true) :
    nh_claims.impl claims = nh_claims (abs host) :=
  nh_claims.refines claims host hinv

/-! Any sequence of calls on the implementation returns what the same calls on the spec do. -/

/-- A call of the API, with its arguments. -/
inductive Call where
  | claim (dev : uint32_t) (out : nh_core.«*»)
  | count

/-- What a call gives back to C: a claim's status and handle, or the count. -/
abbrev Ret := (nh_status × nh_core.«*») ⊕ uint32_t

def implCall (s : nh_host × uint32_t) : Call → Ret × (nh_host × uint32_t)
  | .claim dev out =>
    let r := nh_claim_core.impl s.1 s.2 dev out
    (.inl (r.1, r.2.2.2), (r.2.1, r.2.2.1))
  | .count => (.inr (nh_claims.impl s.2), s)

def specCall (host : nh_host) : Call → Ret × nh_host
  | .claim dev out =>
    let r := nh_claim_core host dev out
    (.inl (r.1, r.2.2), r.2.1)
  | .count => (.inr (nh_claims host), host)

theorem calls_refine (cs : List Call) (host : nh_host) (claims : uint32_t)
    (h : inv host claims = true) :
    (CStyle.runCalls implCall (host, claims) cs).1 = (CStyle.runCalls specCall (abs host) cs).1 :=
  (CStyle.runCalls_refines (impl := implCall) (spec := specCall) (fun s => abs s.1)
    (fun s => inv s.1 s.2 = true) (fun s c hs => by
    cases c with
    | claim dev out =>
      obtain ⟨h1, h2, h3, h4⟩ := nh_claim_core.refines s.1 s.2 dev out hs
      exact ⟨by simp [implCall, specCall, h1, h2], h3, h4⟩
    | count =>
      exact ⟨by simp [implCall, specCall, nh_claims.refines s.2 s.1 hs], rfl, hs⟩) cs _ h).1

/-! So what is proved of the spec holds of the implementation. -/

-- A property of the spec: a claim that succeeds counts one more.
bool prop_claim_counts<nh_host *host>(uint32_t dev) {
  uint32_t before = nh_claims<host>();
  nh_core *c = NULL;
  if (nh_claim_core<host>(dev, &c) != NH_OK) return true;
  return nh_claims<host>() == before + 1;
}

theorem prop_claim_counts_holds (host : nh_host) (dev : uint32_t) :
    (prop_claim_counts host dev).1 = true := by
  simp [prop_claim_counts, nh_claims, nh_claim_core, nh_drv_reserve]
  by_cases h1 : 2 ≤ dev
  · simp [h1, NH_OK, NH_BAD_DEVICE]
  · by_cases h2 : host.cores[dev.toNat]! ≤ host.claimed[dev.toNat]!
    · simp [h1, h2, NH_OK, NH_BUSY]
    · simp [h1, h2]
      have hd : dev.toNat < 2 := by
        have h := UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp h1)
        simpa using h
      have hs := nh_host.claimed_size host
      generalize host.claimed = a at *
      generalize dev.toNat = i at *
      have hn : ∀ n : Nat, CStyle.CIndex.toNat n = n := fun _ => rfl
      simp only [hn]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [getElem!_pos, Array.getElem_modify, hs] <;> ac_rfl

-- The same of the implementation, from the refinement theorems and the spec's property.
theorem impl_claim_counts (host : nh_host) (claims dev : uint32_t) (h : inv host claims = true) :
    let r := nh_claim_core.impl host claims dev c_null%
    r.1 = NH_OK → nh_claims.impl r.2.2.1 = nh_claims.impl claims + 1 := by
  intro r hok
  obtain ⟨h1, -, h3, h4⟩ := nh_claim_core.refines host claims dev c_null% h
  rw [nh_claims.refines _ _ h4, nh_claims.refines _ _ h, h3]
  have p := prop_claim_counts_holds (abs host) dev
  simp only [prop_claim_counts] at p
  rw [h1] at hok
  simpa [hok] using p

/-! Errors -/

export uint32_t nh_version(void) {
  return 1;
}

/-- error: `nh_version` has no implementation: `refines` proves one equivalent to its spec -/
#guard_msgs in
refines nh_version with abs by
  rfl

nh_host abs_of<const nh_host *host>(uint32_t _k) {
  return *host;
}

/-- error: `abs_of` takes parameters: it reads the implementation's state alone, as `T abs_of(void)` reading static variables, with the platform's models as its model parameters -/
#guard_msgs in
refines nh_claims with abs_of by
  rfl
