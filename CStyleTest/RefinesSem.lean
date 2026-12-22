module

public import CStyle
import all CStyleTest.Refines
meta import CStyleTest.Refines

/-! `CStyleTest/Refines.lean`'s implementation, as printed C, run and proved by its semantics
(`CStyle.CSem`), with a platform whose model keeps state: the driver that reserves cores.

The semantics passes calls only the static variables, so the platform's model is kept among them,
under names no C identifier spells (`host.claimed`): the program cannot read or write them, and
`platform` answers the driver's calls from them with the driver's model, `nh_drv_reserve`. The
proofs take any `Calls` whose functions do what their own theorems say, then the program's.
`nh_claim_core.refines` then carries over: the C refines the spec. `import all` reads the
implementation's static variables and the refinement theorems. -/

open CStyle.Ext.Api CStyle.CAst

def P : Prog := c_ast% CStyleTest.Refines

/-- A `uint32_t` the semantics holds as `v`. -/
def u32 (v : Int) : uint32_t := UInt32.ofNat v.toNat

/-- The platform's model as static arrays the program cannot name. -/
def hostArrs (host : nh_host) : List (String × Ty × List Int) :=
  [("host.cores", .u32, host.cores.toList.map (·.toNat)),
    ("host.claimed", .u32, host.claimed.toList.map (·.toNat))]

/-- The platform's model, read from the static arrays that hold it. -/
def hostOf (g : Globals) : nh_host :=
  let elems (a : String) (i : Nat) : uint32_t :=
    u32 ((((arrOf a g.arrs).map (·.2)).getD []).getD i 0)
  (default : nh_host)
    |>.modifyElem_cores 0 (fun _ => elems "host.cores" 0)
    |>.modifyElem_cores 1 (fun _ => elems "host.cores" 1)
    |>.modifyElem_claimed 0 (fun _ => elems "host.claimed" 0)
    |>.modifyElem_claimed 1 (fun _ => elems "host.claimed" 1)

/-- `g` with the platform's model `host`. -/
def withHost (g : Globals) (host : nh_host) : Globals :=
  { g with arrs := g.arrs.map fun (a, t, xs) =>
      (a, t, (((hostArrs host).find? (·.1 = a)).map (·.2.2)).getD xs) }

/-- The platform: the driver's call, answered by its model, which it reads and writes where the
static variables keep it. -/
def platform : Calls
  | "nh_drv_reserve", [dev, slot], g =>
    let r := nh_drv_reserve (hostOf g) (u32 dev) (u32 slot)
    .ok (some (if r.1 then 1 else 0), [r.2.2.toNat], withHost g r.2.1)
  | _, _, _ => .ub

/-- The static variables: the implementation's count, and the platform's model. -/
def G (host : nh_host) (claims : uint32_t) : Globals :=
  { vars := [("claims", .u32, claims.toNat)], arrs := hostArrs host }

theorem hostOf_G (host : nh_host) (vars) : hostOf { vars, arrs := hostArrs host } = host := by
  have hc := nh_host.cores_size host
  have hl := nh_host.claimed_size host
  rw [nh_host.ext_iff]
  constructor <;> apply Array.ext <;> simp_all [hostOf, hostArrs, arrOf]
  all_goals
    intro i hi _
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [Array.getElem_modify, u32]

theorem withHost_G (host host' : nh_host) (vars) :
    withHost { vars, arrs := hostArrs host } host' = { vars, arrs := hostArrs host' } := by
  simp [withHost, hostArrs]

theorem wrap_u32 (x : uint32_t) : Ty.u32.wrap ↑x.toNat = ↑x.toNat := by
  have := x.toNat_lt
  simp [Ty.wrap, Ty.bits, Ty.signed]
  omega

theorem wrap_ptr (x : UInt64) : (Ty.ptr c).wrap ↑x.toNat = ↑x.toNat := by
  have := x.toNat_lt
  simp [Ty.wrap, Ty.bits, Ty.signed]
  omega

theorem u32_zero : u32 (Ty.u32.wrap 0) = 0 := rfl

theorem u32_toNat (x : uint32_t) : u32 ↑x.toNat = x := by
  simp [u32]

/-- The C of `nh_claim_core` does what its Lean implementation does, with any `Calls` where the
driver is the platform's and `nh_core_handle` does what its Lean definition does. -/
theorem nh_claim_core_runs (calls : Calls) (fuel : Nat) (host : nh_host) (claims dev : uint32_t)
    (out : nh_core.«*»)
    (hdrv : ∀ args g, calls "nh_drv_reserve" args g = platform "nh_drv_reserve" args g)
    (hhandle : ∀ (d s : uint32_t) g, calls "nh_core_handle" [d.toNat, s.toNat] g =
      .ok (some (nh_core_handle d s).id.toNat, [], g)) :
    let r := nh_claim_core.impl host claims dev out
    Fn.run .iso calls fuel (c_fn% nh_claim_core) [dev.toNat, out.id.toNat] (G host claims) =
      .ok (some r.1.toInt, [r.2.2.2.id.toNat], G r.2.1 r.2.2.1) := by
  simp only [nh_claim_core.impl, nh_claim_core.impl.nh_drv_reserve, dite_eq_ite]
  have hle : ((2 : Int) ≤ ↑dev.toNat) = (2 ≤ dev) := by
    rw [UInt32.le_iff_toNat_le]; simp; omega
  by_cases hd : 2 ≤ dev <;> by_cases hb : (nh_drv_reserve host dev 0).1 = true <;>
    simp (config := { decide := true }) [Fn.run, S.exec, E.eval, E.evalList, Arg.eval, Store.get,
      Store.set, Store.push, Store.close, Store.getTyped, valOf, setVal, writeBack, inBlock,
      CStyle.CAst.cond, E.scalar, E.check, E.const, E.arith, Ty.isAgg, Op.overflows, Op.eval,
      Cmp.eval, G, hdrv, platform, hostOf_G, withHost_G, wrap_u32, wrap_ptr, u32_toNat, u32_zero, hb,
      NH_OK, NH_BUSY, NH_BAD_DEVICE, hle, hd, hhandle]
  all_goals simp [Ty.wrap, Ty.bits, Ty.signed] <;> omega

theorem find_claim_core : P.fns.find? (·.name = "nh_claim_core") = some (c_fn% nh_claim_core) := rfl
theorem find_core_handle :
    P.fns.find? (·.name = "nh_core_handle") = some { c_fn% nh_core_handle with static := true } :=
  rfl
theorem find_drv_reserve : P.fns.find? (·.name = "nh_drv_reserve") = none := rfl

theorem nh_core_handle_runs (calls : Calls) (fuel : Nat) (dev slot : uint32_t) (g : Globals) :
    Fn.run .iso calls fuel { c_fn% nh_core_handle with static := true } [dev.toNat, slot.toNat] g =
      .ok (some (nh_core_handle dev slot).id.toNat, [], g) := by
  simp (config := { decide := true }) [Fn.run, S.exec, E.eval, Store.getTyped, valOf, E.scalar,
    E.check, E.const, E.arith, Op.overflows, Op.eval, nh_core_handle, CStyle.CCast.cast,
    CStyle.CHandle.ofId, Ty.wrap, Ty.bits, Ty.signed]
  have := dev.toNat_lt
  omega


theorem calls_drv_reserve (fuel : Nat) (args : List Int) (g : Globals) :
    Prog.calls .iso P.fns platform (fuel + 1) "nh_drv_reserve" args g =
      platform "nh_drv_reserve" args g := by
  simp only [Prog.calls, find_drv_reserve]

theorem calls_core_handle (fuel : Nat) (dev slot : uint32_t) (g : Globals) :
    Prog.calls .iso P.fns platform (fuel + 1) "nh_core_handle" [dev.toNat, slot.toNat] g =
      .ok (some (nh_core_handle dev slot).id.toNat, [], g) := by
  simp only [Prog.calls, find_core_handle]
  exact nh_core_handle_runs _ _ _ _ _

/-- The C of `nh_claim_core`, run by the semantics with the platform answering for the driver,
does what its Lean implementation does: it returns the same status, writes the same handle, and
leaves the same count and the same model of the platform. -/
theorem nh_claim_core_c (fuel : Nat) (host : nh_host) (claims dev : uint32_t)
    (out : nh_core.«*») :
    let r := nh_claim_core.impl host claims dev out
    Prog.calls .iso P.fns platform (fuel + 2) "nh_claim_core" [dev.toNat, out.id.toNat]
        (G host claims) =
      .ok (some r.1.toInt, [r.2.2.2.id.toNat], G r.2.1 r.2.2.1) := by
  simp only [Prog.calls.eq_2, find_claim_core]
  exact nh_claim_core_runs _ _ _ _ _ _ (calls_drv_reserve fuel) (calls_core_handle fuel)

theorem find_claims : P.fns.find? (·.name = "nh_claims") = some (c_fn% nh_claims) := rfl

theorem nh_claims_c (fuel : Nat) (host : nh_host) (claims : uint32_t) :
    Prog.calls .iso P.fns platform (fuel + 1) "nh_claims" [] (G host claims) =
      .ok (some (nh_claims.impl claims).toNat, [], G host claims) := by
  simp (config := { decide := true }) only [Prog.calls.eq_2, find_claims]
  simp (config := { decide := true }) [Fn.run, S.exec, E.eval, Store.getTyped, valOf, E.scalar,
    E.check, G, nh_claims.impl, wrap_u32]

/-- So the C refines the spec: from a state where the invariant holds, it returns what the spec
returns run on `abs` of the state, writes the same handle, leaves the spec's new model, and keeps
the invariant. -/
theorem nh_claim_core_c_refines (fuel : Nat) (host : nh_host) (claims dev : uint32_t)
    (out : nh_core.«*») (hinv : inv host claims = true) :
    let want := nh_claim_core (abs host) dev out
    let got := nh_claim_core.impl host claims dev out
    Prog.calls .iso P.fns platform (fuel + 2) "nh_claim_core" [dev.toNat, out.id.toNat]
        (G host claims) =
      .ok (some want.1.toInt, [want.2.2.id.toNat], G got.2.1 got.2.2.1) ∧
      abs got.2.1 = want.2.1 ∧ inv got.2.1 got.2.2.1 = true := by
  obtain ⟨h1, h2, h3, h4⟩ := nh_claim_core.refines host claims dev out hinv
  exact ⟨by rw [nh_claim_core_c, h1, h2], h3, h4⟩

theorem nh_claims_c_refines (fuel : Nat) (host : nh_host) (claims : uint32_t)
    (hinv : inv host claims = true) :
    Prog.calls .iso P.fns platform (fuel + 1) "nh_claims" [] (G host claims) =
      .ok (some (nh_claims (abs host)).toNat, [], G host claims) := by
  rw [nh_claims_c, nh_claims.refines claims host hinv]

/-- So what is proved of the spec holds of the C: after a claim that succeeds, the C counts one
more than the spec did before it. -/
theorem c_claim_counts (fuel : Nat) (host : nh_host) (claims dev : uint32_t)
    (h : inv host claims = true) :
    let r := nh_claim_core.impl host claims dev c_null%
    r.1 = NH_OK →
      Prog.calls .iso P.fns platform (fuel + 1) "nh_claims" [] (G r.2.1 r.2.2.1) =
        .ok (some (nh_claims (abs host) + 1).toNat, [], G r.2.1 r.2.2.1) := by
  intro r hok
  rw [nh_claims_c, ← nh_claims.refines claims host h]
  have := impl_claim_counts host claims dev h hok
  simp only [r] at this ⊢
  rw [this]

/-! Runs: the C, run by the semantics, against the spec on its model, on states where the
invariant holds. -/

/-- Models of the platform: devices with no cores to all of them claimed, and counts at their
type's edge. -/
def hosts : List nh_host := Id.run do
  let mut hs := []
  for (c0, c1) in [(0, 0), (1, 2), (3, 3), (0xffffffff, 1)] do
    for (u0, u1) in [(0, 0), (1, 2), (3, 0), (0xfffffffe, 0)] do
      hs := ((default : nh_host) |>.modifyElem_cores 0 (fun _ => c0) |>.modifyElem_cores 1 (fun _ => c1)
        |>.modifyElem_claimed 0 (fun _ => u0) |>.modifyElem_claimed 1 (fun _ => u1)) :: hs
  return hs

#guard hosts.all fun host => ([0, 1, 2, 7, 0xffffffff] : List uint32_t).all fun dev =>
  ([0, 33] : List uintptr_t).all fun o =>
  let claims := host.claimed[0]! + host.claimed[1]!
  let want := nh_claim_core host dev ⟨o⟩
  let claims' := if want.1 = NH_OK then claims + 1 else claims
  Prog.calls .iso P.fns platform 3 "nh_claim_core" [dev.toNat, o.toNat] (G host claims) ==
    .ok (some want.1.toInt, [want.2.2.id.toNat], G want.2.1 claims')

#guard hosts.all fun host =>
  let claims := host.claimed[0]! + host.claimed[1]!
  Prog.calls .iso P.fns platform 2 "nh_claims" [] (G host claims) ==
    .ok (some (nh_claims host).toNat, [], G host claims)

