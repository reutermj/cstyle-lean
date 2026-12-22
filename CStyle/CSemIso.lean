module

public import CStyle.CSem

/-!
# ISO C and `-fwrapv`

A run that ISO C defines does the same with `-fwrapv`: the dialects differ only where a signed
result is outside its type, which ISO C leaves undefined and `-fwrapv` wraps. So a theorem that a
program is never undefined under ISO C, and agrees with a Lean function, holds for it compiled with
`-fwrapv` too (`Fn.run_iso_le`).
-/

@[expose] public section

namespace CStyle.CAst

/-- `r` is undefined, or it is `s`: a run under ISO C refines the same run with `-fwrapv`. -/
def Res.le (r s : Res α) : Prop := r = .ub ∨ r = s

theorem Res.le_refl (r : Res α) : r.le r := .inr rfl

theorem Res.ub_le (s : Res α) : (Res.ub : Res α).le s := .inl rfl

theorem Res.le_bind {r s : Res α} {f g : α → Res β} (h : r.le s) (hf : ∀ a, (f a).le (g a)) :
    (r >>= f).le (s >>= g) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · cases r with
    | ok a => exact hf a
    | _ => exact .inr rfl

theorem Res.le_ite {c : Prop} [Decidable c] {r₁ s₁ r₂ s₂ : Res α} (h₁ : r₁.le s₁)
    (h₂ : r₂.le s₂) : (if c then r₁ else r₂).le (if c then s₁ else s₂) := by
  split <;> assumption

/-- Each function of `c₁` refines that of `c₂`. -/
def Calls.le (c₁ c₂ : Calls) : Prop := ∀ f args g, (c₁ f args g).le (c₂ f args g)

theorem Calls.le_refl (c : Calls) : c.le c := fun _ _ _ => Res.le_refl _

theorem E.arith_le {op : Op} {t : Ty} {x y : Int} :
    (E.arith .iso op t x y).le (E.arith .wrapv op t x y) := by
  unfold E.arith
  split
  · exact Res.le_refl _
  · split
    · exact Res.ub_le _
    · simp [Res.le]

theorem E.unary_le {b : Bool} {t : Ty} {v : Int} :
    (E.unary .iso b t v).le (E.unary .wrapv b t v) := by
  unfold E.unary
  split
  · exact Res.le_refl _
  · split
    · exact Res.ub_le _
    · simp [Res.le]

/-- Takes apart a goal that two runs of the same shape refine each other, step by step. -/
local macro "mono" : tactic => `(tactic| repeat' (first
  | exact Res.le_refl _
  | exact Res.ub_le _
  | exact E.arith_le
  | exact E.unary_le
  | assumption
  | (apply_assumption; done)
  | exact ‹Calls.le _ _› _ _ _
  | apply Res.le_bind
  | apply Res.le_ite
  | (intro)
  | split))

variable {c₁ c₂ : Calls}

mutual

/-- An expression ISO C defines has the same value with `-fwrapv`, with callees that refine
the other's. -/
theorem E.eval_le (hc : c₁.le c₂) (σ : Store) : ∀ e, (E.eval .iso c₁ σ e).le (E.eval .wrapv c₂ σ e)
  | .lit .. | .named .. | .var .. | .load .. | .field .. | .zero _ | .init .. | .strnlen .. => by
    simp only [E.eval]; mono
  | .index t a n i => by
    have := E.eval_le hc σ i
    simp only [E.eval]; mono
  | .neg t a | .compl t a | .not a | .cast t _ a => by
    have := E.eval_le hc σ a
    simp only [E.eval]; mono
  | .bin op t a b => by
    have := E.eval_le hc σ a
    have := E.eval_le hc σ b
    rw [E.eval.eq_def, E.eval.eq_def]; dsimp only; mono
  | .cmp _ _ a b => by
    have := E.eval_le hc σ a
    have := E.eval_le hc σ b
    simp only [E.eval]; mono
  | .land a b => by
    have := E.eval_le hc σ a
    have := E.eval_le hc σ b
    simp only [E.eval]; mono
  | .lor a b => by
    have := E.eval_le hc σ a
    have := E.eval_le hc σ b
    simp only [E.eval]; mono
  | .cond t c a b => by
    have := E.eval_le hc σ c
    have := E.eval_le hc σ a
    have := E.eval_le hc σ b
    simp only [E.eval]; mono
  | .call t f args => by
    have := E.evalList_le hc σ args
    have := hc f
    simp only [E.eval]; mono
termination_by e => sizeOf e

theorem E.evalList_le (hc : c₁.le c₂) (σ : Store) :
    ∀ es, (E.evalList .iso c₁ σ es).le (E.evalList .wrapv c₂ σ es)
  | [] => by simp only [E.evalList]; mono
  | e :: es => by
    have := E.eval_le hc σ e
    have := E.evalList_le hc σ es
    simp only [E.evalList]; mono
termination_by es => sizeOf es

end

omit c₁ c₂ in
theorem loop_le {test₁ test₂ : Store → Res Bool} {body₁ body₂ : Store → Res (Flow × Store)}
    {step₁ step₂ : Store → Res Store} (ht : ∀ σ, (test₁ σ).le (test₂ σ))
    (hb : ∀ σ, (body₁ σ).le (body₂ σ)) (hs : ∀ σ, (step₁ σ).le (step₂ σ)) :
    ∀ n σ, (loop test₁ body₁ step₁ n σ).le (loop test₂ body₂ step₂ n σ)
  | 0, _ => by simp only [loop]; mono
  | n + 1, σ => by
    have := loop_le ht hb hs n
    simp only [loop]; mono

omit c₁ c₂ in
theorem doLoop_le {body₁ body₂ : Store → Res (Flow × Store)} {test₁ test₂ : Store → Res Bool}
    (hb : ∀ σ, (body₁ σ).le (body₂ σ)) (ht : ∀ σ, (test₁ σ).le (test₂ σ)) :
    ∀ n σ, (doLoop body₁ test₁ n σ).le (doLoop body₂ test₂ n σ)
  | 0, _ => by simp only [doLoop]; mono
  | n + 1, σ => by
    have := doLoop_le hb ht n
    simp only [doLoop]; mono

omit c₁ c₂ in
theorem inBlock_le {r s : Res (Flow × Store)} (h : r.le s) : (inBlock σ r).le (inBlock σ s) := by
  simp only [inBlock]; mono

theorem cond_le (hc : c₁.le c₂) (c : E) (σ : Store) :
    (cond .iso c₁ c σ).le (cond .wrapv c₂ c σ) := by
  have := E.eval_le hc σ c
  simp only [cond]; mono

theorem Arg.eval_le (hc : c₁.le c₂) (σ : Store) (a : Arg) :
    (Arg.eval .iso c₁ σ a).le (Arg.eval .wrapv c₂ σ a) := by
  cases a <;> simp only [Arg.eval] <;> first | exact E.eval_le hc σ _ | mono

omit c₁ c₂ in
theorem mapM_le {f g : α → Res β} (h : ∀ a, (f a).le (g a)) :
    ∀ l : List α, (l.mapM f).le (l.mapM g)
  | [] => by simp only [List.mapM_nil]; mono
  | a :: l => by
    have := h a
    have := mapM_le h l
    simp only [List.mapM_cons]; mono

mutual

/-- A statement ISO C defines does the same with `-fwrapv`. -/
theorem S.exec_le (hc : c₁.le c₂) (fuel : Nat) :
    ∀ s σ, (S.exec .iso c₁ fuel s σ).le (S.exec .wrapv c₂ fuel s σ)
  | .skip, _ | .set .., _ | .declStr .., _ | .brk, _ | .cont, _ | .ret none, _ => by
    simp only [S.exec]; mono
  | .ret (some e), σ | .decl _ _ _ e, σ | .assign _ e, σ => by
    have := E.eval_le hc σ e
    simp only [S.exec]; mono
  | .declArr _ _ _ _ es, σ => by
    have := E.evalList_le hc σ es
    simp only [S.exec]; mono
  | .store _ _ _ i e, σ => by
    have := E.eval_le hc σ i
    have := E.eval_le hc σ e
    simp only [S.exec]; mono
  | .call _ f args, σ => by
    have := mapM_le (Arg.eval_le hc σ) args
    have := hc f
    simp only [S.exec]; mono
  | .seq a b, σ => by
    have := S.exec_le hc fuel a σ
    have := S.exec_le hc fuel b
    simp only [S.exec]; mono
  | .ite c a b, σ => by
    have := cond_le hc c σ
    have := inBlock_le (σ := σ) (S.exec_le hc fuel a σ)
    have := inBlock_le (σ := σ) (S.exec_le hc fuel b σ)
    simp only [S.exec]; mono
  | .while c body, σ => by
    simp only [S.exec]
    exact loop_le (cond_le hc c) (fun σ => inBlock_le (S.exec_le hc fuel body σ))
      (fun σ => Res.le_refl _) fuel σ
  | .doWhile body c, σ => by
    simp only [S.exec]
    exact doLoop_le (fun σ => inBlock_le (S.exec_le hc fuel body σ)) (cond_le hc c) fuel σ
  | .for init c steps body, σ => by
    have := S.exec_le hc fuel init σ
    have := loop_le (cond_le hc c) (fun σ => inBlock_le (σ := σ) (S.exec_le hc fuel body σ))
      (S.execSteps_le hc fuel steps) fuel
    simp only [S.exec]
    apply inBlock_le; mono
  | .switch e cases none, σ => by
    have := E.eval_le hc σ e
    have := fun v => S.execCases_le hc fuel v cases σ
    simp only [S.exec]; mono
  | .switch e cases (some b), σ => by
    have := E.eval_le hc σ e
    have := fun v => S.execCases_le hc fuel v cases σ
    have := S.exec_le hc fuel b σ
    simp only [S.exec]; mono
termination_by s => sizeOf s

theorem S.execSteps_le (hc : c₁.le c₂) (fuel : Nat) :
    ∀ ss σ, (S.execSteps .iso c₁ fuel ss σ).le (S.execSteps .wrapv c₂ fuel ss σ)
  | [], _ => by simp only [S.execSteps]; mono
  | s :: ss, σ => by
    have := S.exec_le hc fuel s σ
    have := S.execSteps_le hc fuel ss
    simp only [S.execSteps]; mono
termination_by ss => sizeOf ss

theorem S.execCases_le (hc : c₁.le c₂) (fuel : Nat) (v : Int) :
    ∀ cs σ, (S.execCases .iso c₁ fuel v cs σ).le (S.execCases .wrapv c₂ fuel v cs σ)
  | [], _ => by simp only [S.execCases]; mono
  | (ls, b) :: rest, σ => by
    have := E.evalList_le hc σ ls
    have := S.exec_le hc fuel b σ
    have := S.execCases_le hc fuel v rest σ
    simp only [S.execCases]; mono
termination_by cs => sizeOf cs

end

theorem Fn.run_le (hc : c₁.le c₂) (fuel : Nat) (f : Fn) (args : List Int) (g : Globals) :
    (Fn.run .iso c₁ fuel f args g).le (Fn.run .wrapv c₂ fuel f args g) := by
  have := S.exec_le hc fuel f.body
  simp only [Fn.run]; mono

/-- A run of `f` that ISO C defines does the same with `-fwrapv`, whatever its callees do. -/
theorem Fn.run_iso_le (calls : Calls) (fuel : Nat) (f : Fn) (args : List Int) (g : Globals) :
    (Fn.run .iso calls fuel f args g).le (Fn.run .wrapv calls fuel f args g) :=
  Fn.run_le (Calls.le_refl calls) fuel f args g

theorem Prog.calls_le (fns : List Fn) (ext : Calls) :
    ∀ n, (Prog.calls .iso fns ext n).le (Prog.calls .wrapv fns ext n)
  | 0 => fun _ _ _ => by simp only [Prog.calls]; mono
  | n + 1 => fun f args g => by
    simp only [Prog.calls]
    split
    · exact Fn.run_le (Prog.calls_le fns ext n) n _ args g
    · exact Res.le_refl _

/-- A call of a program that ISO C defines does the same with `-fwrapv`. -/
theorem Prog.call_le (p : Prog) (fuel : Nat) (f : String) (args : List Int) (g : Globals) :
    (p.call .iso fuel f args g).le (p.call .wrapv fuel f args g) :=
  Prog.calls_le p.fns _ (fuel + 1) f args g

end CStyle.CAst

end
