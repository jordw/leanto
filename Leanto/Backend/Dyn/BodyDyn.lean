import Leanto.Backend.Flow.Body
import Leanto.Backend.Dyn.HowProof
/-!
# Python, Ruby and Java as a `Body.Lang`

A function's variables are in one place there: they hold at least what they would if every block had its own (`Has`).
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Backend.Flow (Body.Lang Body.Then)
open Check.Read hiding Lang
open Leanto.Verification Leanto.Backend.Tree Leanto.Backend.Dyn

variable [Hold] [Dy]

/-- The variables `τ` of the language hold what `σ` says; of one without a value, nothing is said. -/
structure Has (R : String → Prop) (σ τ : Env) : Prop where
  vals : ∀ y v, σ.lookup y = some v → v = .unset ∨ τ.lookup y = some v
  clear : ∀ y, R y → τ.lookup y = none
/-- How code ends in the language, and as it is told. -/
inductive Like (R : String → Prop) : Ctl → Flow.Body.Ctl Val → Prop where
  | next {σ τ} : Has R σ τ → Like R (.next τ) (.val .unset σ)
  | ret {v} : Like R (.ret v) (.ret v)
  | cont {σ τ} : Has R σ τ → Like R (.cont τ) (.cont σ)

variable {R : String → Prop} {σ τ : Env} {y : String} {v : Val}
omit [Hold] [Dy] in
theorem Has.set (h : Has R σ τ) (hy : ¬ R y) {σ' : Env} (h1 : σ'.lookup y = some v) (h2 : ∀ z, z ≠ y → σ'.lookup z = σ.lookup z) : Has R σ' ((y, v) :: τ) where
  vals z w hz := by
    by_cases e : z = y
    · subst e; rw [h1] at hz; cases hz; exact .inr look_cons_eq
    · rw [h2 z e] at hz; rw [look_cons_ne e]; exact h.vals z w hz
  clear z hz := by rw [look_cons_ne (by rintro rfl; exact hy hz)]; exact h.clear z hz
omit [Hold] [Dy] in
theorem set_look {z} : ∀ {σ : Env}, (Flow.Body.set σ y v).lookup z = if z = y then (σ.lookup y).map (fun _ => v) else σ.lookup z
  | [] => by simp [Flow.Body.set, List.lookup]
  | (x, w) :: σ => by
    unfold Flow.Body.set
    by_cases e : x = y
    · subst e; by_cases e' : z = x
      · subst e'; simp
      · simp [e', look_cons_ne]
    · rw [ite_eq_right e]
      by_cases e' : z = x
      · subst e'; simp [e]
      · rw [look_cons_ne e', look_cons_ne e', set_look, look_cons_ne (Ne.symm e)]

/-- `declares`: whether a variable that has no value yet is written. -/
def body (R : String → Prop) (declares : Bool) (M : Module) : Body.Lang Val where
  B := List S
  X := X
  R := R
  unit := .unset
  hole := .unset
  Ev σ x v := ∀ τ, Has R σ τ → Evals M τ x v
  Runs σ ss Q := ∀ τ, Has R σ τ → ∃ r r', Gives (stmts · M τ ss) r ∧ Like R r r' ∧ Q r'
  Normal _ := True
  empty := []
  letE y x b := .set y x :: b
  letN y b := if declares then .decl y "" none :: b else b
  assign y x b := .set y x :: b
  ret x := [.ret x]
  cont := [.cont]
  seq a b := a ++ b
  normal_empty := trivial
  normal_letE _ := trivial
  normal_letN _ := trivial
  normal_assign _ := trivial
  normal_seq _ _ := trivial
  run_empty h _ ht := ⟨_, _, ss_nil, .next ht, h⟩
  run_letE _ hy hx h τ ht :=
    let ⟨r, r', a, b, c⟩ := h _ (ht.set hy look_cons_eq fun _ hz => look_cons_ne hz)
    ⟨r, r', ss_cons (st_set (hx τ ht)) a, b, c⟩
  run_letN := by
    intro σ y b Q _ hy h τ ht
    split
    · obtain ⟨r, r', a, b, c⟩ := h _ (ht.set hy look_cons_eq fun _ hz => look_cons_ne hz)
      exact ⟨r, r', ss_cons st_none a, b, c⟩
    · refine h τ ⟨fun z w hz => ?_, ht.clear⟩
      by_cases e : z = y
      · subst e; rw [look_cons_eq] at hz; cases hz; exact .inl rfl
      · rw [look_cons_ne e] at hz; exact ht.vals z w hz
  run_assign := by
    intro σ y x v b Q _ hy hx hs h τ ht
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨r, r', a, b, c⟩ := h _ (ht.set hy (by rw [set_look, ite_eq_left rfl, hw]; rfl) fun z hz => by rw [set_look, ite_eq_right hz])
    exact ⟨r, r', ss_cons (st_set (hx τ ht)) a, b, c⟩
  run_ret hx h τ ht := ⟨_, _, ss_one (st_ret (hx τ ht)), .ret, h⟩
  run_cont h _ ht := ⟨_, _, ss_one st_cont, .cont ht, h⟩
  run_seq := by
    intro σ a b Q _ h τ ht
    obtain ⟨r, r', h1, h2, h3⟩ := h τ ht
    cases h2 with
    | next h2 =>
      by_cases e : b = []
      · subst e; exact ⟨_, _, by rw [List.append_nil]; exact h1, .next h2, h3.1 rfl⟩
      · obtain ⟨r, r', g1, g2, g3⟩ := h3.2 e _ h2; exact ⟨r, r', ss_append h1 g1, g2, g3⟩
    | ret => exact ⟨_, _, ss_append_leave h1 nofun, .ret, h3⟩
    | cont h2 => exact ⟨_, _, ss_append_leave h1 nofun, .cont h2, h3⟩
end Leanto.Backend.Dyn.Tree
