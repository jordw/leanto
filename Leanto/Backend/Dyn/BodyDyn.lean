import Leanto.Backend.Flow.Body
import Leanto.Backend.Dyn.ExprProof
import Leanto.Backend.Dyn.Stmts
/-!
# Python, Ruby and Java as a `Body.Lang`

A function's variables are in one place there: they hold at least what they would if every block had its own (`Has`).
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Backend.Flow (Body.Lang Body.Then)
open Check.Read hiding Lang
open Leanto.Verification Leanto.Backend.Tree Leanto.Backend.Dyn

variable [Hold] [Dy]

section
variable {M : Module} {σ : Env}
omit [Hold] in
theorem ss_one {s : S} {r} (h : Gives (stmt · M σ s) r) : Gives (stmts · M σ [s]) r := by
  cases r with
  | next => exact ss_cons h ss_nil
  | ret => exact ss_leave h nofun
  | cont => exact ss_leave h nofun
omit [Hold] in
/-- A test that names what it finds is no value. -/
theorem no_named {q v} (h : Evals M σ q v) : ∀ e ts y, q ≠ .isA e ts (some y) := by
  rintro e ts y rfl
  obtain ⟨n, h⟩ := h; have h := h (n + 1) (by omega); simp [eval] at h
end

/-- The variables `τ` of the language hold what `σ` says; `none`: a variable that has no value yet, of which nothing is said. -/
structure Has (R : String → Prop) (σ : Flow.Body.Env (Option Val)) (τ : Env) : Prop where
  vals : ∀ y v, σ.lookup y = some (some v) → τ.lookup y = some v
  clear : ∀ y, R y → τ.lookup y = none
/-- How code ends in the language, and as it is told. -/
inductive Like (R : String → Prop) : Ctl → Flow.Body.Ctl (Option Val) → Prop where
  | next {σ τ} : Has R σ τ → Like R (.next τ) (.val none σ)
  | ret {v} : Like R (.ret v) (.ret (some v))
  | cont {σ τ} : Has R σ τ → Like R (.cont τ) (.cont σ)

variable {R : String → Prop} {σ : Flow.Body.Env (Option Val)} {τ : Env} {y : String} {v : Val}
omit [Hold] [Dy] in
theorem Has.set (h : Has R σ τ) (hy : ¬ R y) {σ' : Flow.Body.Env (Option Val)} (h1 : σ'.lookup y = some (some v)) (h2 : ∀ z, z ≠ y → σ'.lookup z = σ.lookup z) : Has R σ' ((y, v) :: τ) where
  vals z w hz := by
    by_cases e : z = y
    · subst e; rw [h1] at hz; cases hz; exact look_cons_eq
    · rw [h2 z e] at hz; rw [look_cons_ne e]; exact h.vals z w hz
  clear z hz := by rw [look_cons_ne (by rintro rfl; exact hy hz)]; exact h.clear z hz
omit [Hold] [Dy] in
theorem set_look {z} {v : Option Val} : ∀ {σ : Flow.Body.Env (Option Val)}, (Flow.Body.set σ y v).lookup z = if z = y then (σ.lookup y).map (fun _ => v) else σ.lookup z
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
def body (R : String → Prop) (declares : Bool) (M : Module) : Body.Lang (Option Val) where
  toCode := code declares none
  R := R
  unit := none
  hole := none
  Ev σ x P := ∀ τ, Has R σ τ → ∃ v, Evals M τ x v ∧ P (some v)
  Runs σ ss Q := ∀ τ, Has R σ τ → ∃ r r', Gives (stmts · M τ ss) r ∧ Like R r r' ∧ Q r'
  Normal _ := True
  Free D _ := D = []
  FreeX D _ := D = []
  normal_empty := trivial
  normal_letE _ := trivial
  normal_letN _ := trivial
  normal_assign _ := trivial
  normal_seq _ _ := trivial
  normal_ret := trivial
  normal_cont := trivial
  normal_value := trivial
  normal_letB _ _ := trivial
  free_letE h := ⟨h, h⟩
  free_letN h := h
  free_assign h := ⟨h, h⟩
  free_ret h := h
  free_value h := h
  free_seq h := ⟨h, h⟩
  free_letB h := ⟨h, h⟩
  there h := by cases List.map_eq_nil_iff.1 h; exact id
  run_value := nofun
  run_letB := nofun
  run_mono i h τ ht := let ⟨r, r', a, b, c⟩ := h τ ht; ⟨r, r', a, b, i _ c⟩
  run_empty h _ ht := ⟨_, _, ss_nil, .next ht, h⟩
  run_letE _ hy hx h τ ht :=
    let ⟨_, hv, p⟩ := hx τ ht
    let ⟨r, r', a, b, c⟩ := h _ [] p rfl _ (ht.set hy look_cons_eq fun _ hz => look_cons_ne hz)
    ⟨r, r', ss_cons (st_set hv) a, b, c⟩
  run_letN := by
    intro σ _ y b Q _ hy h τ ht
    have old : ∀ z w, List.lookup z ((y, none) :: σ) = some (some w) → z ≠ y ∧ σ.lookup z = some (some w) := fun z w hz => by
      by_cases e : z = y
      · subst e; rw [look_cons_eq] at hz; cases hz
      · rw [look_cons_ne e] at hz; exact ⟨e, hz⟩
    dsimp only
    split
    · obtain ⟨r, r', a, b, c⟩ := h ((y, .unset) :: τ) ⟨fun z w hz => by obtain ⟨e, hz⟩ := old z w hz; rw [look_cons_ne e]; exact ht.vals z w hz,
        fun z hz => by rw [look_cons_ne (by rintro rfl; exact hy hz)]; exact ht.clear z hz⟩
      exact ⟨r, r', ss_cons st_none a, b, c⟩
    · exact h τ ⟨fun z w hz => ht.vals z w (old z w hz).2, ht.clear⟩
  run_assign := by
    intro σ y x P b Q _ hy hx hs h τ ht
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨v, hv, p⟩ := hx τ ht
    obtain ⟨r, r', a, b, c⟩ := h _ [] p rfl _ (ht.set hy (by show List.lookup _ (Flow.Body.set σ _ _) = _; rw [set_look, ite_eq_left rfl, hw]; rfl) fun z hz => by show List.lookup _ (Flow.Body.set σ _ _) = _; rw [set_look, ite_eq_right hz])
    exact ⟨r, r', ss_cons (st_set hv) a, b, c⟩
  run_ret hx h τ ht := let ⟨_, hv, p⟩ := hx τ ht; ⟨_, _, ss_one (st_ret hv), .ret, h _ p⟩
  run_cont h _ ht := ⟨_, _, ss_one st_cont, .cont ht, h⟩
  run_seq := by
    intro σ a b Q _ h τ ht
    obtain ⟨r, r', h1, h2, h3⟩ := h τ ht
    replace h3 := h3.here
    cases h2 with
    | next h2 =>
      rcases h3 with ⟨e, h3⟩ | ⟨_, h3⟩
      · subst e; exact ⟨_, _, by simp only [List.append_nil]; exact h1, .next h2, h3⟩
      · obtain ⟨r, r', g1, g2, g3⟩ := h3 _ h2; exact ⟨r, r', ss_append h1 g1, g2, g3⟩
    | ret => exact ⟨_, _, ss_append_leave h1 nofun, .ret, h3⟩
    | cont h2 => exact ⟨_, _, ss_append_leave h1 nofun, .cont h2, h3⟩
omit [Hold] in
/-- `a`, and then `b`, in the same scope. -/
theorem seq_runs {declares M} {a b : List S} {Q} (h : (body R declares M).Runs σ a (Body.Then (b = []) none ((body R declares M).Runs · b Q) Q)) : (body R declares M).Runs σ (a ++ b) Q := fun τ ht => by
  obtain ⟨r, r', h1, h2, h3⟩ := h τ ht
  cases h2 with
  | next h2 =>
    rcases h3 with ⟨e, h3⟩ | ⟨_, h3⟩
    · subst e; exact ⟨_, _, by simp only [List.append_nil]; exact h1, .next h2, h3⟩
    · obtain ⟨r, r', g1, g2, g3⟩ := h3 _ h2; exact ⟨r, r', ss_append h1 g1, g2, g3⟩
  | ret => exact ⟨_, _, ss_append_leave h1 nofun, .ret, h3⟩
  | cont h2 => exact ⟨_, _, ss_append_leave h1 nofun, .cont h2, h3⟩
end Leanto.Backend.Dyn.Tree
