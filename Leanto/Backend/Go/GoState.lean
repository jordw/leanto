import Leanto.Backend.Go.GoData
import Leanto.Backend.Typed.State
/-!
# What is known where an expression is

`State`: the variables of the proved tree and of Go hold the same values, and what a `Cx` says of the constructors of values is so.
`Good`: what is written of an expression, and before its statement, gives what the expression gives.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open RuntimeGo
open Check.Code Model

attribute [local instance] goLang

/-- Go's `StateSpec`: reserved names and single-variable constructor narrowing. -/
@[reducible] def goStateSpec : Typed.StateSpec Val String String where
  reserved := W.reserved
  Named W t _ σ _ w y := ∃ v, σ.lookup y = some v ∧ Same W t w v
  called y := [y]
  named_congr h := fun ⟨v, a, b⟩ => ⟨v, (h _ (.head _)).trans a, b⟩

abbrev State (W : W) (c : Cx) (ρ : JEnv) (σ : Model.Env) : Prop := Typed.State goStateSpec W c ρ σ
abbrev More (l : List String) (σ σ' : Model.Env) : Prop := Typed.More l σ σ'
abbrev Typed (W : Tree.W) := Backend.Tree.Typed Val W

variable [JHost] {W : W} {K : Calls} {M : Module} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {d : Data} {e : JE} {w : J} {v : Val}

/-- What is known of a value's constructor is so. -/
theorem known_ok (hs : State W c ρ σ) (hd : W.data t = some d) (ht : tagged d) (h : Same W t w v) (he : DEv K ρ e w) {k y}
    (hk : c.known t d e = some (k, y)) : Is d k w := hs.known_ok hd ht h he hk
/-- The name of a value whose constructor is known holds it. -/
theorem named_ok (hs : State W c ρ σ) (hd : W.data t = some d) (he : DEv K ρ e w) {k y} (hk : c.known t d e = some (k, some y)) : ∃ v, σ.lookup y = some v ∧ Same W t w v :=
  hs.named_ok hd he hk
theorem learn_ok {e : JE} {b} (hs : State W c ρ σ) (h : DEv K ρ e (.bool b)) : State W (c.learn b e) ρ σ :=
  hs.learn_ok h

/-! ## What is written of an expression -/

/-- Statements that run to their end, from `σ` to `σ'`. -/
inductive Runs (M : Module) : Model.Env → List S → Model.Env → Prop where
  | nil {σ : Model.Env} : Runs M σ [] σ
  | cons {σ σ₁ σ₂ : Model.Env} {s ss} : Gives (stmt · M σ s) (.next σ₁) → Runs M σ₁ ss σ₂ → Runs M σ (s :: ss) σ₂
omit [JHost] in
theorem Runs.append {σ σ₁ σ₂ a b} (h : Runs M σ a σ₁) (h' : Runs M σ₁ b σ₂) : Runs M σ (a ++ b) σ₂ := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h (ih h')
omit [JHost] in
theorem stmts_cons {σ σ₁ s ss r} (h : Gives (stmt · M σ s) (.next σ₁)) (h' : Gives (stmts · M σ₁ ss) r) : Gives (stmts · M σ (s :: ss)) r := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  refine ⟨max n m + 1, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have h := h i (by omega); have h' := h' i (by omega); dsimp only at h h' ⊢
  rw [stmts, h]; exact h'
omit [JHost] in
theorem Runs.gives {σ σ₁ a b r} (h : Runs M σ a σ₁) (h' : Gives (stmts · M σ₁ b) r) : Gives (stmts · M σ (a ++ b)) r := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact stmts_cons h (ih h')

/-- The statements that came between `s` and `s'` lead from `σ` to `σ'`, which has the variables that they declare too. -/
structure Step (M : Module) (s s' : Out) (σ σ' : Model.Env) : Prop where
  taken : ∀ y ∈ s.taken, y ∈ s'.taken
  runs : ∃ new, s'.before = s.before ++ new ∧ Runs M σ new σ'
  more : More s.taken σ σ'
/-- `x` gives `v` in `σ`, whatever variables come after `s`. -/
def Has (M : Module) (s : Out) (σ : Model.Env) (x : X) (v : Val) : Prop := ∀ σ', More s.taken σ σ' → Evals M σ' x v
def HasL (M : Module) (s : Out) (σ : Model.Env) (xs : List X) (vs : List Val) : Prop := ∀ σ', More s.taken σ σ' → EvalsL M σ' xs vs

section
omit [JHost]
variable {s s₁ s₂ : Out} {σ₁ σ₂ : Model.Env} {x : X} {xs : List X} {vs : List Val}
theorem Step.refl (s : Out) (σ : Model.Env) : Step M s s σ σ := ⟨fun _ h => h, ⟨[], by simp, .nil⟩, .refl σ⟩
theorem Step.trans (h : Step M s s₁ σ σ₁) (h' : Step M s₁ s₂ σ₁ σ₂) : Step M s s₂ σ σ₂ := by
  obtain ⟨a, ea, ha⟩ := h.runs; obtain ⟨b, eb, hb⟩ := h'.runs
  exact ⟨fun y hy => h'.taken y (h.taken y hy), ⟨a ++ b, by rw [eb, ea, List.append_assoc], ha.append hb⟩, h.more.trans h'.more h.taken⟩
theorem Has.now (h : Has M s σ x v) : Evals M σ x v := h _ (.refl σ)
theorem Has.step (h : Has M s σ x v) (hs : Step M s s₁ σ σ₁) : Has M s₁ σ₁ x v := fun _ hm => h _ (hs.more.trans hm hs.taken)
theorem HasL.step (h : HasL M s σ xs vs) (hs : Step M s s₁ σ σ₁) : HasL M s₁ σ₁ xs vs := fun _ hm => h _ (hs.more.trans hm hs.taken)
theorem HasL.nil : HasL M s σ [] [] := fun _ _ => evl_nil
theorem HasL.cons (h : Has M s σ x v) (h' : HasL M s σ xs vs) : HasL M s σ (x :: xs) (v :: vs) := fun _ hm => evl_cons (h _ hm) (h' _ hm)
end

/-- What `p` writes gives a value for which `Q` holds, after the statements that it needs. -/
def Gets (M : Module) (p : G X) (s : Out) (σ : Model.Env) (Q : Val → Prop) : Prop :=
  ∀ x s', p s = some (x, s') → ∃ σ' v, Step M s s' σ σ' ∧ Has M s' σ' x v ∧ Q v
def GetsL (M : Module) (p : G (List X)) (s : Out) (σ : Model.Env) (Q : List Val → Prop) : Prop :=
  ∀ xs s', p s = some (xs, s') → ∃ σ' vs, Step M s s' σ σ' ∧ HasL M s' σ' xs vs ∧ Q vs
/-- What `r` writes of an expression gives, wherever the expression gives a value, the same value. -/
def Good (W : Tree.W) (K : Calls) (M : Module) (r : Rec) : Prop :=
  ∀ c sure t e s ρ σ w, State W c ρ σ → (∀ y ∈ c.taken, y ∈ s.taken) → DEv K ρ e w → Gets M (r c sure t e) s σ (Same W t w)
/-- What isn't worked out for certain needs nothing before it. -/
def Quiet {α} (p : G α) : Prop := ∀ s x s', p s = some (x, s') → s' = s

/-! ## The steps of `G` -/

section
variable {α β : Type} {s s' : Out}
omit [JHost] in
theorem bind_eq {p : G α} {q : α → G β} {y} : (p >>= q) s = some (y, s') ↔ ∃ x s₁, p s = some (x, s₁) ∧ q x s₁ = some (y, s') := by
  show Option.bind (p s) (fun a => q a.1 a.2) = _ ↔ _
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨a, s₁⟩, h, h'⟩; exact ⟨a, s₁, h, h'⟩
  · rintro ⟨a, s₁, h, h'⟩; exact ⟨(a, s₁), h, h'⟩
omit [JHost] in
theorem pure_eq {x y : α} : (pure x : G α) s = some (y, s') ↔ y = x ∧ s' = s := by
  show some (x, s) = some (y, s') ↔ _
  simp only [Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
omit [JHost] in
theorem of_eq {o : Option α} {y : α} : of o s = some (y, s') ↔ o = some y ∧ s' = s := by
  cases o with
  | none => simp [of]
  | some a =>
    simp only [of, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
omit [JHost] in
theorem none_eq {y : α} : (G.none : G α) s = some (y, s') ↔ False := by simp [G.none]

omit [JHost] in
theorem Quiet.pure (x : α) : Quiet (Pure.pure x : G α) := fun _ _ _ h => (pure_eq.1 h).2
omit [JHost] in
theorem Quiet.of (o : Option α) : Quiet (Tree.of o) := fun _ _ _ h => (of_eq.1 h).2
omit [JHost] in
theorem Quiet.none : Quiet (G.none : G α) := fun _ _ _ h => (none_eq.1 h).elim
omit [JHost] in
theorem Quiet.bind {p : G α} {q : α → G β} (h : Quiet p) (h' : ∀ x, Quiet (q x)) : Quiet (p >>= q) := fun s y s' e => by
  obtain ⟨x, s₁, h1, h2⟩ := bind_eq.1 e
  rw [h' x _ _ _ h2, h _ _ _ h1]
end

/-! ## Expressions, one after another -/

omit [JHost] in
theorem Gets.pure {s x v} {Q : Val → Prop} (h : Has M s σ x v) (hq : Q v) : Gets M (Pure.pure x) s σ Q := by
  intro x' s' e; obtain ⟨rfl, rfl⟩ := pure_eq.1 e; exact ⟨σ, v, .refl _ _, h, hq⟩
omit [JHost] in
theorem Gets.bind {p : G X} {q : X → G X} {s} {P Q : Val → Prop} (h : Gets M p s σ P)
    (h' : ∀ x v s₁ σ₁, Step M s s₁ σ σ₁ → Has M s₁ σ₁ x v → P v → Gets M (q x) s₁ σ₁ Q) : Gets M (p >>= q) s σ Q := by
  intro y s' e
  obtain ⟨x, s₁, h1, h2⟩ := bind_eq.1 e
  obtain ⟨σ₁, v, a, b, d⟩ := h _ _ h1
  obtain ⟨σ₂, u, a', b', d'⟩ := h' x v s₁ σ₁ a b d _ _ h2
  exact ⟨σ₂, u, a.trans a', b', d'⟩
omit [JHost] in
theorem GetsL.bind {p : G (List X)} {q : List X → G X} {s} {P : List Val → Prop} {Q : Val → Prop} (h : GetsL M p s σ P)
    (h' : ∀ xs vs s₁ σ₁, Step M s s₁ σ σ₁ → HasL M s₁ σ₁ xs vs → P vs → Gets M (q xs) s₁ σ₁ Q) : Gets M (p >>= q) s σ Q := by
  intro y s' e
  obtain ⟨x, s₁, h1, h2⟩ := bind_eq.1 e
  obtain ⟨σ₁, v, a, b, d⟩ := h _ _ h1
  obtain ⟨σ₂, u, a', b', d'⟩ := h' x v s₁ σ₁ a b d _ _ h2
  exact ⟨σ₂, u, a.trans a', b', d'⟩
omit [JHost] in
theorem Gets.of {α} {o : Option α} {q : α → G X} {s} {Q : Val → Prop} (h : ∀ a, o = some a → Gets M (q a) s σ Q) : Gets M (Tree.of o >>= q) s σ Q := by
  intro y s' e
  obtain ⟨x, s₁, h1, h2⟩ := bind_eq.1 e
  obtain ⟨h3, rfl⟩ := of_eq.1 h1
  exact h x h3 _ _ h2
omit [JHost] in
theorem Gets.none {s} {Q : Val → Prop} : Gets M G.none s σ Q := fun _ _ e => (none_eq.1 e).elim
omit [JHost] in
theorem Gets.imp {p s} {P Q : Val → Prop} (h : Gets M p s σ P) (hi : ∀ v, P v → Q v) : Gets M p s σ Q := fun x s' e => by
  obtain ⟨σ', v, a, b, d⟩ := h x s' e; exact ⟨σ', v, a, b, hi v d⟩

variable {r : Rec} {s : Out}
omit [JHost] in
/-- Where a step has been, all that `Good` asks still holds. -/
theorem State.step {s₁ σ₁} (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (h : Step M s s₁ σ σ₁) :
    State W c ρ σ₁ ∧ ∀ y ∈ c.taken, y ∈ s₁.taken := ⟨hs.more (h.more.less hl), fun y hy => h.taken y (hl y hy)⟩
theorem all_does (hr : Good W K M r) {sure} : ∀ {ts es ws s σ}, State W c ρ σ → (∀ y ∈ c.taken, y ∈ s.taken) → DEvs K ρ es ws →
    GetsL M (all (r c sure) ts es) s σ (SameL W ts ws)
  | [], [], ws, s, σ, _, _, hd => by
    intro x s' e; obtain ⟨rfl, rfl⟩ := pure_eq.1 e; cases hd; exact ⟨σ, [], .refl _ _, .nil, .nil⟩
  | t :: ts, e :: es, _, s, σ, hs, hl, .cons h1 h2 => by
    intro y s' e'
    rw [all] at e'
    obtain ⟨x, s₁, e1, e'⟩ := bind_eq.1 e'
    obtain ⟨xs, s₂, e2, e'⟩ := bind_eq.1 e'
    obtain ⟨rfl, rfl⟩ := pure_eq.1 e'
    obtain ⟨σ₁, v, a, b, d⟩ := hr _ _ _ _ _ _ _ _ hs hl h1 _ _ e1
    obtain ⟨hs₁, hl₁⟩ := hs.step hl a
    obtain ⟨σ₂, vs, a', b', d'⟩ := all_does hr hs₁ hl₁ h2 _ _ e2
    exact ⟨σ₂, v :: vs, a.trans a', .cons (b.step a') b', .cons d d'⟩
  | [], _ :: _, _, _, _, _, _, _ => fun _ _ e => (none_eq.1 e).elim
  | _ :: _, [], _, _, _, _, _, _ => fun _ _ e => (none_eq.1 e).elim

end Leanto.Backend.Go.Tree
