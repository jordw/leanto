import Leanto.Backend.Typed.File
import Leanto.Verification.LangOps
/-!
# Effect-polymorphic expression builder and evaluation combinators for typed backends

Go translates expressions in `StateT Out Option X` (hoisting statements before an expression
when needed for struct-copy updates), while Rust translates in plain `Option RE`.
`Eff` abstracts the computable builder with zero overhead in kernel reduction (`fnAgrees`),
and `Sem` abstracts the evaluation proofs (`Gets`, `Has`, `Step`) so `Typed/Ops` and
`Typed/Expr` prove expression and operation lowering once for both languages.
-/
namespace Leanto.Backend.Typed
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree

/-- A computable builder monad (plain structure, no typeclass search in kernel reduction). -/
structure Eff where
  M : Type → Type
  pure : {α : Type} → α → M α
  fail : {α : Type} → M α
  bind : {α β : Type} → M α → (α → M β) → M β
  ofOpt : {α : Type} → Option α → M α

/-- The plain `Option` builder (used by Rust). -/
@[reducible] def Eff.opt : Eff where
  M := Option
  pure := some
  fail := none
  bind := Option.bind
  ofOpt := id

/-- Translate a list of expressions at their types. -/
def Eff.all (E : Eff) {X : Type} (r : Ty → JE → E.M X) : List Ty → List JE → E.M (List X)
  | [], [] => E.pure []
  | t :: ts, e :: es => E.bind (r t e) fun x => E.bind (E.all r ts es) fun xs => E.pure (x :: xs)
  | _, _ => E.fail

/-- Proof-level evaluation semantics for an effectful builder `E` targeting AST `X`. -/
structure Sem (E : Eff) {V P β : Type} [Held V P] (T : ModSpec V P β) (X : Type) where
  Ctx : Type
  Ok : Cx β → Ctx → Prop
  Gets : T.Mod → E.M X → Ctx → Env V → (V → Prop) → Prop
  GetsL : T.Mod → E.M (List X) → Ctx → Env V → (List V → Prop) → Prop
  Has : T.Mod → Ctx → Env V → X → V → Prop
  HasL : T.Mod → Ctx → Env V → List X → List V → Prop
  Step : T.Mod → Ctx → Ctx → Env V → Env V → Prop
  gets_pure : ∀ {M s σ x v Q}, Has M s σ x v → Q v → Gets M (E.pure x) s σ Q
  gets_fail : ∀ {M s σ Q}, Gets M E.fail s σ Q
  gets_ofOpt : ∀ {α M s σ Q} {o : Option α} {q : α → E.M X},
    (∀ a, o = some a → Gets M (q a) s σ Q) → Gets M (E.bind (E.ofOpt o) q) s σ Q
  gets_imp : ∀ {M m s σ P Q}, Gets M m s σ P → (∀ v, P v → Q v) → Gets M m s σ Q
  gets_bind : ∀ {M p q s σ P Q}, Gets M p s σ P →
    (∀ x v s₁ σ₁, Step M s s₁ σ σ₁ → Has M s₁ σ₁ x v → P v → Gets M (q x) s₁ σ₁ Q) →
    Gets M (E.bind p q) s σ Q
  getsL_bind : ∀ {M p q s σ P Q}, GetsL M p s σ P →
    (∀ xs vs s₁ σ₁, Step M s s₁ σ σ₁ → HasL M s₁ σ₁ xs vs → P vs → Gets M (q xs) s₁ σ₁ Q) →
    Gets M (E.bind p q) s σ Q
  getsL_nil : ∀ {M s σ}, GetsL M (E.pure []) s σ (· = [])
  getsL_fail : ∀ {M s σ Q}, GetsL M E.fail s σ Q
  getsL_cons : ∀ {M p ps s σ P Ps}, Gets M p s σ P →
    (∀ x v s₁ σ₁, Step M s s₁ σ σ₁ → Has M s₁ σ₁ x v → P v → GetsL M ps s₁ σ₁ Ps) →
    GetsL M (E.bind p fun x => E.bind ps fun xs => E.pure (x :: xs)) s σ
      (fun vs => ∃ v vs', vs = v :: vs' ∧ P v ∧ Ps vs')
  getsL_imp : ∀ {M m s σ P Q}, GetsL M m s σ P → (∀ vs, P vs → Q vs) → GetsL M m s σ Q
  step_state : ∀ {W c ρ M s s₁ σ σ₁}, State T.state W c ρ σ → Ok c s → Step M s s₁ σ σ₁ →
    State T.state W c ρ σ₁ ∧ Ok c s₁
  has_step : ∀ {M s s₁ σ σ₁ x v}, Has M s σ x v → Step M s s₁ σ σ₁ → Has M s₁ σ₁ x v
  hasL_nil : ∀ {M s σ}, HasL M s σ [] []
  hasL_cons : ∀ {M s σ x v xs vs}, Has M s σ x v → HasL M s σ xs vs → HasL M s σ (x :: xs) (v :: vs)

/-! ## Shared `DEv` and type helper lemmas -/

section
variable [Verification.Lang] [JHost] {K : Calls} {ρ : JEnv} {w : J}

theorem prim_inv {o es} (h : DEv K ρ (.prim o es) w) : ∃ ws, DEvs K ρ es ws ∧ Lang.op o ws = some w := by
  cases h with | prim h ho => exact ⟨_, h, ho⟩

theorem des1 {a ws} (h : DEvs K ρ [a] ws) : ∃ j, ws = [j] ∧ DEv K ρ a j := by
  cases h with | cons h1 h => cases h; exact ⟨_, rfl, h1⟩

theorem des2 {a b ws} (h : DEvs K ρ [a, b] ws) : ∃ j j', ws = [j, j'] ∧ DEv K ρ a j ∧ DEv K ρ b j' := by
  cases h with | cons h1 h => obtain ⟨_, rfl, h2⟩ := des1 h; exact ⟨_, _, rfl, h1, h2⟩

theorem des3 {a b d ws} (h : DEvs K ρ [a, b, d] ws) :
    ∃ j j' j2, ws = [j, j', j2] ∧ DEv K ρ a j ∧ DEv K ρ b j' ∧ DEv K ρ d j2 := by
  cases h with | cons h1 h => obtain ⟨_, _, rfl, h2, h3⟩ := des2 h; exact ⟨_, _, _, rfl, h1, h2, h3⟩

omit [Verification.Lang] [JHost] in
theorem mod_lt' {a k : Nat} : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)

omit [Verification.Lang] [JHost] in
theorem small_width {k n : Nat} (hk : ToJS.width k = true) (h : n < k) : n < 2 ^ 64 ∧ n < 2 ^ k := by
  rcases width_is hk with rfl | rfl | rfl | rfl <;> omega

omit [Verification.Lang] [JHost] in
theorem arr_type {a u} (h : arrOf a = some u) : a = .arr u := by
  unfold arrOf at h; split at h <;> cases h; rfl

omit [Verification.Lang] [JHost] in
theorem arr_of_some {t} (h : (arrOf t).isSome = true) : ∃ u, t = .arr u := by
  obtain ⟨u, h⟩ := Option.isSome_iff_exists.1 h; exact ⟨u, arr_type h⟩

theorem lit_num [L : LangOps] (hu : ∀ w n, Lang.u w n = .num n) (hi : ∀ w i, Lang.op (.uOfNat w) [Lang.int i] = none)
    {k i nat} (hk : ToJS.width k = true) (h : DEv K ρ (.prim (.uOfNat k) [.big i nat]) w) :
    w = .num (i.toNat % 2 ^ k) := by
  obtain ⟨_, hd, ho⟩ := prim_inv h
  obtain ⟨_, rfl, h1⟩ := des1 hd
  cases h1; cases nat
  · simp only [Bool.false_eq_true, ite_false] at ho; rw [hi] at ho; cases ho
  · simp only [ite_true] at ho; rw [L.uOfNat hk, hu] at ho; cases ho; rfl

end

/-! ## Evaluation combinators over `Sem` -/

section
variable {E : Eff} {V P β X : Type} [Held V P] {T : ModSpec V P β} (Sm : Sem E T X)
variable [Verification.Lang] [JHost] {W : Tree.W} {K : Calls} {M : T.Mod} {c : Cx β} {ρ : JEnv}

/-- Soundness of a single-context expression translator `r : Ty → JE → E.M X` at context `c`. -/
def Sem.Good1 (W : Tree.W) (K : Calls) (M : T.Mod) (c : Cx β) (r : Ty → JE → E.M X) : Prop :=
  ∀ t e s ρ σ w, State T.state W c ρ σ → Sm.Ok c s → DEv K ρ e w → Sm.Gets M (r t e) s σ (Same W t w)

theorem Sem.one_does {r : Ty → JE → E.M X} (hr : Sm.Good1 W K M c r) {s σ}
    (hs : State T.state W c ρ σ) (hl : Sm.Ok c s) {t e w} (hw : DEv K ρ e w)
    {q : X → X} {Q : V → Prop}
    (hq : ∀ x v s₁ σ₁, State T.state W c ρ σ₁ → Sm.Ok c s₁ → Sm.Has M s₁ σ₁ x v → Same W t w v →
      ∃ z, Sm.Has M s₁ σ₁ (q x) z ∧ Q z) :
    Sm.Gets M (E.bind (r t e) fun x => E.pure (q x)) s σ Q :=
  Sm.gets_bind (hr t e s ρ σ w hs hl hw) fun x v s₁ σ₁ h1 hx sv =>
    let ⟨hs₁, hl₁⟩ := Sm.step_state hs hl h1
    let ⟨_, hz, hQ⟩ := hq x v s₁ σ₁ hs₁ hl₁ hx sv
    Sm.gets_pure hz hQ

theorem Sem.two_does {r : Ty → JE → E.M X} (hr : Sm.Good1 W K M c r) {s σ}
    (hs : State T.state W c ρ σ) (hl : Sm.Ok c s) {t1 t2 e1 e2 w1 w2}
    (h1 : DEv K ρ e1 w1) (h2 : DEv K ρ e2 w2)
    {q : X → X → X} {Q : V → Prop}
    (hq : ∀ x y v1 v2 s₂ σ₂, State T.state W c ρ σ₂ → Sm.Ok c s₂ →
      Sm.Has M s₂ σ₂ x v1 → Sm.Has M s₂ σ₂ y v2 → Same W t1 w1 v1 → Same W t2 w2 v2 →
      ∃ z, Sm.Has M s₂ σ₂ (q x y) z ∧ Q z) :
    Sm.Gets M (E.bind (r t1 e1) fun x => E.bind (r t2 e2) fun y => E.pure (q x y)) s σ Q :=
  Sm.gets_bind (hr t1 e1 s ρ σ w1 hs hl h1) fun x v1 s₁ σ₁ st1 hx sv1 =>
    let ⟨hs₁, hl₁⟩ := Sm.step_state hs hl st1
    Sm.gets_bind (hr t2 e2 s₁ ρ σ₁ w2 hs₁ hl₁ h2) fun y v2 s₂ σ₂ st2 hy sv2 =>
      let ⟨hs₂, hl₂⟩ := Sm.step_state hs₁ hl₁ st2
      let ⟨_, hz, hQ⟩ := hq x y v1 v2 s₂ σ₂ hs₂ hl₂ (Sm.has_step hx st2) hy sv1 sv2
      Sm.gets_pure hz hQ

theorem Sem.all_does {r : Ty → JE → E.M X} (hr : Sm.Good1 W K M c r) :
    ∀ {ts es ws s σ}, State T.state W c ρ σ → Sm.Ok c s → DEvs K ρ es ws →
      Sm.GetsL M (E.all r ts es) s σ (SameL W ts ws)
  | [], [], ws, s, σ, _, _, hd => by
    cases hd
    exact Sm.getsL_imp Sm.getsL_nil (fun _ h => h ▸ .nil)
  | t :: ts, e :: es, w :: ws, s, σ, hs, hl, .cons h1 h2 => by
    refine Sm.getsL_imp (Sm.getsL_cons (Ps := SameL W ts ws) (hr t e s ρ σ w hs hl h1) fun _ _ s₁ σ₁ st _ _ => ?_) ?_
    · obtain ⟨hs₁, hl₁⟩ := Sm.step_state hs hl st
      exact all_does hr hs₁ hl₁ h2
    · rintro _ ⟨v, vs', rfl, hv, hvs⟩; exact .cons hv hvs
  | [], _ :: _, _, _, _, _, _, _ => Sm.getsL_fail
  | _ :: _, [], _, _, _, _, _, _ => Sm.getsL_fail

end
end Leanto.Backend.Typed
