import Leanto.Backend.Values
import Leanto.Backend.Flow.BodyProof
import Leanto.Backend.Flow.Learn
import Leanto.Backend.Typed.Scope
/-!
# Expression state for typed backends

`State`: the variables of the proved tree and of a typed backend (Go, Rust) hold the same values,
and what a `Cx` says of the constructors of values is so. Parameterized by `StateSpec` for what
differs between languages: reserved names, and what a known-constructor fact names (`β`).
-/
namespace Leanto.Backend.Typed
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree
open Leanto.Backend.Flow (Body.Lang)

/-- What differs between typed backends in `State`: reserved names, what a narrowed
    constructor binds (`β`), and how those names live in `σ`. -/
structure StateSpec (V Path β : Type) [Held V Path] where
  reserved : W → List String
  Named : W → Ty → Data → Env V → String → J → β → Prop
  called : β → List String
  named_congr : ∀ {W t d σ σ' k w b}, (∀ y ∈ called b, σ'.lookup y = σ.lookup y) →
    Named W t d σ k w b → Named W t d σ' k w b

/-- Build the `Body.Side` for `Flow/Body` from a `StateSpec` and a `Body.Lang`. -/
def StateSpec.side {V Path β : Type} [Held V Path] (S : StateSpec V Path β)
    (W : W) (L : Body.Lang V) (cx : Cx β) : Body.Side V β where
  toLang := L
  Same := Same W
  cx := cx
  Of (c : Cx β) := c.w = W
  of h := (congrArg Cx.w h).trans
  Keep l := ∀ y ∈ S.reserved W, y ∈ l
  keep h k y hy := h y (k y hy)
  Named := S.Named W
  called := S.called
  named := S.named_congr

/-- The variables of the proved tree and of the target language hold the same values, and
    everything `c` records about constructors holds. -/
structure State {V Path β : Type} [Held V Path] (S : StateSpec V Path β)
    (W : W) (c : Cx β) (ρ : JEnv) (σ : Env V) : Prop where
  w : c.w = W
  ok : Held.ok (V := V) (P := Path) W = true
  free : ∀ l x, c.free l x ∉ l
  reserved : ∀ y ∈ S.reserved W, y ∈ c.taken
  unbound : ∀ {y}, y ∈ S.reserved W → σ.lookup y = none
  bound : ∀ x y t, c.vars.lookup x = some (y, t) → (σ.lookup y).isSome
  used : ∀ x y t, c.vars.lookup x = some (y, t) → y ∈ c.taken
  once : (ρ.map (·.1)).Nodup
  only : ∀ x ∈ ρ.map (·.1), c.has x = true
  apart : ∀ x x' y t t', c.vars.lookup x = some (y, t) → c.vars.lookup x' = some (y, t') → x = x'
  vars : ∀ x y t w, c.vars.lookup x = some (y, t) → c.unset.contains x = false → ρ.lookup x = some w →
    ∃ v, σ.lookup y = some v ∧ Same W t w v
  facts : ∀ p t k b, (p, t, k, b) ∈ c.facts → ∀ w (v : V) d, look ρ p = some w → W.data t = some d →
    Same W t w v → Is d k w
  named : ∀ p t k b, (p, t, k, some b) ∈ c.facts → ∀ w d, look ρ p = some w → W.data t = some d →
    S.Named W t d σ k w b
  still : ∀ p t k b, (p, t, k, some b) ∈ c.facts → ∀ y ∈ S.called b, y ∈ c.taken ∧ ∀ x t', c.vars.lookup x ≠ some (y, t')
  nots : ∀ p t k, (p, t, k) ∈ c.nots → ∀ w (v : V) d, look ρ p = some w → W.data t = some d →
    Same W t w v → ¬ Is d k w

section
variable {V Path β : Type} [Held V Path] {S : StateSpec V Path β}
variable [Verification.Lang] [JHost]
variable {W : W} {K : Calls} {c cx : Cx β} {ρ : JEnv} {σ σ' : Env V} {t : Ty} {d : Data} {e : JE} {w : J} {v : V}

omit [Verification.Lang] [JHost] in
theorem data_w (h : c.w = W) (t : Ty) : c.data t = W.data t := by
  rw [← h]; cases t <;> rfl

omit [Verification.Lang] [JHost] in
theorem State.data (hs : State S W c ρ σ) (t : Ty) : c.data t = W.data t := data_w hs.w t

omit [Verification.Lang] [JHost] in
/-- No option is the value itself. -/
theorem State.noOpt (hs : State S W c ρ σ) : ∀ t d, c.data t = some d → d.shape ≠ .opt := by
  intro t d hd; rw [hs.data] at hd; exact (W.fine (V := V) hs.ok hd).noOpt

omit [Verification.Lang] [JHost] in
theorem State.kinds (hs : State S W c ρ σ) : Kinds c.data (Backend.Tree.Typed V W) :=
  (funext hs.data : c.data = W.data) ▸ same_kinds hs.ok

omit [Verification.Lang] [JHost] in
theorem State.knows (hs : State S W c ρ σ) : Knows (Backend.Tree.Typed V W) c ρ where
  facts := fun p t k b hm w d hw hd ⟨v, hv⟩ => hs.facts p t k b hm w v d hw (by rwa [hs.data] at hd) hv
  nots := fun p t k hm w d hw hd ⟨v, hv⟩ => hs.nots p t k hm w v d hw (by rwa [hs.data] at hd) hv

/-- What is known of a value's constructor is so. -/
theorem State.known_ok (hs : State S W c ρ σ) (hd : W.data t = some d) (ht : tagged d) (h : Same W t w v)
    (he : DEv K ρ e w) {k b} (hk : c.known t d e = some (k, b)) : Is d k w :=
  hs.knows.known hs.kinds (by rwa [hs.data]) ht ⟨v, h⟩ he hk

/-- What a constructor test says of the tested expression. -/
theorem State.tests_ok (hs : State S W c ρ σ) {e0 s b} (h : Tests K c ρ e0 s b) :
    ∃ w, DEv K ρ e0 w ∧ ∀ t (v : V) d, W.data t = some d → Same W t w v →
      (∀ t', ty c e0 = some t' → t' = t) → tagged d ∧ (b = true ↔ Is d s w) := by
  obtain ⟨w, h1, h2⟩ := hs.kinds.tests h
  exact ⟨w, h1, fun t v d hd hv ht => h2 t d (by rwa [hs.data]) ⟨v, hv⟩ ht fun h => absurd h (hs.noOpt t d (by rwa [hs.data]))⟩

/-- What a known-constructor fact names holds of the value. -/
theorem State.named_ok (hs : State S W c ρ σ) (hd : W.data t = some d) (he : DEv K ρ e w) {k b}
    (hk : c.known t d e = some (k, some b)) : S.Named W t d σ k w b := by
  simp only [Cx.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
  obtain ⟨p, hp, hk⟩ := hk
  have hl := (key_look he hp).2
  split at hk
  · rename_i f hf
    have hm := List.mem_of_find?_eq_some hf
    have e' := List.find?_some hf
    obtain ⟨q, t', k', b'⟩ := f
    cases hk
    simp at e'; obtain ⟨rfl, rfl⟩ := e'
    exact hs.named _ _ _ _ hm _ _ hl hd
  · split at hk <;> cases hk

theorem State.learn'_ok (hs : State S W c ρ σ) {e b} (h : Means K c ρ e (.bool b)) : State S W (c.learn' b e) ρ σ := by
  have hk := hs.knows.learn' hs.kinds h
  exact { hs with
    facts := fun p t k ns hm w v d hw hd hv => hk.facts p t k ns hm w d hw ((hs.data t).trans hd) ⟨v, hv⟩
    named := fun p t k ns hm => hs.named _ _ _ _ (learn'_named hm)
    still := fun p t k ns hm => hs.still _ _ _ _ (learn'_named hm)
    nots := fun p t k hm w v d hw hd hv => hk.nots p t k hm w d hw ((hs.data t).trans hd) ⟨v, hv⟩ }

theorem State.learn_ok (hs : State S W c ρ σ) {e : JE} {b} (h : DEv K ρ e (.bool b)) : State S W (c.learn b e) ρ σ := by
  obtain ⟨a, a', a''⟩ := learn_rest (e := e) (c := c) (b := b)
  obtain ⟨f, _, g⟩ := Flow.learn_named (e := e) (c := c) (b := b)
  have hw : Cx.w (c.learn b e) = W := (congrArg Cx.w f).trans hs.w
  have hd : ∀ t, (c.learn b e).data t = W.data t := fun t => by rw [← hw]; cases t <;> rfl
  have hk := Flow.learn_knows hs.kinds hs.knows h
  exact { hs with
    w := hw
    free := by rw [show (c.learn b e).free = c.free from congrArg (a₁ := Flow.Cx.fixed (c.learn b e)) (a₂ := Flow.Cx.fixed c) (fun c : Cx β => c.free) f]; exact hs.free
    reserved := by rw [a']; exact hs.reserved
    bound := by rw [a]; exact hs.bound
    used := by rw [a, a']; exact hs.used
    only := by unfold Cx.has; rw [a, a'']; exact hs.only
    apart := by rw [a]; exact hs.apart
    vars := by rw [a, a'']; exact hs.vars
    facts := fun p t k y hm w v d hw hd' hv => hk.facts p t k y hm w d hw ((hd t).trans hd') ⟨v, hv⟩
    named := fun p t k y hm => hs.named _ _ _ _ (g _ _ _ _ hm)
    still := fun p t k y hm => by rw [a, a']; exact hs.still _ _ _ _ (g _ _ _ _ hm)
    nots := fun p t k hm w v d hw hd' hv => hk.nots p t k hm w d hw ((hd t).trans hd') ⟨v, hv⟩ }

omit [Verification.Lang] [JHost] in
/-- Looking up the same values keeps the state. -/
theorem State.congr (h : ∀ y, σ'.lookup y = σ.lookup y) (hs : State S W c ρ σ) : State S W c ρ σ' where
  w := hs.w
  ok := hs.ok
  free := hs.free
  reserved := hs.reserved
  unbound hy := (h _).trans (hs.unbound hy)
  bound x y t hx := (congrArg Option.isSome (h y)).trans (hs.bound x y t hx)
  used := hs.used
  once := hs.once
  only := hs.only
  apart := hs.apart
  vars x y t w hx hu hw := by rw [h y]; exact hs.vars x y t w hx hu hw
  facts := hs.facts
  named p t k b hm w d hw hd := S.named_congr (fun y _ => h y) (hs.named p t k b hm w d hw hd)
  still := hs.still
  nots := hs.nots

omit [Verification.Lang] [JHost] in
/-- More variables with names outside `c.taken` change nothing that is known. -/
theorem State.more (hs : State S W c ρ σ) (h : More c.taken σ σ') : State S W c ρ σ' where
  w := hs.w
  ok := hs.ok
  free := hs.free
  reserved := hs.reserved
  unbound hy := (h.lookup (hs.reserved _ hy)).trans (hs.unbound hy)
  bound x y t hx := by rw [h.lookup (hs.used _ _ _ hx)]; exact hs.bound x y t hx
  used := hs.used
  once := hs.once
  only := hs.only
  apart := hs.apart
  vars x y t w hx hu hw := by rw [h.lookup (hs.used _ _ _ hx)]; exact hs.vars x y t w hx hu hw
  facts := hs.facts
  named p t k b hm w d hw hd :=
    S.named_congr (fun y hy => h.lookup (hs.still p t k b hm y hy).1) (hs.named p t k b hm w d hw hd)
  still := hs.still
  nots := hs.nots

omit [Verification.Lang] [JHost] in
/-- Convert `Flow/Body`'s state into `Typed.State`. -/
theorem State.ofBody {L : Body.Lang V} (hR : L.R = (· ∈ S.reserved W))
    (hW : Held.ok (V := V) (P := Path) W = true ∧ cx.w = W)
    (h : Body.State (S.side W L cx) c ρ σ) : State S W c ρ σ where
  w := h.w
  ok := hW.1
  free l x := (h.free l x).1
  reserved := h.keeps
  unbound hy := h.reserved _ (by show L.R _; rw [hR]; exact hy)
  bound := h.bound
  used := h.used
  once := h.once
  only := h.only
  apart := h.apart
  vars := h.vars
  facts p t k b m w v d a e := h.facts p t k b m w v d a ((data_w hW.2 t).trans e)
  named p t k b m w d a e := h.named p t k b m w d a ((data_w hW.2 t).trans e)
  still := h.still
  nots p t k m w v d a e := h.nots p t k m w v d a ((data_w hW.2 t).trans e)

omit [Verification.Lang] [JHost] in
/-- Convert `Typed.State` back into `Flow/Body`'s state. -/
theorem State.toBody {L : Body.Lang V} (hR : L.R = (· ∈ S.reserved W))
    (hW : Held.ok (V := V) (P := Path) W = true ∧ cx.w = W)
    (hs : State S W c ρ σ) : Body.State (S.side W L cx) c ρ σ where
  w := hs.w
  free l x := ⟨hs.free l x, fun k h => hs.free l x (k _ (by change L.R _ at h; rwa [hR] at h))⟩
  keeps := hs.reserved
  reserved y hy := hs.unbound (by change L.R y at hy; rwa [hR] at hy)
  bound := hs.bound
  used := hs.used
  once := hs.once
  only := hs.only
  apart := hs.apart
  vars := hs.vars
  facts p t k b m w v d a e := hs.facts p t k b m w v d a ((data_w hW.2 t).symm.trans e)
  named p t k b m w d a e := hs.named p t k b m w d a ((data_w hW.2 t).symm.trans e)
  still := hs.still
  nots p t k m w v d a e := hs.nots p t k m w v d a ((data_w hW.2 t).symm.trans e)

end
end Leanto.Backend.Typed
