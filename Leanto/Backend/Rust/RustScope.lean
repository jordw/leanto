import Leanto.Backend.Rust.RustExprProof
import Leanto.Backend.Rust.RustSeq
/-!
# Variables while statements run

`Ghost`: the state of RustState.lean, where some names that a pattern could have given are missing, for nothing uses them.
`Since`: what statements have changed since a place before them. And what declaring, setting and leaving do to both.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Read Model
attribute [local instance] rustLang

section
variable {W : W} {c c' c0 : Cx} {ρ ρ' ρ0 ρ1 : JEnv} {σ σ' σ0 σ1 : Model.Env} {t : Ty} {w : J} {v : Val} {x y : String}

/-! ## The state, by what is looked up -/

theorem Named.congr {d k ns} (h : ∀ f y, ns.lookup f = some y → σ'.lookup y = σ.lookup y) (hn : Named W d σ k w ns) : Named W d σ' k w ns := by
  intro fs hl f y hy
  obtain ⟨u, j, v, a, b, e, g⟩ := hn fs hl f y hy
  exact ⟨u, j, v, a, b, by rw [h f y hy]; exact e, g⟩
theorem State.congr (h : ∀ y, σ'.lookup y = σ.lookup y) (hs : State W c ρ σ) : State W c ρ σ' := by
  refine { hs with reserved := ?_, bound := ?_, vars := ?_, named := ?_ }
  · intro y hy; rw [h]; exact hs.reserved y hy
  · intro x y t hx; rw [h]; exact hs.bound x y t hx
  · intro x y t w a b d; rw [h]; exact hs.vars x y t w a b d
  · intro p t k ns a w d b e; exact (hs.named p t k ns a w d b e).congr fun _ y _ => h y

/-- The state, but for the names of `γ`, which nothing uses. -/
structure Ghost (W : Tree.W) (c : Cx) (ρ : JEnv) (σ γ : Model.Env) : Prop where
  state : State W c ρ (γ ++ σ)
  clear : ∀ y ∈ names γ, y ∈ c.taken ∧ ∀ x t, c.vars.lookup x ≠ some (y, t)
variable {γ : Model.Env}
theorem Ghost.look (h : Ghost W c ρ σ γ) (hx : c.vars.lookup x = some (y, t)) : (γ ++ σ).lookup y = σ.lookup y :=
  look_app fun hy => (h.clear y hy).2 x t hx
theorem ghost_rel : Rel (names γ) (γ ++ σ) σ := by
  have hk : keep (names γ) γ = [] := by
    simp only [keep, List.filter_eq_nil_iff]; intro p hp
    simp only [Bool.not_eq_true', Bool.not_eq_false]; exact List.contains_iff_mem.2 (List.mem_map_of_mem hp)
  simp only [Rel, keep, List.filter_append] at hk ⊢; rw [hk]; rfl

/-- `x`, which wasn't declared in Rust, is now, as `y`; it has its value, or is unset. -/
theorem state_declare {τ : Model.Env} (hs : State W c ρ τ) (hx : c.vars.lookup x = none) (hl : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z)
    (hn : (ρ'.map (·.1)).Nodup) {U : List String} (hU : ∀ z, z ≠ x → c.unset.contains z = true → U.contains z = true)
    (hv : U.contains x = false → ∀ w, ρ'.lookup x = some w → Same W t w v) (hU' : ∀ z, z ≠ x → U.contains z = true → c.unset.contains z = true) :
    State W { (c.declare x t).1 with unset := U } ρ' (((c.declare x t).2, v) :: τ) := by
  have hy : c.free c.taken x ∉ c.taken := hs.free _ _
  have old : ∀ z ∈ c.taken, List.lookup z ((c.free c.taken x, v) :: τ) = τ.lookup z := fun z hz => look_cons_ne fun e => hy (e ▸ hz)
  have vs : ∀ x' p, List.lookup x' ((x, c.free c.taken x, t) :: c.vars) = some p → (x' = x ∧ p = (c.free c.taken x, t)) ∨ (x' ≠ x ∧ c.vars.lookup x' = some p) := by
    intro x' p h; by_cases e : x' = x
    · subst e; rw [look_cons_eq] at h; cases h; exact .inl ⟨rfl, rfl⟩
    · rw [look_cons_ne e] at h; exact .inr ⟨e, h⟩
  have root : ∀ {p : List String}, (p.getLast? != some x) = true → look ρ' p = look ρ p := fun h => look_root hl (by simpa using h)
  refine ⟨hs.w, hs.ok, hs.free, ?_, ?_, ?_, hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; have := hs.reserved z hz; exact ⟨.tail _ this.1, by show List.lookup z ((c.free c.taken x, v) :: τ) = none; rw [old z this.1]; exact this.2⟩
  · intro x' y t' h
    rcases vs _ _ h with ⟨_, e⟩ | ⟨_, h⟩
    · cases e; show (List.lookup _ ((c.free c.taken x, v) :: τ)).isSome; rw [look_cons_eq]; rfl
    · show (List.lookup y ((c.free c.taken x, v) :: τ)).isSome; rw [old y (hs.used _ _ _ h)]; exact hs.bound _ _ _ h
  · intro x' y t' h
    rcases vs _ _ h with ⟨_, e⟩ | ⟨_, h⟩
    · cases e; exact .head _
    · exact .tail _ (hs.used _ _ _ h)
  · intro z hz
    by_cases e : z = x
    · subst e; show ((List.lookup z ((z, _) :: c.vars)).isSome || _) = true; rw [look_cons_eq]; rfl
    · have h1 := hs.only z (in_vnames.2 (by rw [← hl z e]; exact in_vnames.1 hz))
      show ((List.lookup z ((x, _) :: c.vars)).isSome || U.contains z) = true
      rw [look_cons_ne e]; unfold Cx.has at h1
      rcases Bool.or_eq_true_iff.1 h1 with h | h
      · rw [h]; rfl
      · rw [hU z e h, Bool.or_true]
  · intro a b y s s' h h'
    rcases vs _ _ h with ⟨e1, e⟩ | ⟨_, h⟩ <;> rcases vs _ _ h' with ⟨e2, e'⟩ | ⟨_, h'⟩
    · rw [e1, e2]
    · cases e; exact absurd (hs.used _ _ _ h') hy
    · cases e'; exact absurd (hs.used _ _ _ h) hy
    · exact hs.apart _ _ _ _ _ h h'
  · intro x' y t' w h hu hw
    rcases vs _ _ h with ⟨rfl, e⟩ | ⟨e, h⟩
    · cases e; exact ⟨v, look_cons_eq, hv hu w hw⟩
    · obtain ⟨v', a, b⟩ := hs.vars x' y t' w h (by cases hc : c.unset.contains x' with | false => rfl | true => rw [hU _ e hc] at hu; cases hu) (by rw [← hl _ e]; exact hw)
      exact ⟨v', (old y (hs.used _ _ _ h)).trans a, b⟩
  · intro p t' k ns hm w v' d h1 h2 h3
    have hm := List.mem_filter.1 hm
    exact hs.facts p t' k ns hm.1 w v' d (by rw [← root hm.2]; exact h1) h2 h3
  · intro p t' k ns hm w d h1 h2
    have hm := List.mem_filter.1 hm
    exact (hs.named p t' k ns hm.1 w d (by rw [← root hm.2]; exact h1) h2).congr fun f y hy => old y (hs.still _ _ _ _ hm.1 f y (lookup_mem hy)).1
  · intro p t' k ns hm f y hy
    have hm := List.mem_filter.1 hm
    have := hs.still p t' k ns hm.1 f y hy
    refine ⟨.tail _ this.1, fun x' t2 h => ?_⟩
    rcases vs _ _ h with ⟨_, e⟩ | ⟨_, h⟩
    · cases e; exact absurd this.1 (hs.free _ _)
    · exact this.2 _ _ h
  · intro p t' k hm w v' d h1 h2 h3
    have hm := List.mem_filter.1 hm
    exact hs.nots p t' k hm.1 w v' d (by rw [← root hm.2]; exact h1) h2 h3

/-! ## What has changed since -/

/-- From `ρ0` and `σ0`, where `c0` was known, to `ρ` and `σ`: no variable but those of `S` has a new value. -/
structure Since (W : Tree.W) (S : List String) (c0 : Cx) (ρ0 : JEnv) (σ0 : Model.Env) (ρ : JEnv) (σ : Model.Env) : Prop where
  ext : ∃ E, ρ.map (·.1) = E ++ ρ0.map (·.1)
  once : (ρ.map (·.1)).Nodup
  same : ∀ x ∈ ρ0.map (·.1), x ∉ S → ρ.lookup x = ρ0.lookup x
  ext' : ∃ E, names σ = E ++ names σ0 ∧ ∀ y ∈ E, y ∉ c0.taken
  same' : ∀ y ∈ c0.taken, (∀ x ∈ S, ∀ t, c0.vars.lookup x ≠ some (y, t)) → σ.lookup y = σ0.lookup y
  vals : ∀ x y t w, c0.vars.lookup x = some (y, t) → c0.unset.contains x = false → ρ.lookup x = some w → ∃ v, σ.lookup y = some v ∧ Same W t w v
/-- `c` is `c0` with more. -/
structure Under (c0 c : Cx) : Prop where
  vars : ∀ x p, c0.vars.lookup x = some p → c.vars.lookup x = some p
  taken : ∀ y ∈ c0.taken, y ∈ c.taken
  unset : ∀ x, (c0.vars.lookup x).isSome → c.unset.contains x = true → c0.unset.contains x = true
  fresh : ∀ x y t, c.vars.lookup x = some (y, t) → c0.vars.lookup x = none → y ∉ c0.taken
variable {S S' : List String}

theorem Under.refl : Under c c := ⟨fun _ _ h => h, fun _ h => h, fun _ _ h => h, fun _ _ _ h h' => by rw [h] at h'; cases h'⟩
theorem Under.trans {c1 c2 c3 : Cx} (h : Under c1 c2) (h' : Under c2 c3) : Under c1 c3 := by
  refine ⟨fun x p a => h'.vars _ _ (h.vars _ _ a), fun y a => h'.taken _ (h.taken _ a), fun x a b => h.unset _ a (h'.unset _ ?_ b), fun x y t a b => ?_⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 a; rw [h.vars _ _ hp]; rfl
  · cases e : c2.vars.lookup x with
    | none => exact fun hy => h'.fresh _ _ _ a e (h.taken _ hy)
    | some p => have := h'.vars _ _ e; rw [a] at this; cases this; exact h.fresh _ _ _ e b
theorem Since.refl (h : Ghost W c ρ σ γ) : Since W S c ρ σ ρ σ :=
  ⟨⟨[], rfl⟩, h.state.once, fun _ _ _ => rfl, ⟨[], rfl, nofun⟩, fun _ _ _ => rfl, fun x y t w a b d => by
    obtain ⟨v, e, s⟩ := h.state.vars x y t w a b d; exact ⟨v, by rw [h.look a] at e; exact e, s⟩⟩
/-- Rust has more names. -/
theorem Since.grow (h : Since W S c0 ρ0 σ0 ρ σ) {new : Model.Env} (hn : ∀ y ∈ names new, y ∉ c0.taken) (hu : ∀ x y t, c0.vars.lookup x = some (y, t) → y ∈ c0.taken) :
    Since W S c0 ρ0 σ0 ρ (new ++ σ) := by
  have old : ∀ y ∈ c0.taken, (new ++ σ).lookup y = σ.lookup y := fun y hy => look_app fun h => hn y h hy
  refine { h with ext' := ?_, same' := ?_, vals := ?_ }
  · obtain ⟨E, h1, h2⟩ := h.ext'
    refine ⟨names new ++ E, by simp only [names, List.map_append] at h1 ⊢; rw [h1, List.append_assoc], fun y hy => ?_⟩
    rcases List.mem_append.1 hy with h | h; exact hn y h; exact h2 y h
  · intro y hy hs; rw [old y hy]; exact h.same' y hy hs
  · intro x y t w a b d; rw [old y (hu _ _ _ a)]; exact h.vals x y t w a b d

end

end Leanto.Backend.Rust.Tree
