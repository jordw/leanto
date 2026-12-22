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

/-! ## Looking up -/

def vnames (ρ : JEnv) : List String := ρ.map (·.1)
theorem in_vnames {α} {ρ : List (String × α)} {x} : x ∈ ρ.map (·.1) ↔ (ρ.lookup x).isSome := by
  constructor
  · intro h
    cases e : ρ.lookup x with
    | some => rfl
    | none =>
      rw [List.lookup_eq_none_iff] at e
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      have := e p hp; simp at this
  · intro h; obtain ⟨v, h⟩ := Option.isSome_iff_exists.1 h; exact List.mem_map_of_mem (f := (·.1)) (lookup_mem h)
theorem look_none {α} {ρ : List (String × α)} {x} (h : x ∉ ρ.map (·.1)) : ρ.lookup x = none := by
  cases e : ρ.lookup x with | none => rfl | some => exact absurd (in_vnames.2 (by simp [e])) h
theorem look_cons_ne {α} {ρ : List (String × α)} {x z : String} {a} (h : z ≠ x) : List.lookup z ((x, a) :: ρ) = ρ.lookup z := by
  simp only [List.lookup, beq_eq_false_iff_ne.2 h]
theorem look_cons_eq {α} {ρ : List (String × α)} {x : String} {a} : List.lookup x ((x, a) :: ρ) = some a := by simp [List.lookup]
theorem look_app {α} {a b : List (String × α)} {z} (h : z ∉ a.map (·.1)) : (a ++ b).lookup z = b.lookup z := by
  rw [lookup_append, look_none h]; rfl
theorem jset_look {z} : ∀ {ρ : JEnv}, (ρ.set x w).lookup z = if z = x then (ρ.lookup x).map (fun _ => w) else ρ.lookup z
  | [] => by simp [JEnv.set]
  | (a, b) :: ρ => by
    have ih := jset_look (z := z) (ρ := ρ)
    unfold JEnv.set; split
    · rename_i e; subst e; by_cases hz : z = x
      · subst hz; simp [List.lookup]
      · rw [look_cons_ne hz, look_cons_ne hz, ite_eq_right hz]
    · rename_i e
      by_cases hz : z = a
      · subst hz; rw [look_cons_eq, look_cons_eq, ite_eq_right (Ne.symm e)]
      · rw [look_cons_ne hz, look_cons_ne hz, look_cons_ne e, ih]
theorem jset_names : ∀ {ρ : JEnv}, (ρ.set x w).map (·.1) = ρ.map (·.1)
  | [] => rfl
  | (a, b) :: ρ => by unfold JEnv.set; split; · rename_i e; subst e; rfl
                      · simp only [List.map_cons, jset_names]
theorem set_look {z} : ∀ {σ : Model.Env}, (Model.set σ y v).lookup z = if z = y then (σ.lookup y).map (fun _ => v) else σ.lookup z
  | [] => by simp [Model.set]
  | (a, b) :: σ => by
    have ih := set_look (z := z) (σ := σ)
    by_cases e : a = y
    · subst e; rw [set_eq]; by_cases hz : z = a
      · subst hz; simp [List.lookup]
      · rw [look_cons_ne hz, look_cons_ne hz, ite_eq_right hz]
    · rw [set_ne e]
      by_cases hz : z = a
      · subst hz; rw [look_cons_eq, look_cons_eq, ite_eq_right e]
      · rw [look_cons_ne hz, look_cons_ne hz, look_cons_ne (Ne.symm e), ih]
theorem look_root (h : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z) : ∀ {p : List String}, p.getLast? ≠ some x → look ρ' p = look ρ p
  | [], _ => rfl
  | [z], hp => h z (by simpa using hp)
  | f :: g :: p, hp => by
    rw [look_cons (p := g :: p) (by simp), look_cons (p := g :: p) (by simp), look_root h (p := g :: p) (by rwa [List.getLast?_cons_cons] at hp)]
theorem look_roots {S : String → Prop} (h : ∀ z, ¬ S z → ρ'.lookup z = ρ.lookup z) : ∀ {p : List String}, (∀ x, p.getLast? = some x → ¬ S x) → look ρ' p = look ρ p
  | [], _ => rfl
  | [z], hp => h z (hp z rfl)
  | f :: g :: p, hp => by
    rw [look_cons (p := g :: p) (by simp), look_cons (p := g :: p) (by simp), look_roots h (p := g :: p) (by rwa [List.getLast?_cons_cons] at hp)]
/-- What is left where a block ends, of one that began in `ρ`. -/
theorem jpop {ρ1 : JEnv} (h : ∃ E, ρ1.map (·.1) = E ++ ρ.map (·.1)) (hn : (ρ1.map (·.1)).Nodup) :
    (Verification.pop ρ ρ1).map (·.1) = ρ.map (·.1) ∧ ((Verification.pop ρ ρ1).map (·.1)).Nodup ∧ ∀ z ∈ ρ.map (·.1), (Verification.pop ρ ρ1).lookup z = ρ1.lookup z := by
  obtain ⟨E, h⟩ := h
  have hl := congrArg List.length h; simp only [List.length_append, List.length_map] at hl
  have e1 : (Verification.pop ρ ρ1).map (·.1) = ρ.map (·.1) := by
    simp only [Verification.pop, List.map_drop]; rw [h, show ρ1.length - ρ.length = E.length by omega, List.drop_left]
  have e2 : ρ1 = ρ1.take (ρ1.length - ρ.length) ++ Verification.pop ρ ρ1 := (List.take_append_drop _ _).symm
  refine ⟨e1, ?_, fun z hz => ?_⟩
  · rw [e2, List.map_append] at hn; exact (List.nodup_append.1 hn).2.1
  · have hz' := hn
    rw [e2, List.map_append, e1] at hz'
    have : z ∉ (ρ1.take (ρ1.length - ρ.length)).map (·.1) := fun h => (List.nodup_append.1 hz').2.2 z h z hz rfl
    conv => rhs; rw [e2]
    rw [look_app this]
/-- The same in Rust, for names that no new variable has. -/
theorem rpop {T : List String} (h : ∃ E, names σ1 = E ++ names σ ∧ ∀ y ∈ E, y ∉ T) (hy : y ∈ T) : (Model.pop σ σ1).lookup y = σ1.lookup y := by
  obtain ⟨E, h, hE⟩ := h
  have hl := congrArg List.length h; simp only [Model.names, List.length_append, List.length_map] at hl
  have e2 : σ1 = σ1.take (σ1.length - σ.length) ++ Model.pop σ σ1 := (List.take_append_drop _ _).symm
  have : (σ1.take (σ1.length - σ.length)).map (·.1) = E := by
    simp only [Model.names] at h; rw [List.map_take, h, show σ1.length - σ.length = E.length by omega, List.take_left]
  conv => rhs; rw [e2]
  rw [look_app (by rw [this]; exact fun h => hE y h hy)]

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

theorem state_set {τ : Model.Env} (hs : State W c ρ τ) (hx : c.vars.lookup x = some (y, t)) (hv : Same W t w v) :
    State W (c.forget x) (ρ.set x w) (Model.set τ y v) := by
  have hb := hs.bound _ _ _ hx
  have ne : ∀ {z}, z ≠ y → (Model.set τ y v).lookup z = τ.lookup z := fun h => by rw [set_look, ite_eq_right h]
  have jne : ∀ {z}, z ≠ x → (ρ.set x w).lookup z = ρ.lookup z := fun h => by rw [jset_look, ite_eq_right h]
  have root : ∀ {p : List String}, (p.getLast? != some x) = true → look (ρ.set x w) p = look ρ p := fun h => look_root (fun _ => jne) (by simpa using h)
  refine { hs with reserved := ?_, bound := ?_, once := ?_, only := ?_, vars := ?_, facts := ?_, named := ?_, still := ?_, nots := ?_ }
  · intro z hz; have := hs.reserved z hz
    exact ⟨this.1, by rw [ne fun e => by subst e; rw [this.2] at hb; cases hb]; exact this.2⟩
  · intro x' y' t' h; rw [set_look]; split
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hb; rw [hu]; rfl
    · exact hs.bound _ _ _ h
  · rw [jset_names]; exact hs.once
  · intro z hz; rw [jset_names] at hz
    have := hs.only z hz
    show ((c.vars.lookup z).isSome || (c.unset.filter (· != x)).contains z) = true
    by_cases e : z = x
    · subst e; rw [hx]; rfl
    · unfold Cx.has at this; rcases Bool.or_eq_true_iff.1 this with h | h
      · rw [h]; rfl
      · rw [List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.contains_iff_mem.1 h, by simpa using e⟩), Bool.or_true]
  · intro x' y' t' w' h hu hw
    by_cases e : x' = x
    · subst e; have h : c.vars.lookup x' = _ := h; rw [hx] at h; cases h
      rw [jset_look, ite_eq_left rfl] at hw
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hb
      cases hl : ρ.lookup x' with
      | none => rw [hl] at hw; cases hw
      | some => rw [hl] at hw; cases hw; exact ⟨v, by rw [set_look, ite_eq_left rfl, ha]; rfl, hv⟩
    · have hy' : y' ≠ y := fun e' => e (hs.apart _ _ _ _ _ (e' ▸ h) hx)
      rw [jne e] at hw; rw [ne hy']
      refine hs.vars x' y' t' w' h ?_ hw
      cases hc : c.unset.contains x' with
      | false => rfl
      | true => rw [show (c.forget x).unset.contains x' = true from List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.contains_iff_mem.1 hc, by simpa using e⟩)] at hu; cases hu
  · intro p t' k ns hm w v' d h1 h2 h3
    have hm := List.mem_filter.1 hm
    exact hs.facts p t' k ns hm.1 w v' d (by rw [← root hm.2]; exact h1) h2 h3
  · intro p t' k ns hm w d h1 h2
    have hm := List.mem_filter.1 hm
    refine (hs.named p t' k ns hm.1 w d (by rw [← root hm.2]; exact h1) h2).congr fun f z hz => ne fun e => ?_
    exact (hs.still _ _ _ _ hm.1 f z (lookup_mem hz)).2 x t (e ▸ hx)
  · intro p t' k ns hm f z hz; exact hs.still p t' k ns (List.mem_filter.1 hm).1 f z hz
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
theorem Since.vars_mem (h : Since W S c0 ρ0 σ0 ρ σ) {z} (hz : z ∈ ρ0.map (·.1)) : z ∈ ρ.map (·.1) := by
  obtain ⟨E, h⟩ := h.ext; rw [h]; exact List.mem_append_right _ hz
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
/-- A variable of the proved tree that `c0` doesn't know is declared, or has another value. -/
theorem Since.own (h : Since W S c0 ρ0 σ0 ρ σ) (hx : x ∈ ρ0.map (·.1) → x ∈ S) (hn : (ρ'.map (·.1)).Nodup) (he : ∃ E, ρ'.map (·.1) = E ++ ρ.map (·.1))
    (hl : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z) (hx' : c0.vars.lookup x = none) : Since W S c0 ρ0 σ0 ρ' σ := by
  refine { h with ext := ?_, once := hn, same := ?_, vals := ?_ }
  · obtain ⟨E, h1⟩ := h.ext; obtain ⟨F, h2⟩ := he; exact ⟨F ++ E, by rw [h2, h1, List.append_assoc]⟩
  · intro z hz hS; rw [hl z fun e => by subst e; exact hS (hx hz)]; exact h.same z hz hS
  · intro z y t w a b d; rw [hl z fun e => by subst e; rw [hx'] at a; cases a] at d; exact h.vals z y t w a b d
/-- A variable has a new value. -/
theorem Since.set (h : Since W S c0 ρ0 σ0 ρ σ) (hu : Under c0 c) (hs : Ghost W c ρ σ γ) (h0 : ∀ x y t, c0.vars.lookup x = some (y, t) → y ∈ c0.taken)
    (hx : c.vars.lookup x = some (y, t)) (hS : x ∈ S) (hv : Same W t w v) : Since W S c0 ρ0 σ0 (ρ.set x w) (Model.set σ y v) := by
  have hb := hs.state.bound _ _ _ hx; rw [hs.look hx] at hb
  refine ⟨by rw [jset_names]; exact h.ext, by rw [jset_names]; exact h.once, ?_, by rw [names_set]; exact h.ext', ?_, ?_⟩
  · intro z hz hz'; rw [jset_look, ite_eq_right fun (e : z = x) => hz' (e ▸ hS)]; exact h.same z hz hz'
  · intro z hz hz'
    rw [set_look, ite_eq_right]; exact h.same' z hz hz'
    rintro rfl
    cases e : c0.vars.lookup x with
    | none => exact hu.fresh _ _ _ hx e hz
    | some p => have := hu.vars _ _ e; rw [hx] at this; cases this; exact hz' x hS t e
  · intro x' y' t' w' a b d
    have a' := hu.vars _ _ a
    by_cases e : x' = x
    · subst e; rw [hx] at a'; cases a'
      rw [jset_look, ite_eq_left rfl] at d
      obtain ⟨u, hb⟩ := Option.isSome_iff_exists.1 hb
      cases hl : ρ.lookup x' with
      | none => rw [hl] at d; cases d
      | some => rw [hl] at d; cases d; exact ⟨v, by rw [set_look, ite_eq_left rfl, hb]; rfl, hv⟩
    · rw [jset_look, ite_eq_right e] at d
      rw [set_look, ite_eq_right fun e' => e (hs.state.apart _ _ _ _ _ (e' ▸ a') hx)]
      exact h.vals x' y' t' w' a b d
/-- What statements in a scope of their own have done, seen from before. -/
theorem Since.scope (h : Since W S c0 ρ0 σ0 ρ σ) (hu : Under c0 c) (h0 : ∀ x y t, c0.vars.lookup x = some (y, t) → y ∈ c0.taken)
    (hS : ∀ x ∈ S', x ∈ S) (h1 : Since W S' c ρ σ ρ1 σ1) {σ2} (h2 : σ2 = σ1 ∨ σ2 = Model.pop σ σ1) : Since W S c0 ρ0 σ0 (Verification.pop ρ ρ1) σ2 := by
  obtain ⟨p1, p2, p3⟩ := jpop h1.ext h1.once
  have look2 : ∀ y ∈ c.taken, σ2.lookup y = σ1.lookup y := by
    intro y hy; rcases h2 with rfl | rfl; rfl; exact rpop h1.ext' hy
  refine ⟨by rw [p1]; exact h.ext, p2, ?_, ?_, ?_, ?_⟩
  · intro x hx hS'; have hx1 := h.vars_mem hx
    rw [p3 x hx1, h1.same x hx1 fun h => hS' (hS x h)]; exact h.same x hx hS'
  · obtain ⟨E, e1, e2⟩ := h.ext'
    rcases h2 with rfl | rfl
    · obtain ⟨F, f1, f2⟩ := h1.ext'
      refine ⟨F ++ E, by rw [f1, e1, List.append_assoc], fun y hy => ?_⟩
      rcases List.mem_append.1 hy with h | h; exact fun h' => f2 y h (hu.taken _ h'); exact e2 y h
    · obtain ⟨F, f1, _⟩ := h1.ext'
      exact ⟨E, by rw [names_pop ⟨F, f1⟩]; exact e1, e2⟩
  · intro y hy hy'
    have hy1 := hu.taken _ hy
    rw [look2 y hy1, h1.same' y hy1 ?_]; exact h.same' y hy hy'
    intro x hx t hx1
    cases e : c0.vars.lookup x with
    | none => exact hu.fresh _ _ _ hx1 e hy
    | some p => have := hu.vars _ _ e; rw [hx1] at this; cases this; exact hy' x (hS x hx) t e
  · intro x y t w a b d
    have a' := hu.vars _ _ a
    rw [look2 y (hu.taken _ (h0 _ _ _ a))]
    refine h1.vals x y t w a' ?_ ?_
    · cases e : c.unset.contains x with
      | false => rfl
      | true => rw [hu.unset x (by rw [a]; rfl) e] at b; cases b
    · rw [← p3 x (by rw [← p1]; exact in_vnames.2 (by rw [d]; rfl))]; exact d
/-- What is known after the statement `s`, which changed what it sets and gave the variables that it gives. -/
theorem ghost_past (hs : Ghost W c ρ σ γ) {s} (h1 : Since W S' c ρ σ ρ1 σ1) (hS : ∀ x ∈ S', x ∈ sets1 s)
    (hg : ∀ x y t w, c.vars.lookup x = some (y, t) → giving1 x s = true → ρ1.lookup x = some w → ∃ v, σ1.lookup y = some v ∧ Same W t w v)
    {σ2} (h2 : σ2 = σ1 ∨ σ2 = Model.pop σ σ1) : Ghost W (c.past s) (Verification.pop ρ ρ1) σ2 γ := by
  obtain ⟨p1, p2, p3⟩ := jpop h1.ext h1.once
  have H := hs.state
  have look2 : ∀ y ∈ c.taken, σ2.lookup y = σ1.lookup y := by
    intro y hy; rcases h2 with rfl | rfl; rfl; exact rpop h1.ext' hy
  -- a name that isn't of a variable that has changed
  have keep : ∀ y ∈ c.taken, (∀ x ∈ S', ∀ t, c.vars.lookup x ≠ some (y, t)) → (γ ++ σ2).lookup y = (γ ++ σ).lookup y := by
    intro y hy hn; rw [lookup_append, lookup_append, look2 y hy, h1.same' y hy hn]
  have hv : ∀ x y t, c.vars.lookup x = some (y, t) → (γ ++ σ2).lookup y = σ1.lookup y := by
    intro x y t h; rw [look_app fun hy => (hs.clear y hy).2 x t h, look2 y (H.used _ _ _ h)]
  have root : ∀ {p : List String}, (!(sets1 s).any fun x => p.getLast? == some x) = true → look (Verification.pop ρ ρ1) p = look ρ p := by
    intro p hp
    refine look_roots (S := fun x => x ∈ sets1 s) (fun z hz => ?_) fun x hx hm => ?_
    · by_cases hz' : z ∈ ρ.map (·.1)
      · rw [p3 z hz', h1.same z hz' fun h => hz (hS z h)]
      · rw [look_none hz', look_none (by rw [p1]; exact hz')]
    · simp only [Bool.not_eq_true', List.any_eq_false] at hp; exact hp x hm (by rw [hx]; exact beq_self_eq_true _)
  have still {p t k ns} (hm : (p, t, k, some ns) ∈ c.facts) {f y} (hy : (f, y) ∈ ns) := H.still p t k ns hm f y hy
  refine ⟨{ H with reserved := ?_, bound := ?_, once := p2, only := ?_, vars := ?_, facts := ?_, named := ?_, still := ?_, nots := ?_ }, hs.clear⟩
  · intro y hy; have := H.reserved y hy
    refine ⟨this.1, ?_⟩
    rw [keep y this.1 fun x _ t h => ?_]; exact this.2
    have := H.bound _ _ _ h; rw [(H.reserved y hy).2] at this; cases this
  · intro x y t h
    have hb := H.bound _ _ _ h; rw [hs.look h] at hb
    rw [hv x y t h, ← look2 y (H.used _ _ _ h)]
    have hb := in_vnames.2 hb
    refine in_vnames.1 ?_
    obtain ⟨F, f1, _⟩ := h1.ext'
    rcases h2 with rfl | rfl
    · show y ∈ names _; rw [f1]; exact List.mem_append_right _ hb
    · show y ∈ names _; rw [names_pop ⟨F, f1⟩]; exact hb
  · intro x hx; rw [p1] at hx
    have := H.only x hx
    unfold Cx.has at this ⊢
    show ((c.vars.lookup x).isSome || (c.unset.filter _).contains x) = true
    cases hv : (c.vars.lookup x).isSome with
    | true => rfl
    | false =>
      rw [hv, Bool.false_or] at this
      rw [Bool.false_or]
      exact List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.contains_iff_mem.1 this, by simp [hv]⟩)
  · intro x y t w h hu hw
    rw [hv x y t h]
    have hw1 : ρ1.lookup x = some w := by rw [← p3 x (by rw [← p1]; exact in_vnames.2 (by rw [hw]; rfl))]; exact hw
    cases hc : c.unset.contains x with
    | false => exact h1.vals x y t w h hc hw1
    | true =>
      refine hg x y t w h ?_ hw1
      cases hg : giving1 x s with
      | true => rfl
      | false =>
        have : (c.past s).unset.contains x = true := List.contains_iff_mem.2 (List.mem_filter.2 ⟨List.contains_iff_mem.1 hc, by simp [hg]⟩)
        rw [this] at hu; cases hu
  · intro p t' k ns hm w v' d a b e
    have hm := List.mem_filter.1 hm
    exact H.facts p t' k ns hm.1 w v' d (by rw [← root hm.2]; exact a) b e
  · intro p t' k ns hm w d a b
    have hm := List.mem_filter.1 hm
    refine (H.named p t' k ns hm.1 w d (by rw [← root hm.2]; exact a) b).congr fun f y hy => ?_
    have := still hm.1 (lookup_mem hy)
    exact keep y this.1 fun x _ t => this.2 x t
  · intro p t' k ns hm f y hy; exact still (List.mem_filter.1 hm).1 hy
  · intro p t' k hm w v' d a b e
    have hm := List.mem_filter.1 hm
    exact H.nots p t' k hm.1 w v' d (by rw [← root hm.2]; exact a) b e
theorem past_under {s} : Under c (c.past s) :=
  ⟨fun _ _ h => h, fun _ h => h, fun _ _ h => List.contains_iff_mem.2 (List.mem_filter.1 (List.contains_iff_mem.1 h)).1, fun _ _ _ h h' => by
    rw [show c.vars.lookup _ = _ from h] at h'; cases h'⟩

/-! ## The proved tree forgets variables -/

theorem pop_sub {ρb : JEnv} (h : ∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) (hn : (ρ.map (·.1)).Nodup) {u : J} (hx : (Verification.pop ρb ρ).lookup x = some u) : ρ.lookup x = some u := by
  obtain ⟨p1, _, p3⟩ := jpop h hn
  rw [← p3 x (by rw [← p1]; exact in_vnames.2 (by rw [hx]; rfl))]; exact hx
theorem look_sub (h : ∀ x u, ρ'.lookup x = some u → ρ.lookup x = some u) : ∀ {p : List String} {u}, look ρ' p = some u → look ρ p = some u
  | [], _, e => by simp [look] at e
  | [z], _, e => h z _ e
  | f :: g :: p, u, e => by
    rw [look_cons (p := g :: p) (by simp)] at e ⊢
    obtain ⟨w, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    rw [look_sub h h1]; exact h2
theorem State.drop {ρb : JEnv} (hs : State W c ρ σ) (h : ∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) : State W c (Verification.pop ρb ρ) σ := by
  obtain ⟨p1, p2, p3⟩ := jpop h hs.once
  have sub : ∀ x u, (Verification.pop ρb ρ).lookup x = some u → ρ.lookup x = some u := fun x u => pop_sub h hs.once
  refine { hs with once := p2, only := ?_, vars := ?_, facts := ?_, named := ?_, nots := ?_ }
  · intro x hx; rw [p1] at hx
    obtain ⟨E, h⟩ := h; exact hs.only x (by rw [h]; exact List.mem_append_right _ hx)
  · intro x y t w a b d; exact hs.vars x y t w a b (sub _ _ d)
  · intro p t k ns a w v d b; exact hs.facts p t k ns a w v d (look_sub sub b)
  · intro p t k ns a w d b; exact hs.named p t k ns a w d (look_sub sub b)
  · intro p t k a w v d b; exact hs.nots p t k a w v d (look_sub sub b)
theorem Since.drop {ρb : JEnv} (hs : Since W S c0 ρ0 σ0 ρ σ) (h : ∃ E, ρ.map (·.1) = E ++ ρb.map (·.1)) (h0 : ∃ E, ρb.map (·.1) = E ++ ρ0.map (·.1)) :
    Since W S c0 ρ0 σ0 (Verification.pop ρb ρ) σ := by
  obtain ⟨p1, p2, p3⟩ := jpop h hs.once
  refine { hs with ext := by rw [p1]; exact h0, once := p2, same := ?_, vals := ?_ }
  · intro x hx hS; rw [p3 x (by obtain ⟨E, h0⟩ := h0; rw [h0]; exact List.mem_append_right _ hx)]; exact hs.same x hx hS
  · intro x y t w a b d; exact hs.vals x y t w a b (pop_sub h hs.once d)
end

end Leanto.Backend.Rust.Tree
