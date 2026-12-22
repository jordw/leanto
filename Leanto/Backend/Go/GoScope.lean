import Leanto.Backend.Go.GoExprProof
import Leanto.Backend.Go.GoUnused
/-!
# Variables while statements run

`At`: the state of GoState.lean, where the names that variables will have are known too.
`After`: what statements have changed when they end. And what declaring, setting and leaving do to both.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Check.Read Model
attribute [local instance] goLang

/-- The names and the types of a function's variables. -/
abbrev Names := List (String × String × Ty)

variable {W : W} {N : Names} {c c' c1 : Cx} {ρ ρ' ρ1 : JEnv} {σ σ' σ1 : Model.Env} {t : Ty} {w : J} {v : Val} {x y : String}

theorem set_look {z} : ∀ {σ : Model.Env}, (Model.set σ y v).lookup z = if z = y then (σ.lookup y).map (fun _ => v) else σ.lookup z
  | [] => by simp [Model.set]
  | (a, b) :: σ => by
    have ih := set_look (z := z) (σ := σ)
    unfold Model.set; by_cases e : a = y
    · subst e; rw [ite_eq_left rfl]; by_cases hz : z = a
      · subst hz; simp [List.lookup]
      · rw [look_cons_ne hz, look_cons_ne hz, ite_eq_right hz]
    · rw [ite_eq_right e]
      by_cases hz : z = a
      · subst hz; rw [look_cons_eq, look_cons_eq, ite_eq_right e]
      · rw [look_cons_ne hz, look_cons_ne hz, look_cons_ne (Ne.symm e), ih]
theorem set_names : ∀ {σ : Model.Env}, (Model.set σ y v).map (·.1) = σ.map (·.1)
  | [] => rfl
  | (a, b) :: σ => by unfold Model.set; split; · rename_i e; subst e; rfl
                      · simp only [List.map_cons, set_names]

/-- What is so of the names of all of a function's variables, wherever its statements are. -/
structure Fit (W : Tree.W) (N : Names) (c : Cx) : Prop where
  names : ∀ x y t, c.vars.lookup x = some (y, t) → ∃ t', N.lookup x = some (y, t')
  apart : ∀ x x' y t t', N.lookup x = some (y, t) → N.lookup x' = some (y, t') → x = x'
  taken : ∀ x y t, N.lookup x = some (y, t) → y ∈ c.taken ∧ y ∉ W.reserved
  facts : ∀ p t k y, (p, t, k, some y) ∈ c.facts → ∀ x t', N.lookup x ≠ some (y, t')
structure At (W : Tree.W) (N : Names) (c : Cx) (ρ : JEnv) (σ : Model.Env) : Prop where
  state : State W c ρ σ
  fit : Fit W N c
  bound : ∀ x y t, c.vars.lookup x = some (y, t) → (σ.lookup y).isSome

/-- The names that `c` knows, of which those of values in `S` aren't asked for. -/
def Held (c : Cx) (S : List String) (ρ : JEnv) (y : String) : Prop :=
  (∃ x t, c.vars.lookup x = some (y, t)) ∨ ∃ p t k, (p, t, k, some y) ∈ c.facts ∧ ∃ x ∈ ρ.map (·.1), p.getLast? = some x ∧ x ∉ S
/-- From `ρ` and `σ`, where `c` was known, to `ρ'` and `σ'`: no variable but those of `S` has a new value, and those of `G` have one. -/
structure After (W : Tree.W) (c : Cx) (S : List String) (G : String → Bool) (ρ : JEnv) (σ : Model.Env) (ρ' : JEnv) (σ' : Model.Env) : Prop where
  ext : ∃ E, ρ'.map (·.1) = E ++ ρ.map (·.1)
  once : (ρ'.map (·.1)).Nodup
  same : ∀ x ∈ ρ.map (·.1), x ∉ S → ρ'.lookup x = ρ.lookup x
  ext' : ∃ E, σ'.map (·.1) = E ++ σ.map (·.1) ∧ ∀ y ∈ E, ¬ Held c S ρ y ∧ y ∉ W.reserved
  still : ∀ p t k y, (p, t, k, some y) ∈ c.facts → (∃ x ∈ ρ.map (·.1), p.getLast? = some x ∧ x ∉ S) → σ'.lookup y = σ.lookup y
  bound : ∀ x y t, c.vars.lookup x = some (y, t) → (σ'.lookup y).isSome
  vals : ∀ x y t w, c.vars.lookup x = some (y, t) → (c.unset.contains x = false ∨ G x = true) → ρ'.lookup x = some w → ∃ v, σ'.lookup y = some v ∧ Same W t w v

/-- What a scope leaves in Go, for names that none of its own variables has. -/
theorem gpop {T : String → Prop} (h : ∃ E, σ1.map (·.1) = E ++ σ.map (·.1) ∧ ∀ y ∈ E, ¬ T y) :
    (Model.pop σ σ1).map (·.1) = σ.map (·.1) ∧ ∀ y, T y → (Model.pop σ σ1).lookup y = σ1.lookup y := by
  obtain ⟨E, h, hE⟩ := h
  have hl := congrArg List.length h; simp only [List.length_append, List.length_map] at hl
  have e2 : σ1 = σ1.take (σ1.length - σ.length) ++ Model.pop σ σ1 := (List.take_append_drop _ _).symm
  have e3 : (σ1.take (σ1.length - σ.length)).map (·.1) = E := by
    rw [List.map_take, h, show σ1.length - σ.length = E.length by omega, List.take_left]
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [Model.pop, List.map_drop]; rw [h, show σ1.length - σ.length = E.length by omega, List.drop_left]
  · conv => rhs; rw [e2]
    rw [look_app (by rw [e3]; exact fun h => hE y h hy)]

section
variable {S S1 S2 : List String} {G G1 : String → Bool}

theorem After.refl (hs : At W N c ρ σ) (hG : ∀ x, G x = true → c.unset.contains x = false) : After W c S G ρ σ ρ σ :=
  ⟨⟨[], rfl⟩, hs.state.once, fun _ _ _ => rfl, ⟨[], rfl, nofun⟩, fun _ _ _ _ _ _ => rfl, hs.bound,
    fun x y t w a b d => hs.state.vars x y t w a (b.elim id (hG x)) d⟩
/-- The variables of a scope end with it, in both. -/
theorem After.popJ (h : After W c S G ρ σ ρ' σ') : After W c S G ρ σ (Verification.pop ρ ρ') σ' := by
  obtain ⟨p1, p2, p3⟩ := jpop h.ext h.once
  exact { h with
    ext := ⟨[], by rw [p1]; rfl⟩, once := p2, same := fun x hx hS => by rw [p3 x hx]; exact h.same x hx hS
    vals := fun x y t w a b d => h.vals x y t w a b (by rw [← p3 x (by rw [← p1]; exact in_vnames.2 (by rw [d]; rfl))]; exact d) }
theorem After.popG (h : After W c S G ρ σ ρ' σ') : After W c S G ρ σ ρ' (Model.pop σ σ') := by
  obtain ⟨E, e, hE⟩ := h.ext'
  obtain ⟨p1, p2⟩ := gpop (T := Held c S ρ) ⟨E, e, fun y hy => (hE y hy).1⟩
  exact { h with
    ext' := ⟨[], by rw [p1]; rfl, nofun⟩
    still := fun p t k y hm hx => by rw [p2 y (.inr ⟨p, t, k, hm, hx⟩)]; exact h.still p t k y hm hx
    bound := fun x y t hx => by rw [p2 y (.inl ⟨x, t, hx⟩)]; exact h.bound x y t hx
    vals := fun x y t w a b d => by rw [p2 y (.inl ⟨x, t, a⟩)]; exact h.vals x y t w a b d }

/-- `c1` knows all that is asked of `c`, where `S` and `G` are of what is after both. -/
structure Under (c c1 : Cx) (ρ : JEnv) (S : List String) (G G1 : String → Bool) : Prop where
  vars : ∀ x p, c.vars.lookup x = some p → c1.vars.lookup x = some p
  facts : ∀ p t k y, (p, t, k, some y) ∈ c.facts → (∃ x ∈ ρ.map (·.1), p.getLast? = some x ∧ x ∉ S) → (p, t, k, some y) ∈ c1.facts
  unset : ∀ x, (c.vars.lookup x).isSome → c.unset.contains x = false ∨ G x = true → c1.unset.contains x = false ∨ G1 x = true
theorem Under.held (h : Under c c1 ρ S G G1) (h1 : After W c S1 G' ρ σ ρ1 σ1) (hS : ∀ x ∈ ρ.map (·.1), x ∈ S2 → x ∈ S) (hy : Held c S ρ y) : Held c1 S2 ρ1 y := by
  rcases hy with ⟨x, t, hx⟩ | ⟨p, t, k, hm, x, hx, hp, hs⟩
  · exact .inl ⟨x, t, h.vars _ _ hx⟩
  · obtain ⟨E, e⟩ := h1.ext
    exact .inr ⟨p, t, k, h.facts p t k y hm ⟨x, hx, hp, hs⟩, x, by rw [e]; exact List.mem_append_right _ hx, hp, fun h => hs (hS x hx h)⟩
/-- One thing after another. -/
theorem After.trans {G' : String → Bool} (h : After W c S1 G' ρ σ ρ1 σ1) (h' : After W c1 S2 G1 ρ1 σ1 ρ' σ') (hu : Under c c1 ρ S G G1)
    (h1 : ∀ x ∈ ρ.map (·.1), x ∈ S1 → x ∈ S) (h2 : ∀ x ∈ ρ.map (·.1), x ∈ S2 → x ∈ S) : After W c S G ρ σ ρ' σ' := by
  obtain ⟨E, e⟩ := h.ext; obtain ⟨F, f⟩ := h'.ext
  obtain ⟨E', e', he⟩ := h.ext'; obtain ⟨F', f', hf⟩ := h'.ext'
  have mem : ∀ x ∈ ρ.map (·.1), x ∈ ρ1.map (·.1) := fun x hx => by rw [e]; exact List.mem_append_right _ hx
  refine ⟨⟨F ++ E, by rw [f, e, List.append_assoc]⟩, h'.once, fun x hx hS => ?_, ⟨F' ++ E', by rw [f', e', List.append_assoc], fun y hy => ?_⟩, ?_, ?_, ?_⟩
  · rw [h'.same x (mem x hx) fun a => hS (h2 x hx a), h.same x hx fun a => hS (h1 x hx a)]
  · rcases List.mem_append.1 hy with hy | hy
    · exact ⟨fun a => (hf y hy).1 (hu.held h h2 a), (hf y hy).2⟩
    · refine ⟨fun a => (he y hy).1 ?_, (he y hy).2⟩
      rcases a with a | ⟨p, t, k, hm, x, hx, hp, hs⟩
      · exact .inl a
      · exact .inr ⟨p, t, k, hm, x, hx, hp, fun a => hs (h1 x hx a)⟩
  · intro p t k y hm hx
    have hx0 := hx
    obtain ⟨x, hx, hp, hs⟩ := hx
    rw [h'.still p t k y (hu.facts p t k y hm hx0) ⟨x, mem x hx, hp, fun a => hs (h2 x hx a)⟩, h.still p t k y hm ⟨x, hx, hp, fun a => hs (h1 x hx a)⟩]
  · intro x y t hx; exact h'.bound x y t (hu.vars _ _ hx)
  · intro x y t w a b d; exact h'.vals x y t w (hu.vars _ _ a) (hu.unset x (by rw [a]; rfl) b) d
theorem After.imp (h : After W c S1 G1 ρ σ ρ' σ') (hS : ∀ x ∈ S1, x ∈ S) (hG : ∀ x, G x = true → G1 x = true) : After W c S G ρ σ ρ' σ' :=
  { h with
    same := fun x hx hs => h.same x hx fun a => hs (hS x a)
    ext' := by
      obtain ⟨E, e, he⟩ := h.ext'
      refine ⟨E, e, fun y hy => ⟨fun a => (he y hy).1 ?_, (he y hy).2⟩⟩
      rcases a with a | ⟨p, t, k, hm, x, hx, hp, hs⟩
      · exact .inl a
      · exact .inr ⟨p, t, k, hm, x, hx, hp, fun a => hs (hS x a)⟩
    still := fun p t k y hm ⟨x, hx, hp, hs⟩ => h.still p t k y hm ⟨x, hx, hp, fun a => hs (hS x a)⟩
    vals := fun x y t w a b d => h.vals x y t w a (b.imp_right (hG x)) d }

/-- What is known where statements have been: `c1` says no more than `c` does of what they didn't change. -/
structure Less (c c1 : Cx) (S : List String) (G : String → Bool) : Prop where
  w : c1.w = c.w
  free : c1.free = c.free
  vars : c1.vars = c.vars
  taken : c1.taken = c.taken
  has : ∀ x, c.has x = true → c1.has x = true
  unset : ∀ x, (c.vars.lookup x).isSome → c1.unset.contains x = false → c.unset.contains x = false ∨ G x = true
  facts : ∀ f ∈ c1.facts, f ∈ c.facts ∧ ∀ x, f.1.getLast? = some x → x ∉ S
  nots : ∀ f ∈ c1.nots, f ∈ c.nots ∧ ∀ x, f.1.getLast? = some x → x ∉ S
theorem look_none_root {p : List String} (h : ∀ x, p.getLast? = some x → ρ.lookup x = none) : look ρ p = none := by
  induction p with
  | nil => rfl
  | cons f p ih => cases p with
    | nil => exact h f rfl
    | cons g p => rw [look_cons (by simp), ih (by rwa [List.getLast?_cons_cons] at h)]; rfl
/-- The state after statements whose own variables have ended in the proved tree. -/
theorem After.at (hs : At W N c ρ σ) (h : After W c S G ρ σ ρ' σ') (he : ρ'.map (·.1) = ρ.map (·.1)) (hl : Less c c1 S G) : At W N c1 ρ' σ' := by
  have hst := hs.state
  -- a path that isn't changed
  have path : ∀ p : List String, (∀ x, p.getLast? = some x → x ∉ S) → look ρ' p = look ρ p := by
    intro p hp
    refine look_roots (S := (· ∈ S)) (fun z hz => ?_) hp
    by_cases hm : z ∈ ρ.map (·.1)
    · exact h.same z hm hz
    · rw [look_none hm, look_none (by rw [he]; exact hm)]
  have root : ∀ p : List String, look ρ p ≠ none → ∀ x, p.getLast? = some x → x ∈ ρ.map (·.1) := by
    intro p hp x hx
    refine Classical.byContradiction fun hn => hp (look_none_root fun x' h' => ?_)
    rw [hx] at h'; cases h'; exact look_none hn
  have some_root : ∀ p : List String, look ρ p ≠ none → ∃ x, p.getLast? = some x := by
    intro p hp; cases p with
    | nil => exact absurd rfl hp
    | cons a p => exact ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
  refine ⟨⟨hl.w.trans hst.w, hst.ok, by rw [hl.free]; exact hst.free, by rw [hl.taken]; exact hst.reserved, ?_, by rw [hl.vars, hl.taken]; exact hst.used, h.once,
    fun x hx => hl.has x (hst.only x (he ▸ hx)), by rw [hl.vars]; exact hst.apart, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by rw [hl.vars]; exact hs.fit.names, hs.fit.apart, by rw [hl.taken]; exact hs.fit.taken, fun p t k y hm => hs.fit.facts p t k y (hl.facts _ hm).1⟩,
    by rw [hl.vars]; exact h.bound⟩
  · intro y hy
    obtain ⟨E, e, hE⟩ := h.ext'
    rw [e] at hy
    rcases List.mem_append.1 hy with hy | hy; exact (hE y hy).2; exact hst.names y hy
  · intro x y t w a b d
    rw [hl.vars] at a
    exact h.vals x y t w a (hl.unset x (by rw [a]; rfl) b) d
  · intro p t k y hm w v d a
    obtain ⟨h1, h2⟩ := hl.facts _ hm
    rw [path p h2] at a; exact hst.facts p t k y h1 w v d a
  · intro p t k y hm w a
    obtain ⟨h1, h2⟩ := hl.facts _ hm
    rw [path p h2] at a
    have hn : look ρ p ≠ none := by rw [a]; nofun
    obtain ⟨x, hx⟩ := some_root p hn
    rw [h.still p t k y h1 ⟨x, root p hn x hx, hx, h2 x hx⟩]; exact hst.named p t k y h1 w a
  · intro p t k y hm; rw [hl.vars, hl.taken]; exact hst.still p t k y (hl.facts _ hm).1
  · intro p t k hm w v d a
    obtain ⟨h1, h2⟩ := hl.nots _ hm
    rw [path p h2] at a; exact hst.nots p t k h1 w v d a
end

end Leanto.Backend.Go.Tree
