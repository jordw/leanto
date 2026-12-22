import Leanto.Backend.Go.GoData
/-!
# What is known where an expression is

`State`: the variables of the proved tree and of Go hold the same values, and what a `Cx` says of the constructors of values is so.
`Good`: what is written of an expression, and before its statement, gives what the expression gives.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open RuntimeGo
open Check.Read Model

attribute [local instance] goLang

structure State (W : W) (c : Cx) (ρ : JEnv) (σ : Model.Env) : Prop where
  w : c.w = W
  ok : W.ok = true
  free : ∀ l x, c.free l x ∉ l
  reserved : ∀ y ∈ W.reserved, y ∈ c.taken
  /-- Every variable of Go's has a name in use, and none that means something else. -/
  names : ∀ y ∈ σ.map (·.1), y ∈ c.taken ∧ y ∉ W.reserved
  bound : ∀ x y t, c.vars.lookup x = some (y, t) → c.has x = true → c.unset.contains x = false → (σ.lookup y).isSome
  used : ∀ x y t, c.vars.lookup x = some (y, t) → y ∈ c.taken ∧ y ∉ W.reserved
  /-- No variable of the proved tree hides another, and each is declared in Go or will be. -/
  once : (ρ.map (·.1)).Nodup
  only : ∀ x ∈ ρ.map (·.1), c.has x = true
  apart : ∀ x x' y t t', c.vars.lookup x = some (y, t) → c.vars.lookup x' = some (y, t') → x = x'
  /-- The variables of the proved tree and of Go hold the same values. -/
  vars : ∀ x y t w, c.vars.lookup x = some (y, t) → c.unset.contains x = false → ρ.lookup x = some w → ∃ v, σ.lookup y = some v ∧ Same W t w v
  facts : ∀ p t k y, (p, t, k, y) ∈ c.facts → ∀ w v d, look ρ p = some w → W.data t = some d → Same W t w v → Is d k w
  /-- A name for a value whose constructor is known holds that value. -/
  named : ∀ p t k y, (p, t, k, some y) ∈ c.facts → ∀ w, look ρ p = some w → ∃ v, σ.lookup y = some v ∧ Same W t w v
  /-- (It is no variable's, so it doesn't change.) -/
  still : ∀ p t k y, (p, t, k, some y) ∈ c.facts → y ∈ c.taken ∧ ∀ x t', c.vars.lookup x ≠ some (y, t')
  nots : ∀ p t k, (p, t, k) ∈ c.nots → ∀ w v d, look ρ p = some w → W.data t = some d → Same W t w v → ¬ Is d k w

variable [JHost] {W : W} {K : Calls} {M : Module} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {d : Data} {e : JE} {w : J} {v : Val}

theorem State.data (hs : State W c ρ σ) (t : Ty) : c.data t = W.data t := by rw [← hs.w]; cases t <;> rfl
theorem State.unbound (hs : State W c ρ σ) {y} (hy : y ∈ W.reserved) : σ.lookup y = none := by
  rw [List.lookup_eq_none_iff]; intro p hp
  exact bne_iff_ne.2 fun e => (hs.names p.1 (List.mem_map_of_mem hp)).2 (e ▸ hy)

/-- What has a tag is of a type that has them. -/
theorem tag_tagged (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) {o s} (hw : w = .obj o) (ho : o.lookup "tag" = some s) :
    plain d ∧ d.shape = .union := by
  have F := W.fine hW hd
  by_cases hk : d.kind = .opt
  · exfalso
    rcases same_opt hW h hd hk with ⟨rfl, _⟩ | ⟨n, k, f, u, _, _, hc, rfl, _⟩
    · cases hw
    · cases hw
      have := (F.names k [(f, u)] (by simp [hc])).2.2
      simp only [List.lookup] at ho; split at ho
      · rename_i e; have e := eq_of_beq e; subst e; simp at this
      · cases ho
  by_cases hk' : d.kind = .list
  · exfalso
    rcases same_list hW h hd hk' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _⟩
    · cases hw
    · cases hw; simp [List.lookup] at ho
  by_cases hc' : d.kind = .chars
  · exfalso
    rcases same_chars hW h hd hc' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, _⟩
    · cases hw
    · cases hw; simp [List.lookup] at ho
  by_cases hk'' : d.kind = .map
  · exfalso
    rcases same_map hW h hd hk'' with ⟨rfl, _⟩ | ⟨n, k, fs, _, _, hc, rfl, _⟩
    · cases hw
    · cases hw; rw [zip_none (F.names k fs (by simp [hc])).2.2] at ho; cases ho
  have hp : plain d := ⟨hk, hk', hk''⟩
  refine ⟨hp, ?_⟩
  by_cases hb : t = boolTy
  · subst hb; obtain ⟨b, rfl, _⟩ := same_boolTy hW h; cases hw
  rcases same_plain hW h hd hp hc' hb with ⟨_, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨k, fs, _, _, _, hc, _, rfl, _⟩ | ⟨_, _, _, _, e, _⟩
  · cases hw
  · cases hw
  · cases hw; rw [zip_none (F.names k fs (by simp [hc])).2.2] at ho; cases ho
  · exact e

/-- What the proofs of Known.lean ask of values. -/
def Typed (W : Tree.W) (t : Ty) (w : J) : Prop := ∃ v, Same W t w v
theorem State.kinds (hs : State W c ρ σ) : Kinds c.data (Typed W) where
  tag := fun ⟨_, h⟩ hd hw ho => tag_tagged hs.ok h (by rwa [hs.data] at hd) hw ho
  one := fun ⟨_, h⟩ hd ht => is_one hs.ok h (by rwa [hs.data] at hd) ht
theorem State.knows (hs : State W c ρ σ) : Knows (Typed W) c ρ where
  facts := fun p t k y hm w d hw hd ⟨v, hv⟩ => hs.facts p t k y hm w v d hw (by rwa [hs.data] at hd) hv
  nots := fun p t k hm w d hw hd ⟨v, hv⟩ => hs.nots p t k hm w v d hw (by rwa [hs.data] at hd) hv
/-- What is known of a value's constructor is so. -/
theorem known_ok (hs : State W c ρ σ) (hd : W.data t = some d) (ht : tagged d) (h : Same W t w v) (he : DEv K ρ e w) {k y}
    (hk : c.known t d e = some (k, y)) : Is d k w := hs.knows.known hs.kinds (by rwa [hs.data]) ht ⟨v, h⟩ he hk
/-- The name of a value whose constructor is known holds it. -/
theorem named_ok (hs : State W c ρ σ) (he : DEv K ρ e w) {k y} (hk : c.known t d e = some (k, some y)) : ∃ v, σ.lookup y = some v ∧ Same W t w v := by
  simp only [Cx.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
  obtain ⟨p, hp, hk⟩ := hk
  have hl := (key_look he hp).2
  split at hk
  · rename_i f hf
    split at hk
    case isFalse => cases hk
    rename_i e
    have hm := List.mem_of_find?_eq_some hf
    have e' := List.find?_some hf
    obtain ⟨q, t', k', y'⟩ := f
    cases hk
    simp at e' e; subst e' e
    exact hs.named _ _ _ _ hm _ hl
  · split at hk <;> cases hk

theorem learn'_ok (hs : State W c ρ σ) {e b} (h : Means K c ρ e (.bool b)) : State W (c.learn' b e) ρ σ := by
  have hk := hs.knows.learn' hs.kinds h
  exact { hs with
    facts := fun p t k y hm w v d hw hd hv => hk.facts p t k y hm w d hw ((hs.data t).trans hd) ⟨v, hv⟩
    named := fun p t k y hm => hs.named _ _ _ _ (learn'_named hm)
    still := fun p t k y hm => hs.still _ _ _ _ (learn'_named hm)
    nots := fun p t k hm w v d hw hd hv => hk.nots p t k hm w d hw ((hs.data t).trans hd) ⟨v, hv⟩ }
theorem learn_ok : ∀ {e : JE} {c : Cx} {b}, State W c ρ σ → DEv K ρ e (.bool b) → State W (c.learn b e) ρ σ
  | .and x y, c, b, hs, h => by
    cases b
    · simpa [Cx.learn] using hs
    · cases h with | andT h1 h2 => simpa [Cx.learn] using learn_ok (learn_ok hs h1) h2
  | .or x y, c, b, hs, h => by
    cases b
    · cases h with | orF h1 h2 => simpa [Cx.learn] using learn_ok (learn_ok hs h1) h2
    · simpa [Cx.learn] using hs
  | .not e, c, b, hs, h => by
    generalize hj : J.bool b = j at h
    cases h with | not h => cases hj; simpa only [Cx.learn, Bool.not_not] using learn_ok hs h
  | .var _, _, _, hs, h | .big .., _, _, hs, h | .num .., _, _, hs, h | .str _, _, _, hs, h | .bool _, _, _, hs, h | .null, _, _, hs, h | .obj .., _, _, hs, h
  | .arr _, _, _, hs, h | .spread .., _, _, hs, h | .mem .., _, _, hs, h | .idx .., _, _, hs, h | .cond .., _, _, hs, h | .call .., _, _, hs, h
  | .prim .., _, _, hs, h | .host .., _, _, hs, h | .isNull _, _, _, hs, h | .ncmp .., _, _, hs, h | .eqs .., _, _, hs, h => learn'_ok hs (norm_means h)

/-! ## Names given to copies -/

/-- `σ'` is `σ` with more variables, whose names aren't in `l`. -/
def More (l : List String) (σ σ' : Model.Env) : Prop := ∃ new : Model.Env, σ' = new ++ σ ∧ ∀ y ∈ new.map (·.1), y ∉ l
theorem More.refl {l} (σ : Model.Env) : More l σ σ := ⟨[], rfl, by simp⟩
theorem More.trans {l l' σ σ' σ''} (h : More l σ σ') (h' : More l' σ' σ'') (hl : ∀ y ∈ l, y ∈ l') : More l σ σ'' := by
  obtain ⟨a, rfl, ha⟩ := h; obtain ⟨b, rfl, hb⟩ := h'
  refine ⟨b ++ a, by simp, fun y hy => ?_⟩
  rw [List.map_append] at hy
  rcases List.mem_append.1 hy with hy | hy
  · exact fun h => hb y hy (hl y h)
  · exact ha y hy
theorem More.less {l l' σ σ'} (h : More l' σ σ') (hl : ∀ y ∈ l, y ∈ l') : More l σ σ' :=
  h.imp fun _ h => ⟨h.1, fun y hy hm => h.2 y hy (hl y hm)⟩
omit [JHost] in
theorem More.lookup {l σ σ'} (h : More l σ σ') {y} (hy : y ∈ l) : σ'.lookup y = σ.lookup y := by
  obtain ⟨new, rfl, hn⟩ := h
  have : new.lookup y = none := by
    rw [List.lookup_eq_none_iff]; intro p hp
    exact bne_iff_ne.2 fun e => hn p.1 (List.mem_map_of_mem hp) (e ▸ hy)
  rw [List.lookup_append, this]; rfl
/-- More variables change nothing that is known; their names are now in use. -/
theorem State.more (hs : State W c ρ σ) {l σ'} (h : More c.taken σ σ') (hl : ∀ y ∈ c.taken, y ∈ l) (hn : ∀ y ∈ σ'.map (·.1), y ∈ l) :
    State W { c with taken := l } ρ σ' := by
  have hc : ∀ t, ({ c with taken := l } : Cx).has t = c.has t := fun _ => rfl
  exact { hs with
    reserved := fun y hy => hl y (hs.reserved y hy)
    names := fun y hy => by
      refine ⟨hn y hy, fun hr => ?_⟩
      obtain ⟨new, rfl, ha⟩ := h
      rw [List.map_append] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ha y hy (hs.reserved y hr)
      · exact (hs.names y hy).2 hr
    bound := fun x y t hx h1 h2 => by rw [h.lookup (hs.used _ _ _ hx).1]; exact hs.bound x y t hx h1 h2
    used := fun x y t hx => ⟨hl y (hs.used _ _ _ hx).1, (hs.used _ _ _ hx).2⟩
    vars := fun x y t w hx hu hw => by rw [h.lookup (hs.used _ _ _ hx).1]; exact hs.vars x y t w hx hu hw
    named := fun p t k y hm w hw => by rw [h.lookup (hs.still _ _ _ _ hm).1]; exact hs.named p t k y hm w hw
    still := fun p t k y hm => ⟨hl y (hs.still _ _ _ _ hm).1, (hs.still _ _ _ _ hm).2⟩ }

end Leanto.Backend.Go.Tree
