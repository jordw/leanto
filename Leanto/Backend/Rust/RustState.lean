import Leanto.Backend.Rust.RustData
/-!
# What is known where an expression is

`State`: the variables of the proved tree and of Rust hold the same values, and what a `Cx` says of the constructors of values is
so. `norm` keeps what an expression means, and `learn` what is known.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Read Model

attribute [local instance] rustLang

/-! ## The state -/

/-- What `ns` names are the fields of `w`, which constructor `k` made. -/
def Named (W : W) (d : Data) (σ : Model.Env) (k : String) (w : J) (ns : List (String × String)) : Prop :=
  ∀ fs, d.ctors.lookup k = some fs → ∀ f y, ns.lookup f = some y → ∃ u j v, fs.lookup f = some u ∧ part f w = some j ∧ σ.lookup y = some v ∧ Same W u j v

structure State (W : W) (c : Cx) (ρ : JEnv) (σ : Model.Env) : Prop where
  w : c.w = W
  ok : W.ok = true
  free : ∀ l x, c.free l x ∉ l
  reserved : ∀ y ∈ W.reserved, y ∈ c.taken ∧ σ.lookup y = none
  bound : ∀ x y t, c.vars.lookup x = some (y, t) → (σ.lookup y).isSome
  used : ∀ x y t, c.vars.lookup x = some (y, t) → y ∈ c.taken
  /-- No variable of the proved tree hides another, and each is declared in Rust or will be. -/
  once : (ρ.map (·.1)).Nodup
  only : ∀ x ∈ ρ.map (·.1), c.has x = true
  apart : ∀ x x' y t t', c.vars.lookup x = some (y, t) → c.vars.lookup x' = some (y, t') → x = x'
  /-- The variables of the proved tree and of Rust hold the same values. -/
  vars : ∀ x y t w, c.vars.lookup x = some (y, t) → c.unset.contains x = false → ρ.lookup x = some w → ∃ v, σ.lookup y = some v ∧ Same W t w v
  facts : ∀ p t k ns, (p, t, k, ns) ∈ c.facts → ∀ w v d, look ρ p = some w → W.data t = some d → Same W t w v →
    Is d k w
  named : ∀ p t k ns, (p, t, k, some ns) ∈ c.facts → ∀ w d, look ρ p = some w → W.data t = some d → Named W d σ k w ns
  /-- (No name that a pattern gave is a variable's, so none changes.) -/
  still : ∀ p t k ns, (p, t, k, some ns) ∈ c.facts → ∀ f y, (f, y) ∈ ns → y ∈ c.taken ∧ ∀ x t', c.vars.lookup x ≠ some (y, t')
  nots : ∀ p t k, (p, t, k) ∈ c.nots → ∀ w v d, look ρ p = some w → W.data t = some d → Same W t w v → ¬ Is d k w

variable [JHost] {W : W} {K : Calls} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {d : Data} {e : JE} {w : J} {v : Val}

omit [JHost] in
theorem State.data (hs : State W c ρ σ) (t : Ty) : c.data t = W.data t := by rw [← hs.w]; cases t <;> rfl
omit [JHost] in
/-- No option is the value itself. -/
theorem State.noOpt (hs : State W c ρ σ) : ∀ t d, c.data t = some d → d.shape ≠ .opt := by
  intro t d hd e
  rw [hs.data] at hd
  have F := W.fine hs.ok hd
  unfold Tree.W.data at hd; split at hd <;> try cases hd
  have h := hs.ok
  simp only [Tree.W.ok] at h
  have h := List.all_eq_true.1 (by first | exact h.2 | exact h) _ (Table.mem hd)
  simp only [Tree.W.okData, Bool.and_eq_true] at h
  have hk : plain d := by simp [plain]; have := F.shape; simp_all [plain]
  revert h; rw [e]; cases hk' : d.kind <;> simp_all [plain]


omit [JHost] in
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
  by_cases hk'' : d.kind = .map
  · exfalso
    rcases same_map hW h hd hk'' with ⟨rfl, _⟩ | ⟨n, k, fs, _, _, hc, rfl, _⟩
    · cases hw
    · cases hw; rw [zip_none (F.names k fs (by simp [hc])).2.2] at ho; cases ho
  have hp : plain d := ⟨hk, hk', hk''⟩
  refine ⟨hp, ?_⟩
  by_cases hb : t = boolTy
  · subst hb; obtain ⟨b, rfl, _⟩ := same_boolTy hW h; cases hw
  rcases same_plain h hd hp hb with ⟨_, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨k, fs, _, _, _, hc, _, rfl, _⟩ | ⟨_, _, _, _, e, _⟩
  · cases hw
  · cases hw
  · cases hw; rw [zip_none (F.names k fs (by simp [hc])).2.2] at ho; cases ho
  · exact e
/-- What the proofs of Known.lean ask of values. -/
def Typed (W : Tree.W) (t : Ty) (w : J) : Prop := ∃ v, Same W t w v
omit [JHost] in
theorem State.kinds (hs : State W c ρ σ) : Kinds c.data (Typed W) where
  tag := fun ⟨_, h⟩ hd hw ho => .inl <| tag_tagged hs.ok h (by rwa [hs.data] at hd) hw ho
  one := fun ⟨_, h⟩ hd ht => is_one hs.ok h (by rwa [hs.data] at hd) ht
omit [JHost] in
theorem State.knows (hs : State W c ρ σ) : Knows (Typed W) c ρ where
  facts := fun p t k ns hm w d hw hd ⟨v, hv⟩ => hs.facts p t k ns hm w v d hw (by rwa [hs.data] at hd) hv
  nots := fun p t k hm w d hw hd ⟨v, hv⟩ => hs.nots p t k hm w v d hw (by rwa [hs.data] at hd) hv
/-- What is known of a value's constructor is so. -/
theorem known_ok (hs : State W c ρ σ) (hd : W.data t = some d) (ht : tagged d) (h : Same W t w v) (he : DEv K ρ e w) {k ns}
    (hk : c.known t d e = some (k, ns)) : Is d k w := hs.knows.known hs.kinds (by rwa [hs.data]) ht ⟨v, h⟩ he hk
theorem tests_ok (hs : State W c ρ σ) {e0 s b} (h : Tests K c ρ e0 s b) :
    ∃ w, DEv K ρ e0 w ∧ ∀ t v d, W.data t = some d → Same W t w v → (∀ t', ty c e0 = some t' → t' = t) → tagged d ∧ (b = true ↔ Is d s w) := by
  obtain ⟨w, h1, h2⟩ := hs.kinds.tests h
  exact ⟨w, h1, fun t v d hd hv ht => h2 t d (by rwa [hs.data]) ⟨v, hv⟩ ht fun h => absurd h (hs.noOpt t d (by rwa [hs.data]))⟩

/-- What a name is that a pattern gave a field. -/
theorem named_ok (hs : State W c ρ σ) (hd : W.data t = some d) (he : DEv K ρ e w) {k ns} (hk : c.known t d e = some (k, some ns)) : Named W d σ k w ns := by
  simp only [Cx.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
  obtain ⟨p, hp, hk⟩ := hk
  have hl := (key_look he hp).2
  split at hk
  · rename_i f hf
    have hm := List.mem_of_find?_eq_some hf
    have e' := List.find?_some hf
    obtain ⟨q, t', k', ns'⟩ := f
    cases hk
    simp at e'; obtain ⟨rfl, rfl⟩ := e'
    exact hs.named _ _ _ _ hm _ _ hl hd
  · split at hk <;> cases hk

theorem learn'_ok (hs : State W c ρ σ) {e b} (h : Means K c ρ e (.bool b)) : State W (c.learn' b e) ρ σ := by
  have hk := hs.knows.learn' hs.kinds h
  exact { hs with
    facts := fun p t k ns hm w v d hw hd hv => hk.facts p t k ns hm w d hw ((hs.data t).trans hd) ⟨v, hv⟩
    named := fun p t k ns hm => hs.named _ _ _ _ (learn'_named hm)
    still := fun p t k ns hm => hs.still _ _ _ _ (learn'_named hm)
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

end Leanto.Backend.Rust.Tree
