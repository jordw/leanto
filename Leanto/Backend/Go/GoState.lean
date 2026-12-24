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
  /-- No variable of Go's has a name that means something else. -/
  names : ∀ y ∈ σ.map (·.1), y ∉ W.reserved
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

omit [JHost] in
theorem State.data (hs : State W c ρ σ) (t : Ty) : c.data t = W.data t := by rw [← hs.w]; cases t <;> rfl
omit [JHost] in
theorem State.unbound (hs : State W c ρ σ) {y} (hy : y ∈ W.reserved) : σ.lookup y = none := by
  rw [List.lookup_eq_none_iff]; intro p hp
  exact bne_iff_ne.2 fun e => hs.names p.1 (List.mem_map_of_mem hp) (e ▸ hy)
omit [JHost] in
/-- No option is the value itself. -/
theorem State.noOpt (hs : State W c ρ σ) : ∀ t d, c.data t = some d → d.shape ≠ .opt := by
  intro t d hd e
  rw [hs.data] at hd
  have F := W.fine hs.ok hd
  unfold Tree.W.data at hd; split at hd <;> try cases hd
  have h := hs.ok
  simp only [Tree.W.ok, Bool.and_eq_true] at h
  have h := List.all_eq_true.1 (by first | exact h.2 | exact h) _ (Table.mem hd)
  simp only [Tree.W.okData, Bool.and_eq_true] at h
  have hk : plain d := by simp [plain]; have := F.shape; simp_all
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
omit [JHost] in
theorem State.kinds (hs : State W c ρ σ) : Kinds c.data (Typed W) where
  tag := fun ⟨_, h⟩ hd hw ho => .inl <| tag_tagged hs.ok h (by rwa [hs.data] at hd) hw ho
  one := fun ⟨_, h⟩ hd ht => is_one hs.ok h (by rwa [hs.data] at hd) ht
omit [JHost] in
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
    have hm := List.mem_of_find?_eq_some hf
    have e' := List.find?_some hf
    obtain ⟨q, t', k', y'⟩ := f
    cases hk
    simp at e'; obtain ⟨rfl, rfl⟩ := e'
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
omit [JHost] in
theorem More.refl {l} (σ : Model.Env) : More l σ σ := ⟨[], rfl, by simp⟩
omit [JHost] in
theorem More.trans {l l' σ σ' σ''} (h : More l σ σ') (h' : More l' σ' σ'') (hl : ∀ y ∈ l, y ∈ l') : More l σ σ'' := by
  obtain ⟨a, rfl, ha⟩ := h; obtain ⟨b, rfl, hb⟩ := h'
  refine ⟨b ++ a, by simp, fun y hy => ?_⟩
  rw [List.map_append] at hy
  rcases List.mem_append.1 hy with hy | hy
  · exact fun h => hb y hy (hl y h)
  · exact ha y hy
omit [JHost] in
theorem More.less {l l' σ σ'} (h : More l' σ σ') (hl : ∀ y ∈ l, y ∈ l') : More l σ σ' :=
  h.imp fun _ h => ⟨h.1, fun y hy hm => h.2 y hy (hl y hm)⟩
omit [JHost] in
theorem More.lookup {l σ σ'} (h : More l σ σ') {y} (hy : y ∈ l) : σ'.lookup y = σ.lookup y := by
  obtain ⟨new, rfl, hn⟩ := h
  have : new.lookup y = none := by
    rw [List.lookup_eq_none_iff]; intro p hp
    exact bne_iff_ne.2 fun e => hn p.1 (List.mem_map_of_mem hp) (e ▸ hy)
  rw [List.lookup_append, this]; rfl
omit [JHost] in
/-- More variables change nothing that is known. -/
theorem State.more (hs : State W c ρ σ) {σ'} (h : More c.taken σ σ') : State W c ρ σ' :=
  { hs with
    names := fun y hy hr => by
      obtain ⟨new, rfl, ha⟩ := h
      rw [List.map_append] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ha y hy (hs.reserved y hr)
      · exact hs.names y hy hr
    vars := fun x y t w hx hu hw => by rw [h.lookup (hs.used _ _ _ hx).1]; exact hs.vars x y t w hx hu hw
    named := fun p t k y hm w hw => by rw [h.lookup (hs.still _ _ _ _ hm).1]; exact hs.named p t k y hm w hw }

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
