import Leanto.Backend.Flow.Stmts
/-!
# Variables while statements run

For any language, by what its variables hold: `At` is what is so where statements are, and `After` what has changed when they end. Only
what a name holds is asked, not where: so a language whose blocks have variables of their own has to say no more than that a block
leaves what the names outside of it hold (`After.swap`).
-/
namespace Leanto.Backend.Flow
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree

abbrev Env (V : Type) := List (String × V)
/-- How code ends. -/
inductive Ctl (V : Type) where
  | next (σ : Env V) | ret (v : V) | cont (σ : Env V)
/-- What a `Cx` says of a whole file. -/
def Cx.fixed (c : Cx) : Cx := { c with vars := [], taken := [], unset := [], facts := [], nots := [] }

/-- What a language's code does, and how its values are those of the proved tree. -/
structure Side (V : Type) where
  Ev : Env V → X → V → Prop
  Run : Env V → List S → Ctl V → Prop
  nil : ∀ {σ}, Run σ [] (.next σ)
  app : ∀ {σ σ1 a b r}, Run σ a (.next σ1) → Run σ1 b r → Run σ (a ++ b) r
  /-- code that doesn't get to its end -/
  stop : ∀ {σ a b r}, Run σ a r → (∀ σ1, r ≠ .next σ1) → Run σ (a ++ b) r
  cont : ∀ {σ}, Run σ [.cont] (.cont σ)
  Same : Ty → J → V → Prop
  cx : Cx
  /-- the names that mean something else, which no variable has -/
  R : String → Prop
  kinds : Kinds cx.data fun t w => ∃ v, Same t w v
  /-- whether blocks have variables of their own, which have to be there to get a value -/
  own : Prop

variable {V : Type} {L : Side V} {N : Names} {K : Calls} {c c' c1 : Cx} {ρ ρ' ρ1 : JEnv} {σ σ' σ1 : Env V} {T t u : Ty} {w : J} {v : V} {x y : String}
  {S S1 l : List String} {G G1 : String → Bool} {last : Bool}

/-- `y` is a name of what `c` knows. -/
def Held (c : Cx) (y : String) : Prop := (∃ x t, c.vars.lookup x = some (y, t)) ∨ ∃ p t k, (p, t, k, some y) ∈ c.facts
/-- What `c` knows by the name `y` is so still, where the variables of `S` have new values. -/
def Kept (c : Cx) (S : List String) (ρ : JEnv) (y : String) : Prop :=
  (∃ x t, c.vars.lookup x = some (y, t)) ∨ ∃ p t k, (p, t, k, some y) ∈ c.facts ∧ ∃ x ∈ ρ.map (·.1), p.getLast? = some x ∧ x ∉ S
theorem Kept.held (h : Kept c S ρ y) : Held c y := h.imp id fun ⟨p, t, k, h, _⟩ => ⟨p, t, k, h⟩
/-- The names that `σ'` has and `σ` doesn't are of no matter to what is known. -/
def Grew (L : Side V) (c : Cx) (S : List String) (ρ : JEnv) (σ σ' : Env V) : Prop :=
  L.own → ∃ E, σ'.map (·.1) = E ++ σ.map (·.1) ∧ ∀ y ∈ E, ¬ Kept c S ρ y ∧ ¬ L.R y
theorem Grew.refl : Grew L c S ρ σ σ := fun _ => ⟨[], rfl, nofun⟩
structure Fit (L : Side V) (N : Names) : Prop where
  apart : ∀ x x' y t t', N.lookup x = some (y, t) → N.lookup x' = some (y, t') → x = x'
  clear : ∀ x y t, N.lookup x = some (y, t) → ¬ L.R y
structure At (L : Side V) (N : Names) (c : Cx) (ρ : JEnv) (σ : Env V) : Prop where
  fixed : Cx.fixed c = L.cx
  clear : ∀ y, L.R y → σ.lookup y = none
  vars : ∀ x y t w, c.vars.lookup x = some (y, t) → c.unset.contains x = false → ρ.lookup x = some w → ∃ v, σ.lookup y = some v ∧ L.Same t w v
  knows : Knows (fun t w => ∃ v, L.Same t w v) c ρ
  /-- a name for a value whose constructor is known holds that value; it is no variable's -/
  named : ∀ p t k y, (p, t, k, some y) ∈ c.facts → ∀ w, look ρ p = some w → ∃ v, σ.lookup y = some v ∧ L.Same t w v
  still : ∀ p t k y, (p, t, k, some y) ∈ c.facts → y ∈ c.taken ∧ ∀ x t', N.lookup x ≠ some (y, t')
  names : ∀ x y t, c.vars.lookup x = some (y, t) → ∃ t', N.lookup x = some (y, t')
  taken : L.own → (∀ y, L.R y → y ∈ c.taken) ∧ ∀ x y t, N.lookup x = some (y, t) → y ∈ c.taken
  bound : L.own → ∀ x y t, c.vars.lookup x = some (y, t) → (σ.lookup y).isSome
  once : (ρ.map (·.1)).Nodup
  only : ∀ x ∈ ρ.map (·.1), c.has x = true
/-- From `ρ` and `σ`, where `c` was known, to `ρ'` and `σ'`: no variable but those of `S` has a new value, and those of `G` have one. -/
structure After (L : Side V) (c : Cx) (S : List String) (G : String → Bool) (ρ : JEnv) (σ : Env V) (ρ' : JEnv) (σ' : Env V) : Prop where
  ext : ∃ E, ρ'.map (·.1) = E ++ ρ.map (·.1)
  once : (ρ'.map (·.1)).Nodup
  same : ∀ x ∈ ρ.map (·.1), x ∉ S → ρ'.lookup x = ρ.lookup x
  clear : ∀ y, L.R y → σ'.lookup y = none
  grew : Grew L c S ρ σ σ'
  still : ∀ p t k y, (p, t, k, some y) ∈ c.facts → (∃ x ∈ ρ.map (·.1), p.getLast? = some x ∧ x ∉ S) → σ'.lookup y = σ.lookup y
  bound : L.own → ∀ x y t, c.vars.lookup x = some (y, t) → (σ'.lookup y).isSome
  vals : ∀ x y t w, c.vars.lookup x = some (y, t) → (c.unset.contains x = false ∨ G x = true) → ρ'.lookup x = some w → ∃ v, σ'.lookup y = some v ∧ L.Same t w v
/-- How statements end in both; at the end of a loop's body, no `continue` is written. -/
inductive Ok (L : Side V) (T : Ty) (last : Bool) (c : Cx) (S : List String) (G : String → Bool) (ρ : JEnv) (σ : Env V) : Out → Ctl V → Prop where
  | ret {w : J} {v : V} : L.Same T w v → Ok L T last c S G ρ σ (.ret w) (.ret v)
  | next {ρ' : JEnv} {σ' : Env V} : After L c S G ρ σ ρ' σ' → Ok L T last c S G ρ σ (.next ρ') (.next σ')
  | cont {ρ' : JEnv} {σ' : Env V} : After L c S (fun _ => false) ρ σ ρ' σ' → Ok L T last c S G ρ σ (.cont ρ') (.cont σ')
  | last {ρ' : JEnv} {σ' : Env V} : last = true → After L c S (fun _ => false) ρ σ ρ' σ' → Ok L T last c S G ρ σ (.cont ρ') (.next σ')

theorem data_fixed (t : Ty) : (Cx.fixed c).data t = c.data t := by cases t <;> rfl
theorem At.data (hs : At L N c ρ σ) (t : Ty) : c.data t = L.cx.data t := by rw [← hs.fixed, data_fixed]
theorem At.kinds (hs : At L N c ρ σ) : Kinds c.data fun t w => ∃ v, L.Same t w v := by rw [show c.data = L.cx.data from funext hs.data]; exact L.kinds

/-! ## What is known -/

theorem learn_named : ∀ {e : JE} {c : Cx} {b}, Cx.fixed (c.learn b e) = Cx.fixed c ∧ (∀ f ∈ c.facts, f ∈ (c.learn b e).facts) ∧ ∀ p t k y, (p, t, k, some y) ∈ (c.learn b e).facts → (p, t, k, some y) ∈ c.facts
  | .and x y, c, b => by
    simp only [Cx.learn]; split
    · obtain ⟨a1, a2, a3⟩ := learn_named (e := y) (c := c.learn true x) (b := true); obtain ⟨b1, b2, b3⟩ := learn_named (e := x) (c := c) (b := true)
      exact ⟨a1.trans b1, fun f h => a2 f (b2 f h), fun p t k y h => b3 _ _ _ _ (a3 _ _ _ _ h)⟩
    · exact ⟨rfl, fun _ h => h, fun _ _ _ _ h => h⟩
  | .or x y, c, b => by
    simp only [Cx.learn]; split
    · exact ⟨rfl, fun _ h => h, fun _ _ _ _ h => h⟩
    · obtain ⟨a1, a2, a3⟩ := learn_named (e := y) (c := c.learn false x) (b := false); obtain ⟨b1, b2, b3⟩ := learn_named (e := x) (c := c) (b := false)
      exact ⟨a1.trans b1, fun f h => a2 f (b2 f h), fun p t k y h => b3 _ _ _ _ (a3 _ _ _ _ h)⟩
  | .not e, c, b => by simp only [Cx.learn]; exact learn_named (e := e)
  | .var _, _, _ | .big .., _, _ | .num .., _, _ | .str _, _, _ | .bool _, _, _ | .null, _, _ | .obj .., _, _
  | .arr _, _, _ | .spread .., _, _ | .mem .., _, _ | .idx .., _, _ | .cond .., _, _ | .call .., _, _
  | .prim .., _, _ | .host .., _, _ | .isNull _, _, _ | .ncmp .., _, _ | .eqs .., _, _ => ⟨rfl, fun _ h => List.mem_append_right _ h, fun _ _ _ _ h => learn'_named h⟩
section
variable [Lang] [JHost]
theorem learn_knows {P : Ty → J → Prop} : ∀ {e : JE} {c : Cx} {b}, Kinds c.data P → Knows P c ρ → DEv K ρ e (.bool b) → Knows P (c.learn b e) ρ
  | .and x y, c, b, hk, hs, h => by
    cases b
    · simpa [Cx.learn] using hs
    · cases h with | andT h1 h2 =>
      have e : (c.learn true x).data = c.data := funext fun t => by rw [← data_fixed, learn_named.1, data_fixed]
      simpa [Cx.learn] using learn_knows (by rw [e]; exact hk) (learn_knows hk hs h1) h2
  | .or x y, c, b, hk, hs, h => by
    cases b
    · cases h with | orF h1 h2 =>
      have e : (c.learn false x).data = c.data := funext fun t => by rw [← data_fixed, learn_named.1, data_fixed]
      simpa [Cx.learn] using learn_knows (by rw [e]; exact hk) (learn_knows hk hs h1) h2
    · simpa [Cx.learn] using hs
  | .not e, c, b, hk, hs, h => by
    generalize hj : J.bool b = j at h
    cases h with | not h => cases hj; simpa only [Cx.learn, Bool.not_not] using learn_knows hk hs h
  | .var _, _, _, hk, hs, h | .big .., _, _, hk, hs, h | .num .., _, _, hk, hs, h | .str _, _, _, hk, hs, h | .bool _, _, _, hk, hs, h | .null, _, _, hk, hs, h
  | .obj .., _, _, hk, hs, h | .arr _, _, _, hk, hs, h | .spread .., _, _, hk, hs, h | .mem .., _, _, hk, hs, h | .idx .., _, _, hk, hs, h | .cond .., _, _, hk, hs, h
  | .call .., _, _, hk, hs, h | .prim .., _, _, hk, hs, h | .host .., _, _, hk, hs, h | .isNull _, _, _, hk, hs, h | .ncmp .., _, _, hk, hs, h | .eqs .., _, _, hk, hs, h =>
    hs.learn' hk (norm_means h)
theorem At.learn (hs : At L N c ρ σ) {e : JE} {b} (h : DEv K ρ e (.bool b)) : At L N (c.learn b e) ρ σ := by
  obtain ⟨a, a', d⟩ := learn_rest (e := e) (c := c) (b := b)
  obtain ⟨f, _, g⟩ := learn_named (e := e) (c := c) (b := b)
  exact ⟨f.trans hs.fixed, hs.clear, by rw [a, d]; exact hs.vars, learn_knows hs.kinds hs.knows h, fun p t k y m => hs.named p t k y (g _ _ _ _ m),
    fun p t k y m => by rw [a']; exact hs.still p t k y (g _ _ _ _ m), by rw [a]; exact hs.names, by rw [a']; exact hs.taken, by rw [a]; exact hs.bound, hs.once,
    by unfold Cx.has; rw [a, d]; exact hs.only⟩
end

section
variable [Lang] [JHost]
/-- Tests that came out as said. -/
theorem At.learns : ∀ {qs : List (Bool × JE)} {c : Cx}, At L N c ρ σ → (∀ p ∈ qs, DEv K ρ p.2 (.bool p.1)) →
    let c' := qs.foldl (fun c (v, q) => c.learn v q) c
    At L N c' ρ σ ∧ c'.vars = c.vars ∧ c'.unset = c.unset ∧ ∀ f ∈ c.facts, f ∈ c'.facts
  | [], c, hs, _ => ⟨hs, rfl, rfl, fun _ h => h⟩
  | (b, q) :: qs, c, hs, h => by
    obtain ⟨a1, a2, a3, a4⟩ := At.learns (qs := qs) (hs.learn (h _ (.head _))) fun p hp => h p (.tail _ hp)
    obtain ⟨b1, _, b2⟩ := learn_rest (e := q) (c := c) (b := b)
    exact ⟨a1, a2.trans b1, a3.trans b2, fun f hf => a4 f (learn_named.2.1 f hf)⟩
/-- What a test says is about values that there are. -/
theorem At.told (hs : At L N c ρ σ) {q b} (h : DEv K ρ q (.bool b)) : ∀ e ∈ ((says b q).1 ++ (says b q).2).map (·.1), ∃ w, DEv K ρ e w := by
  intro e he
  obtain ⟨h1, h2⟩ := says_ok (c := c) h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨w, h, _⟩ := hs.kinds.tests (h1 p hp); exact ⟨w, h⟩
  · obtain ⟨w, h, _⟩ := hs.kinds.tests (h2 p hp); exact ⟨w, h⟩
end

/-! ## Other names -/

/-- What `σ'` holds for the names that are known is what `σ` holds. -/
theorem At.more (hs : At L N c ρ σ) {l : List String} (hl : ∀ y ∈ c.taken, y ∈ l) (h : ∀ y, Held c y → σ'.lookup y = σ.lookup y) (hc : ∀ y, L.R y → σ'.lookup y = none) :
    At L N { c with taken := l } ρ σ' :=
  { hs with
    clear := hc
    vars := fun x y t w a => by rw [h y (.inl ⟨x, t, a⟩)]; exact hs.vars x y t w a
    knows := ⟨hs.knows.facts, hs.knows.nots⟩
    named := fun p t k y m => by rw [h y (.inr ⟨p, t, k, m⟩)]; exact hs.named p t k y m
    still := fun p t k y m => ⟨hl y (hs.still p t k y m).1, (hs.still p t k y m).2⟩
    taken := fun hn => ⟨fun y h => hl y ((hs.taken hn).1 y h), fun x y t h => hl y ((hs.taken hn).2 x y t h)⟩
    bound := fun hb x y t a => by rw [h y (.inl ⟨x, t, a⟩)]; exact hs.bound hb x y t a }
theorem After.swap (h : After L c S G ρ σ ρ' σ1) (hn : ∀ y, Kept c S ρ y → σ'.lookup y = σ1.lookup y) (hc : ∀ y, L.R y → σ'.lookup y = none) (hg : Grew L c S ρ σ σ') :
    After L c S G ρ σ ρ' σ' :=
  { h with
    clear := hc
    grew := hg
    still := fun p t k y m a => by rw [hn y (.inr ⟨p, t, k, m, a⟩)]; exact h.still p t k y m a
    bound := fun hb x y t a => by rw [hn y (.inl ⟨x, t, a⟩)]; exact h.bound hb x y t a
    vals := fun x y t w a => by rw [hn y (.inl ⟨x, t, a⟩)]; exact h.vals x y t w a }

/-- Fewer names are in use than was said. -/
theorem At.less (h : At L N { c with taken := l } ρ σ) (hs : At L N c ρ σ') : At L N c ρ σ :=
  { h with taken := hs.taken, still := hs.still, knows := ⟨h.knows.facts, h.knows.nots⟩ }
/-- A value whose constructor is known gets a name. -/
theorem At.fact [Lang] [JHost] (hs : At L N c ρ σ) {e : JE} {p k} {d : Go.Data} (hy : ¬ Held c y) (hN : ∀ x t, N.lookup x ≠ some (y, t)) (hr : ¬ L.R y) (he : DEv K ρ e w) (hp : key e = some p)
    (hv : L.Same t w v) (hd : c.data t = some d) (hi : Is d k w) : At L N { c with facts := (p, t, k, some y) :: c.facts, taken := y :: c.taken } ρ ((y, v) :: σ) := by
  have hl := (key_look he hp).2
  have h1 := hs.more (σ' := (y, v) :: σ) (l := y :: c.taken) (fun _ h => .tail _ h) (fun z hz => look_cons_ne (by rintro rfl; exact hy hz)) fun z hz => by
    rw [look_cons_ne (by rintro rfl; exact hr hz)]; exact hs.clear z hz
  refine { h1 with knows := ⟨fun p' t' k' ns hm w' d' a b e' => ?_, h1.knows.nots⟩, named := fun p' t' k' y' hm w' a => ?_, still := fun p' t' k' y' hm => ?_ }
  · rcases List.mem_cons.1 hm with h | h
    · cases h; rw [hl] at a; cases a; rw [show c.data t = some d' from b] at hd; cases hd; exact hi
    · exact h1.knows.facts p' t' k' ns h w' d' a b e'
  · rcases List.mem_cons.1 hm with h | h
    · cases h; rw [hl] at a; cases a; exact ⟨v, look_cons_eq, hv⟩
    · exact h1.named p' t' k' y' h w' a
  · rcases List.mem_cons.1 hm with h | h
    · cases h; exact ⟨.head _, hN⟩
    · exact h1.still p' t' k' y' h

/-! ## A variable gets a value -/

theorem knows_over {P : Ty → J → Prop} (h : Knows P c ρ) (hd : ∀ t, c'.data t = c.data t) (S : String → Prop)
    (hf : ∀ f ∈ c'.facts, f ∈ c.facts ∧ ∀ z, f.1.getLast? = some z → ¬ S z) (hn : ∀ f ∈ c'.nots, f ∈ c.nots ∧ ∀ z, f.1.getLast? = some z → ¬ S z)
    (hl : ∀ z, ¬ S z → ρ'.lookup z = ρ.lookup z) : Knows P c' ρ' where
  facts := fun p t k ns hm w d a b e => by
    obtain ⟨h1, h2⟩ := hf _ hm
    rw [look_roots hl h2] at a; rw [hd] at b; exact h.facts p t k ns h1 w d a b e
  nots := fun p t k hm w d a b e => by
    obtain ⟨h1, h2⟩ := hn _ hm
    rw [look_roots hl h2] at a; rw [hd] at b; exact h.nots p t k h1 w d a b e
theorem forget_fact {β} {l : List (List String × β)} {f} (h : f ∈ l.filter (·.1.getLast? != some x)) : f ∈ l ∧ ∀ z, f.1.getLast? = some z → z ≠ x := by
  obtain ⟨a, b⟩ := List.mem_filter.1 h; exact ⟨a, fun z hz e => by simp [hz, e] at b⟩
/-- `x` gets a value, in both. -/
theorem At.put (hs : At L N c ρ σ) (hF : Fit L N) (hN : ∃ t', N.lookup x = some (y, t')) (hl : ∀ z, z ≠ x → ρ'.lookup z = ρ.lookup z)
    (h1 : (ρ'.map (·.1)).Nodup) (h2 : ∀ z ∈ ρ'.map (·.1), z = x ∨ z ∈ ρ.map (·.1)) (hw : Cx.fixed c' = Cx.fixed c) (hf : c'.facts = (c.forget x).facts) (hn : c'.nots = (c.forget x).nots)
    (ht : ∀ z ∈ c.taken, z ∈ c'.taken) (hv : ∀ z, z ≠ x → c'.vars.lookup z = c.vars.lookup z) (hx : c'.vars.lookup x = some (y, t)) (hu : ∀ z, z ≠ x → c'.unset.contains z = c.unset.contains z)
    (hy : c'.unset.contains x = false ∨ L.own → σ'.lookup y = some v) (ho : ∀ z, z ≠ y → σ'.lookup z = σ.lookup z) (hval : c'.unset.contains x = false → ∀ w, ρ'.lookup x = some w → L.Same t w v) : At L N c' ρ' σ' := by
  obtain ⟨tx, hN⟩ := hN
  have ne : ∀ {z y' t'}, z ≠ x → c.vars.lookup z = some (y', t') → y' ≠ y := by
    rintro z y' t' hz h rfl
    obtain ⟨_, h⟩ := hs.names _ _ _ h; exact hz (hF.apart _ _ _ _ _ h hN)
  have hf' : ∀ f ∈ c'.facts, f ∈ c.facts ∧ ∀ z, f.1.getLast? = some z → z ≠ x := fun f h => forget_fact (by rw [hf] at h; exact h)
  refine ⟨hw.trans hs.fixed, fun z hz => ?_, fun z y' t' w a b d => ?_, ?_, fun p t k z m w a => ?_, fun p t k z m => ?_, fun z y' t' a => ?_, fun hn => ?_, fun hb z y' t' a => ?_, h1, fun z hz => ?_⟩
  · rw [ho z (by rintro rfl; exact hF.clear _ _ _ hN hz)]; exact hs.clear z hz
  · by_cases hz : z = x
    · subst hz; rw [hx] at a; cases a; exact ⟨v, hy (.inl b), hval b w d⟩
    · rw [hv z hz] at a; rw [hl z hz] at d; rw [ho _ (ne hz a)]; exact hs.vars z y' t' w a ((hu z hz).symm.trans b) d
  · exact knows_over hs.knows (fun t => by rw [← data_fixed, hw, data_fixed]) (· = x) hf' (fun f h => forget_fact (by rw [hn] at h; exact h)) hl
  · obtain ⟨m, r⟩ := hf' _ m
    rw [look_roots (S := (· = x)) hl r] at a
    rw [ho z fun e => (hs.still p t k z m).2 x tx (e ▸ hN)]; exact hs.named p t k z m w a
  · obtain ⟨a, b⟩ := hs.still p t k z (hf' _ m).1; exact ⟨ht z a, b⟩
  · by_cases hz : z = x
    · subst hz; rw [hx] at a; cases a; exact ⟨_, hN⟩
    · rw [hv z hz] at a; exact hs.names _ _ _ a
  · exact ⟨fun y h => ht y ((hs.taken hn).1 y h), fun x y t h => ht y ((hs.taken hn).2 x y t h)⟩
  · by_cases e : y' = y
    · rw [e, hy (.inr hb)]; rfl
    · by_cases hz : z = x
      · subst hz; rw [hx] at a; cases a; exact absurd rfl e
      · rw [hv z hz] at a; rw [ho _ e]; exact hs.bound hb _ _ _ a
  · unfold Cx.has; by_cases e : z = x
    · subst e; rw [hx]; rfl
    · rw [hv z e, hu z e]; exact hs.only z ((h2 z hz).resolve_left e)

/-! ## What has changed -/

theorem After.refl (hs : At L N c ρ σ) (hG : ∀ x, G x = true → c.unset.contains x = false) : After L c S G ρ σ ρ σ :=
  ⟨⟨[], rfl⟩, hs.once, fun _ _ _ => rfl, hs.clear, .refl, fun _ _ _ _ _ _ => rfl, hs.bound, fun x y t w a b d => hs.vars x y t w a (b.elim id (hG x)) d⟩
/-- The variables of a block end with it. -/
theorem After.pop (h : After L c S G ρ σ ρ' σ') : After L c S G ρ σ (Verification.pop ρ ρ') σ' := by
  obtain ⟨p1, p2, p3⟩ := jpop h.ext h.once
  exact { h with
    ext := ⟨[], by rw [p1]; rfl⟩, once := p2, same := fun x hx hS => by rw [p3 x hx]; exact h.same x hx hS
    vals := fun x y t w a b d => h.vals x y t w a b (by rw [← p3 x (by rw [← p1]; exact in_vnames.2 (by rw [d]; rfl))]; exact d) }
/-- `c1` knows, in `ρ1` and `σ1`, all that is asked of `c`, where `S` is of what is after both. -/
structure Under (L : Side V) (c c1 : Cx) (S : List String) (ρ : JEnv) (σ : Env V) (ρ1 : JEnv) (σ1 : Env V) : Prop where
  ext : ∃ E, ρ1.map (·.1) = E ++ ρ.map (·.1)
  look : ∀ x ∈ ρ.map (·.1), x ∉ S → ρ1.lookup x = ρ.lookup x
  vars : ∀ x p, c.vars.lookup x = some p → c1.vars.lookup x = some p
  facts : ∀ p t k y, (p, t, k, some y) ∈ c.facts → (∃ x ∈ ρ.map (·.1), p.getLast? = some x ∧ x ∉ S) → (p, t, k, some y) ∈ c1.facts ∧ σ1.lookup y = σ.lookup y
  unset : ∀ x, (c.vars.lookup x).isSome → c.unset.contains x = false → c1.unset.contains x = false
  grew : Grew L c S ρ σ σ1
theorem After.back (h : After L c1 S1 G1 ρ1 σ1 ρ' σ') (hu : Under L c c1 S ρ σ ρ1 σ1) (hS : ∀ x ∈ ρ.map (·.1), x ∈ S1 → x ∈ S)
    (hG : ∀ x, (c.vars.lookup x).isSome → G x = true → c1.unset.contains x = false ∨ G1 x = true) : After L c S G ρ σ ρ' σ' := by
  obtain ⟨E, e⟩ := hu.ext; obtain ⟨F, f⟩ := h.ext
  have mem : ∀ x ∈ ρ.map (·.1), x ∈ ρ1.map (·.1) := fun x hx => by rw [e]; exact List.mem_append_right _ hx
  refine ⟨⟨F ++ E, by rw [f, e, List.append_assoc]⟩, h.once, fun x hx hs => by rw [h.same x (mem x hx) fun a => hs (hS x hx a), hu.look x hx hs], h.clear, ?_, ?_,
    fun hb x y t a => h.bound hb x y t (hu.vars _ _ a), fun x y t w a b d => h.vals x y t w (hu.vars _ _ a) ?_ d⟩
  · intro o
    obtain ⟨A, a, ha⟩ := hu.grew o; obtain ⟨B, b, hb⟩ := h.grew o
    refine ⟨B ++ A, by rw [b, a, List.append_assoc], fun y hy => (List.mem_append.1 hy).elim (fun hy => ⟨fun hk => (hb y hy).1 ?_, (hb y hy).2⟩) (ha y)⟩
    rcases hk with ⟨x, t, h⟩ | ⟨p, t, k, h, x, hx, hp, hs⟩
    · exact .inl ⟨x, t, hu.vars _ _ h⟩
    · exact .inr ⟨p, t, k, (hu.facts p t k y h ⟨x, hx, hp, hs⟩).1, x, mem x hx, hp, fun a => hs (hS x hx a)⟩
  · rintro p t k y m ⟨x, hx, hp, hs⟩
    obtain ⟨a, b⟩ := hu.facts p t k y m ⟨x, hx, hp, hs⟩
    rw [h.still p t k y a ⟨x, mem x hx, hp, fun a => hs (hS x hx a)⟩, b]
  · have : (c.vars.lookup x).isSome := by rw [a]; rfl
    exact b.elim (fun b => .inl (hu.unset x this b)) (hG x this)
theorem Ok.back {o r} (h : Ok L T last c1 S1 G1 ρ1 σ1 o r) (hu : Under L c c1 S ρ σ ρ1 σ1) (hS : ∀ x ∈ ρ.map (·.1), x ∈ S1 → x ∈ S)
    (hG : ∀ x, (c.vars.lookup x).isSome → G x = true → c1.unset.contains x = false ∨ G1 x = true) : Ok L T last c S G ρ σ o r := by
  cases h with
  | ret h => exact .ret h
  | next h => exact .next (h.back hu hS hG)
  | cont h => exact .cont (h.back hu hS fun _ _ => nofun)
  | last e h => exact .last e (h.back hu hS fun _ _ => nofun)
/-- What is known more, and names that were added, are of no matter where statements end. -/
theorem Ok.same {o r} (h : Ok L T last c1 S G ρ σ1 o r) (hv : c1.vars = c.vars) (hu : c1.unset = c.unset) (hf : ∀ f ∈ c.facts, f ∈ c1.facts) (hn : ∀ y, Held c y → σ1.lookup y = σ.lookup y) (hg : Grew L c S ρ σ σ1) :
    Ok L T last c S G ρ σ o r :=
  h.back ⟨⟨[], rfl⟩, fun _ _ _ => rfl, fun _ _ h => by rw [hv]; exact h, fun p t k y m _ => ⟨hf _ m, hn y (.inr ⟨p, t, k, m⟩)⟩, fun _ _ h => by rw [hu]; exact h, hg⟩ (fun _ _ h => h) fun _ _ h => .inr h
/-- Another end of the same code, where the variables hold the same. -/
def Swap (L : Side V) (c : Cx) (S : List String) (ρ : JEnv) (σ σ1 σ2 : Env V) : Prop :=
  (∀ y, Kept c S ρ y → σ2.lookup y = σ1.lookup y) ∧ (∀ y, L.R y → σ2.lookup y = none) ∧ Grew L c S ρ σ σ2
theorem Ok.swap {o r r'} (h : Ok L T last c S G ρ σ o r) (hr : ∀ v, r = .ret v → r' = .ret v)
    (hs : ∀ σ1, (∀ y, L.R y → σ1.lookup y = none) → Grew L c S ρ σ σ1 → (r = .next σ1 → ∃ σ2, r' = .next σ2 ∧ Swap L c S ρ σ σ1 σ2) ∧ (r = .cont σ1 → ∃ σ2, r' = .cont σ2 ∧ Swap L c S ρ σ σ1 σ2)) :
    Ok L T last c S G ρ σ o r' := by
  cases h with
  | ret h => rw [hr _ rfl]; exact .ret h
  | next h => obtain ⟨_, rfl, a, b, d⟩ := (hs _ h.clear h.grew).1 rfl; exact .next (h.swap a b d)
  | cont h => obtain ⟨_, rfl, a, b, d⟩ := (hs _ h.clear h.grew).2 rfl; exact .cont (h.swap a b d)
  | last l h => obtain ⟨_, rfl, a, b, d⟩ := (hs _ h.clear h.grew).1 rfl; exact .last l (h.swap a b d)

/-- What is known where statements have been: `c1` says no more than `c` does of what they didn't change. -/
structure Less (c c1 : Cx) (S : List String) (G : String → Bool) : Prop where
  fixed : Cx.fixed c1 = Cx.fixed c
  vars : c1.vars = c.vars
  taken : ∀ y ∈ c.taken, y ∈ c1.taken
  has : ∀ x, c.has x = true → c1.has x = true
  unset : ∀ x, (c.vars.lookup x).isSome → c1.unset.contains x = false → c.unset.contains x = false ∨ G x = true
  facts : ∀ f ∈ c1.facts, f ∈ c.facts ∧ ∀ x, f.1.getLast? = some x → x ∉ S
  nots : ∀ f ∈ c1.nots, f ∈ c.nots ∧ ∀ x, f.1.getLast? = some x → x ∉ S
theorem root_in : ∀ {p : List String} {w}, look ρ p = some w → ∃ x, p.getLast? = some x ∧ x ∈ ρ.map (·.1)
  | [], _, h => by cases h
  | [x], w, h => ⟨x, rfl, in_vnames.2 (by rw [show ρ.lookup x = some w from h]; rfl)⟩
  | f :: g :: p, w, h => by
    rw [look_cons (by simp)] at h
    obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, a, b⟩ := root_in h; exact ⟨x, by rwa [List.getLast?_cons_cons], b⟩
/-- The state after statements whose own variables have ended in the proved tree. -/
theorem After.at (hs : At L N c ρ σ) (h : After L c S G ρ σ ρ' σ') (he : ρ'.map (·.1) = ρ.map (·.1)) (hl : Less c c1 S G) : At L N c1 ρ' σ' := by
  have roots : ∀ z, ¬ z ∈ S → ρ'.lookup z = ρ.lookup z := fun z hz => by
    by_cases hm : z ∈ ρ.map (·.1)
    · exact h.same z hm hz
    · rw [look_none hm, look_none (by rw [he]; exact hm)]
  refine ⟨hl.fixed.trans hs.fixed, h.clear, ?_, ?_, fun p t k y m w a => ?_, fun p t k y m => ?_, by rw [hl.vars]; exact hs.names, fun hn => ?_, by rw [hl.vars]; exact h.bound, h.once,
    fun x hx => hl.has x (hs.only x (he ▸ hx))⟩
  · intro x y t w a b d; rw [hl.vars] at a; exact h.vals x y t w a (hl.unset x (by rw [a]; rfl) b) d
  · exact knows_over hs.knows (fun t => by rw [← data_fixed, hl.fixed, data_fixed]) (· ∈ S) hl.facts hl.nots roots
  · obtain ⟨m, r⟩ := hl.facts _ m
    rw [look_roots (S := (· ∈ S)) roots r] at a
    obtain ⟨x, hx, hm⟩ := root_in a
    rw [h.still p t k y m ⟨x, hm, hx, r x hx⟩]; exact hs.named p t k y m w a
  · obtain ⟨a, b⟩ := hs.still p t k y (hl.facts _ m).1; exact ⟨hl.taken y a, b⟩
  · exact ⟨fun y h => hl.taken y ((hs.taken hn).1 y h), fun x y t h => hl.taken y ((hs.taken hn).2 x y t h)⟩

end Leanto.Backend.Flow
