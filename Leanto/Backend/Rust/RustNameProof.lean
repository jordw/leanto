import Leanto.Backend.Rust.RustOpProof
/-!
# `if let`: a test that also names the fields

What the test says, the names that the pattern gives, and those of them that are left out because nothing uses them.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Read Model
attribute [local instance] rustLang

variable [JHost] {W : W} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {d : Data} {e : JE} {w : J} {v : Val}

/-! ## The test -/

/-- `q` tells whether constructor `k` made `x`, for `yes` it did. -/
theorem test_ok (hs : State W c ρ σ) {q x k b yes} (hq : Means K c ρ q (.bool b)) (h : c.test q = some (x, k, yes)) :
    ∃ w, DEv K ρ x w ∧ ∀ t d v, ty c x = some t → W.data t = some d → Same W t w v → tagged d ∧ (Is d k w ↔ b = yes) := by
  have hT : ∃ e0 s y b', Tests K c ρ e0 s b' ∧ (b' = true ↔ b = y) ∧ (key e0).isSome ∧ (do
      let d ← (ty c e0).bind c.data
      let fs ← d.ctors.lookup s
      match d.ctors with
      | [a, b] => if fs.isEmpty then some (e0, if a.1 == s then b.1 else a.1, !y) else some (e0, s, y)
      | _ => some (e0, s, y)) = some (x, k, yes) := by
    unfold Cx.test at h
    split at h
    · rename_i e s
      split at h
      · rename_i hk
        refine ⟨e, s, true, b, ?_, Iff.rfl, hk, h⟩
        rcases hq with hq | ⟨_, _, _, e, ht, e'⟩ | ⟨_, _, _, e, _⟩
        · exact .tag hq
        · cases e; cases e'; exact ht
        · cases e
      · cases h
    · rename_i e s
      split at h
      · rename_i hk
        rcases hq with hq | ⟨_, _, _, e, ht, e'⟩ | ⟨_, _, b', e, ht, e'⟩
        · generalize hj : J.bool b = j at hq
          cases hq with | not hq =>
          rename_i b'
          cases hj
          exact ⟨e, s, false, b', .tag hq, by cases b' <;> simp, hk, h⟩
        · cases e
        · cases e; cases e'; exact ⟨_, s, false, b', ht, by cases b' <;> simp, hk, h⟩
      · cases h
    · cases h
  obtain ⟨e0, s, y, b', hT, hb, _, h⟩ := hT
  obtain ⟨w, hw, ht⟩ := tests_ok hs hT
  have hx : x = e0 := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h <;> (try split at h) <;> cases h <;> rfl
  subst hx
  refine ⟨w, hw, fun t d v h1 h2 h3 => ?_⟩
  obtain ⟨tg, hi⟩ := ht t v d h2 h3 (fun t' e => by rw [h1] at e; cases e; rfl)
  refine ⟨tg, ?_⟩
  simp only [h1, hs.data, h2, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨fs, hl, h⟩ := h
  have same : Is d s w ↔ b = y := hi.symm.trans hb
  split at h
  · rename_i a a' hc
    split at h
    · cases h
      obtain ⟨k0, hk0, i0, u0⟩ := is_one hs.ok h3 h2 tg
      have hn := (W.fine hs.ok h2).ctors
      have hm := List.mem_map_of_mem (f := (·.1)) (lookup_mem hl)
      rw [hc] at hn hm hk0 u0; simp at hn hm hk0 u0
      have flip : ∀ k', (k' = a.1 ∨ k' = a'.1) → k' ≠ s → (Is d k' w ↔ ¬ Is d s w) := by
        intro k' h1 h2
        constructor
        · intro i j
          have e1 : k' = k0 := by rcases h1 with rfl | rfl; exact u0.1 i; exact u0.2 i
          have e2 : s = k0 := by rcases hm with rfl | rfl; exact u0.1 j; exact u0.2 j
          exact h2 (e1.trans e2.symm)
        · intro j
          have : k0 ≠ s := fun e => j (e ▸ i0)
          have : k' = k0 := by
            rcases h1 with rfl | rfl <;> rcases hm with rfl | rfl <;> rcases hk0 with rfl | rfl <;> simp_all
          exact this ▸ i0
      have fin : ¬ Is d s w ↔ b = !y := by rw [same]; cases b <;> cases y <;> simp
      split
      · rename_i e; have e := eq_of_beq e
        exact (flip _ (.inr rfl) (by rw [← e]; exact fun h => hn h.symm)).trans fin
      · rename_i e; exact (flip _ (.inl rfl) (by simpa using e)).trans fin
    · cases h; exact same
  · cases h; exact same

/-! ## The names -/

/-- What `Cx.name` does with the fields `l`. -/
def namesOf (free : List String → String → String) (hint : String → String) : List (String × Ty) → List String → List (String × String) × List String
  | [], tk => ([], tk)
  | (f, _) :: l, tk => let r := namesOf free hint l (free tk (hint f) :: tk); ((f, free tk (hint f)) :: r.1, r.2)
omit [JHost] in
theorem name_fold {free hint} : ∀ {l : List (String × Ty)} {fs tk}, l.foldl (fun (p : List (String × String) × List String) (q : String × Ty) =>
      (p.1 ++ [(q.1, free p.2 (hint q.1))], free p.2 (hint q.1) :: p.2)) (fs, tk) = (fs ++ (namesOf free hint l tk).1, (namesOf free hint l tk).2)
  | [], fs, tk => by simp [namesOf]
  | (f, u) :: l, fs, tk => by rw [List.foldl_cons, name_fold]; simp [namesOf]
omit [JHost] in
theorem names_ok {free hint} (hf : ∀ l x, free l x ∉ l) : ∀ {l : List (String × Ty)} {tk}, (namesOf free hint l tk).1.map (·.1) = l.map (·.1) ∧
    ((namesOf free hint l tk).1.map (·.2)).Nodup ∧ (∀ y ∈ (namesOf free hint l tk).1.map (·.2), y ∉ tk ∧ y ∈ (namesOf free hint l tk).2) ∧
    ∀ y ∈ tk, y ∈ (namesOf free hint l tk).2
  | [], tk => by simp [namesOf]
  | (f, u) :: l, tk => by
    obtain ⟨h1, h2, h3, h4⟩ := names_ok hf (free := free) (hint := hint) (l := l) (tk := free tk (hint f) :: tk)
    refine ⟨by simp [namesOf, h1], ?_, ?_, ?_⟩
    · simp only [namesOf, List.map_cons, List.nodup_cons]
      exact ⟨fun h => (h3 _ h).1 (.head _), h2⟩
    · intro y hy
      simp only [namesOf, List.map_cons, List.mem_cons] at hy ⊢
      rcases hy with rfl | hy
      · exact ⟨hf _ _, h4 _ (.head _)⟩
      · exact ⟨fun h => (h3 _ hy).1 (.tail _ h), (h3 _ hy).2⟩
    · intro y hy; exact h4 _ (.tail _ hy)

def hintOf (d : Data) (e : JE) (f : String) : String :=
  if d.kind != .opt then f else match e with | .mem _ g => if g == "val" then "value" else g | _ => "value"
/-- What the names are, and what is in the state where they stand. -/
theorem name_eq (hs : State W c ρ σ) {k ns c'} (h : c.name e k = some (ns, d, c')) :
    ∃ t p fs tk, ty c e = some t ∧ W.data t = some d ∧ key e = some p ∧ d.ctors.lookup k = some fs ∧
      c' = { c with facts := (p, t, k, some ns) :: c.facts, taken := tk } ∧
      ns.map (·.1) = fs.map (·.1) ∧ (ns.map (·.2)).Nodup ∧ (∀ y ∈ ns.map (·.2), y ∉ c.taken ∧ y ∈ tk) ∧ ∀ y ∈ c.taken, y ∈ tk := by
  simp only [Cx.name, Option.bind_eq_bind, Option.bind_eq_some_iff, hs.data] at h
  obtain ⟨t, ht, d', hd, p, hp, fs, hl, h⟩ := h
  generalize hz : List.foldl _ _ _ = z at h
  have hz := hz.symm.trans (name_fold (free := c.free) (hint := hintOf d' e))
  subst hz
  simp only [Option.some.injEq, Prod.mk.injEq, List.nil_append] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨t, p, fs, _, ht, hd, hp, hl, rfl, names_ok hs.free⟩

omit [JHost] in
theorem lookup_append {α} {a b : List (String × α)} {x} : (a ++ b).lookup x = (a.lookup x).or (b.lookup x) := by
  induction a with
  | nil => rfl
  | cons p a ih => simp only [List.cons_append, List.lookup]; split <;> simp [ih]
omit [JHost] in
theorem binds_names {ns} : (binds W v ns).map (·.1) = ns.map (·.2) := by simp [binds]
omit [JHost] in
theorem binds_none {ns : List (String × String)} {y} (h : y ∉ ns.map (·.2)) : (binds W v ns).lookup y = none := by
  rw [List.lookup_eq_none_iff]; intro p hp
  exact bne_iff_ne.2 fun e => h (e ▸ binds_names (W := W) (v := v) ▸ List.mem_map_of_mem (f := (·.1)) hp)
omit [JHost] in
theorem binds_get {ns : List (String × String)} {f y} (hn : (ns.map (·.2)).Nodup) (h : (f, y) ∈ ns) : (binds W v ns).lookup y = some (W.at v f) :=
  lookup_of_mem (by rw [binds_names]; exact hn) (List.mem_map.2 ⟨_, h, rfl⟩)

/-- The state where the pattern's names stand. -/
theorem name_state (hs : State W c ρ σ) {k ns c'} (h : c.name e k = some (ns, d, c')) (he : DEv K ρ e w) (ht : ty c e = some t)
    (hw : Same W t w v) (tg : tagged d) (hi : Is d k w) : State W c' ρ (binds W v ns ++ σ) := by
  obtain ⟨t', p, fs, tk, ht', hd, hp, hl, rfl, h1, h2, h3, h4⟩ := name_eq hs h
  rw [ht] at ht'; cases ht'
  have hlook := (key_look he hp).2
  have old : ∀ y ∈ c.taken, (binds W v ns ++ σ).lookup y = σ.lookup y := by
    intro y hy
    rw [lookup_append, binds_none fun h => (h3 y h).1 hy]; rfl
  have oldS : ∀ y, (σ.lookup y).isSome → (binds W v ns ++ σ).lookup y = σ.lookup y := fun y h => old y (hs.taken y h)
  have hnk : (ns.map (·.1)).Nodup := h1 ▸ ((W.fine hs.ok hd).names k fs (lookup_mem hl)).1
  refine { hs with taken := ?_, reserved := ?_, bound := ?_, vars := ?_, facts := ?_, named := ?_, still := ?_ }
  · intro y hy
    rw [lookup_append] at hy
    by_cases hy' : y ∈ ns.map (·.2)
    · exact (h3 y hy').2
    · rw [binds_none hy'] at hy; exact h4 _ (hs.taken y hy)
  · intro y hy; have := hs.reserved y hy; exact ⟨h4 _ this.1, by rw [old y this.1]; exact this.2⟩
  · intro x y t h; have := hs.bound x y t h; rw [oldS y this]; exact this
  · intro x y t w h hu hl'
    obtain ⟨v, a, b⟩ := hs.vars x y t w h hu hl'
    exact ⟨v, by rw [oldS y (by simp [a])]; exact a, b⟩
  · intro p' t' k' ns' hm w' v' d' hw' hd' hv'
    rcases List.mem_cons.1 hm with e | hm
    · cases e; rw [hlook] at hw'; cases hw'; rw [hd] at hd'; cases hd'; exact hi
    · exact hs.facts _ _ _ _ hm _ _ _ hw' hd' hv'
  · intro p' t' k' ns' hm w' d' hw' hd'
    rcases List.mem_cons.1 hm with e | hm
    · cases e; rw [hlook] at hw'; cases hw'; rw [hd] at hd'; cases hd'
      intro fs' hl' f y hy
      rw [hl] at hl'; cases hl'
      have hm := lookup_mem hy
      obtain ⟨⟨f', u⟩, hq, e⟩ := List.mem_map.1 (h1 ▸ List.mem_map_of_mem (f := (·.1)) hm : f ∈ fs.map (·.1))
      dsimp only at e; subst e
      have hf := lookup_of_mem ((W.fine hs.ok hd).names k fs (lookup_mem hl)).1 hq
      obtain ⟨j, h5, h6⟩ := field_at hs.ok hw hd tg hl hi hf
      exact ⟨u, j, _, hf, h5, by rw [lookup_append, binds_get h2 hm]; rfl, h6⟩
    · intro fs' hl' f y hy
      obtain ⟨u, j, v', a1, a2, a3, a4⟩ := hs.named _ _ _ _ hm _ _ hw' hd' fs' hl' f y hy
      exact ⟨u, j, v', a1, a2, by rw [oldS y (by simp [a3])]; exact a3, a4⟩
  · intro p' t' k' ns' hm f y hy
    rcases List.mem_cons.1 hm with e | hm
    · cases e
      have hy := List.mem_map_of_mem (f := (·.2)) hy
      exact ⟨(h3 _ hy).2, fun x t' h => (h3 _ hy).1 (hs.taken _ (hs.bound _ _ _ h))⟩
    · have := hs.still _ _ _ _ hm f y hy; exact ⟨h4 _ this.1, this.2⟩

/-! ## Names that nothing uses -/

omit [JHost] in
theorem keep_all {D : List String} : ∀ {σ : Model.Env}, (∀ y ∈ σ.map (·.1), D.contains y = false) → keep D σ = σ
  | [], _ => rfl
  | p :: σ, h => by
    have h1 := h p.1 (.head _)
    simp only [keep, List.filter_cons, h1, Bool.not_false, ite_true]
    exact congrArg _ (keep_all fun y hy => h y (.tail _ hy))
omit [JHost] in
theorem in_env {σ : Model.Env} {y} (h : y ∈ σ.map (·.1)) : (σ.lookup y).isSome := by
  cases e : σ.lookup y with
  | some => rfl
  | none =>
    rw [List.lookup_eq_none_iff] at e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    have := e p hp; simp at this
/-- `x` gives `v` where the names `new` stand as well. -/
def Within (M : Module) (new σ : Model.Env) (x : RE) (v : Val) : Prop := ∃ n, ∀ i, n ≤ i → ∃ σ1, eval i M (new ++ σ) x = some (.val v σ1) ∧ pop σ σ1 = σ
omit [JHost] in
theorem pop_append {a σ : Model.Env} : pop σ (a ++ σ) = σ := by simp [Model.pop]
/-- The names that `x` doesn't mention may go. -/
theorem drop_unused {ns : List (String × String)} {x v'} (h : Evals M (binds W v ns ++ σ) x v') (hn : ∀ y ∈ ns.map (·.2), σ.lookup y = none) :
    Within M (binds W v (ns.filter fun f => uses f.2 x)) σ x v' := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, fun i hi => ?_⟩
  let D := (ns.filter fun f => !uses f.2 x).map (·.2)
  have mem : ∀ y, D.contains y = true ↔ y ∈ ns.map (·.2) ∧ uses y x = false := by
    intro y; simp only [D, List.contains_iff_mem, List.mem_map, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro ⟨p, ⟨a, b⟩, rfl⟩; exact ⟨⟨p, a, rfl⟩, b⟩
    · rintro ⟨⟨p, a, rfl⟩, b⟩; exact ⟨p, ⟨a, b⟩, rfl⟩
  have hσ : ∀ y ∈ σ.map (·.1), D.contains y = false := by
    intro y hy; cases e : D.contains y
    · rfl
    · have := hn y ((mem y).1 e).1; have h' := in_env hy; rw [this] at h'; cases h'
  have rel : Rel D (binds W v ns ++ σ) (binds W v (ns.filter fun f => uses f.2 x) ++ σ) := by
    refine .append ?_ .refl
    have all : ∀ l : List (String × String), (∀ p ∈ l, p ∈ ns) → keep D (binds W v l) = keep D (binds W v (l.filter fun f => uses f.2 x)) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons p l ih =>
        intro hl
        have ih := ih fun q hq => hl q (.tail _ hq)
        cases hu : uses p.2 x
        · have : D.contains p.2 = true := (mem _).2 ⟨List.mem_map_of_mem (f := (·.2)) (hl p (.head _)), hu⟩
          rw [List.filter_cons, ite_eq_right (by simp [hu]), ← ih]
          simp only [keep, binds, List.map_cons, List.filter_cons, this]; rfl
        · rw [List.filter_cons, ite_eq_left hu]
          simp only [keep, binds, List.map_cons, List.filter_cons] at ih ⊢
          rw [ih]
    exact all ns fun _ h => h
  obtain ⟨r', h1, h2⟩ := (blind M i).eval _ _ x rel (fun y hy => ((mem y).1 hy).2) _ (h i hi)
  cases h2 with | @val _ _ σ1 h2 =>
  refine ⟨σ1, h1, ?_⟩
  have e' : Ext σ σ1 := Ext.append.trans h2.ext'
  have := Rel.pop (.refl (σ := σ)) h2.rel .append e'
  rw [pop_append, Rel, keep_all hσ, keep_all] at this
  · exact this.symm
  · intro y hy; have hh := names_pop e'; unfold names at hh; rw [hh] at hy; exact hσ y hy
omit [JHost] in
theorem ev_ifLet' {p x a b new w} (h : Evals M σ x v) (hr : Pat.run v p = some (some new)) (hw : Within M new σ a w) :
    Evals M σ (.ifLet p x (one a) (some (one b))) w := by
  refine ev_step (andV h (k := fun n v σ => (Pat.run v p).bind fun
      | some new => (Model.block n M (new ++ σ) (one a)).map (·.leave σ) | none => Model.block n M σ (one b)) ?_)
    fun _ => by rw [eval]; exact next_same fun v _ => congrArg _ (funext fun r => by cases r <;> rfl)
  obtain ⟨n, hw⟩ := hw
  refine ⟨n + 2, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  obtain ⟨σ1, h1, h2⟩ := hw i (by omega)
  dsimp only; rw [hr]; dsimp only [Option.bind]
  rw [one, Model.block, Model.stmts, h1]
  have : pop σ (pop (new ++ σ) σ1) = σ := by
    refine Eq.trans ?_ h2
    simp only [Model.pop, List.drop_drop, List.length_drop, List.length_append]
    congr 1; omega
  simp only [Option.map_some, Ctl.leave, this]

end Leanto.Backend.Rust.Tree
