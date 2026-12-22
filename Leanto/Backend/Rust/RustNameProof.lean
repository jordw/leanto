import Leanto.Backend.Rust.RustOpProof
import Leanto.Backend.Rust.RustFrame
/-!
# `if let`: a test that also names the fields

What the test says, the names that the pattern gives, and those of them that are left out because nothing uses them.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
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
  have hnk : (ns.map (·.1)).Nodup := h1 ▸ ((W.fine hs.ok hd).names k fs (lookup_mem hl)).1
  refine { hs with reserved := ?_, bound := ?_, used := ?_, vars := ?_, facts := ?_, named := ?_, still := ?_ }
  · intro y hy; have := hs.reserved y hy; exact ⟨h4 _ this.1, by rw [old y this.1]; exact this.2⟩
  · intro x y t h; have := hs.bound x y t h; rw [old y (hs.used x y t h)]; exact this
  · intro x y t h; exact h4 _ (hs.used x y t h)
  · intro x y t w h hu hl'
    obtain ⟨v, a, b⟩ := hs.vars x y t w h hu hl'
    exact ⟨v, by rw [old y (hs.used x y t h)]; exact a, b⟩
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
      exact ⟨u, j, v', a1, a2, by rw [old y (hs.still _ _ _ _ hm f y (lookup_mem hy)).1]; exact a3, a4⟩
  · intro p' t' k' ns' hm f y hy
    rcases List.mem_cons.1 hm with e | hm
    · cases e
      have hy := List.mem_map_of_mem (f := (·.2)) hy
      exact ⟨(h3 _ hy).2, fun x t' h => (h3 _ hy).1 (hs.used _ _ _ h)⟩
    · have := hs.still _ _ _ _ hm f y hy; exact ⟨h4 _ this.1, this.2⟩

/-! ## Names that nothing uses -/

omit [JHost] in
theorem evals_there {D : List String} {σ σ' : Model.Env} {x v} (hf : Free D (uses · x)) (rel : Rel D σ σ') (h : Evals M σ x v) : Evals M σ' x v := by
  obtain ⟨n, h⟩ := h; exact ⟨n, fun i hi => there hf rel (h i hi)⟩
omit [JHost] in
theorem unused_rel {ns : List (String × String)} {u : String → Bool} : ∀ l : List (String × String), (∀ p ∈ l, p ∈ ns) →
    Rel ((ns.filter fun f => !u f.2).map (·.2)) (binds W v l) (binds W v (l.filter fun f => u f.2))
  | [], _ => rfl
  | p :: l, hl => by
    have ih := unused_rel (u := u) l fun q hq => hl q (.tail _ hq)
    cases hu : u p.2
    · have : ((ns.filter fun f => !u f.2).map (·.2)).contains p.2 = true :=
        List.contains_iff_mem.2 (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hl p (.head _), by simp [hu]⟩, rfl⟩)
      rw [List.filter_cons, ite_eq_right (by simp [hu]), Rel, ← ih]
      simp only [keep, binds, List.map_cons, List.filter_cons, this]; rfl
    · rw [List.filter_cons, ite_eq_left hu]; exact ih.cons
/-- The names that `x` doesn't mention may go. -/
theorem drop_unused {ns : List (String × String)} {x v'} (h : Evals M (binds W v ns ++ σ) x v') :
    Evals M (binds W v (ns.filter fun f => uses f.2 x) ++ σ) x v' := by
  refine evals_there (D := (ns.filter fun f => !uses f.2 x).map (·.2)) (fun y hy => ?_) (.append (unused_rel (u := (uses · x)) ns fun _ h => h) .refl) h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 hy)
  simpa using (List.mem_filter.1 hp).2

end Leanto.Backend.Rust.Tree
