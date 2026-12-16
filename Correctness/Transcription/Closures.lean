import Correctness.Target.TS.IRInv

/-!
# Link 1: the evaluator's loops over a closure

The evaluator runs a primitive that takes a function (`list_map`,
`list_foldl`, `list_filter`, `list_all`, …; Leanto/IR/EvalPrim.lean) as a
monadic loop that applies the closure to each element. When each application
returns the encoding of a Lean function's value, the loop returns the
encoding of the Lean operation's: these lemmas, by induction on the list,
for `mapM`, `foldlM` and the flags `decideAll` gives `filter`.
-/

namespace Correctness.Transcription

open Leanto.IR Leanto.IR.Eval Correctness.Eval

/-- A `mapM` whose step returns the encoding of `g`'s value returns the
encodings of `List.map g`. -/
theorem mapM_enc_run {α β γ : Type} {p : Program} (F : Val → EvalM γ) (e1 : α → Val) (e2 : β → γ)
    (g : α → β) (hF : ∀ y s v s', runM (F (e1 y)) p s = .ok (v, s') → v = e2 (g y)) :
    ∀ (l : List α) (s : EvalState) (vs : List γ) (s' : EvalState),
      runM ((l.map e1).mapM F) p s = .ok (vs, s') → vs = (l.map g).map e2
  | [], s, vs, s', h => by
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | y :: l, s, vs, s', h => by
    rw [List.map_cons, List.mapM_cons] at h
    obtain ⟨v, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨vs', s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
    rw [hF y s v s1 h1, mapM_enc_run F e1 e2 g hF l s1 vs' _ h3]
    rfl

/-- A `foldlM` whose step returns the encoding of `g`'s value returns the
encoding of `List.foldl g`. -/
theorem foldlM_enc_run {α β : Type} {p : Program} (F : Val → Val → EvalM Val) (e0 : β → Val)
    (e1 : α → Val) (g : β → α → β)
    (hF : ∀ acc y s v s', runM (F (e0 acc) (e1 y)) p s = .ok (v, s') → v = e0 (g acc y)) :
    ∀ (l : List α) (i : β) (s : EvalState) (v : Val) (s' : EvalState),
      runM ((l.map e1).foldlM F (e0 i)) p s = .ok (v, s') → v = e0 (l.foldl g i)
  | [], i, s, v, s', h => by
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | y :: l, i, s, v, s', h => by
    rw [List.map_cons, List.foldlM_cons] at h
    obtain ⟨w, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    rw [hF i y s w s1 h1] at h2
    exact foldlM_enc_run F e0 e1 g hF l (g i y) s1 v s' h2

/-- The elements whose flag is `true`, with the flags `List.map g` gives, are
`List.filter g`'s. -/
theorem zip_filter_map {α : Type} (e : α → Val) (g : α → Bool) :
    ∀ l : List α, (((l.map e).zip (l.map g)).filter (·.2)).map (·.1) = (l.filter g).map e
  | [] => rfl
  | y :: l => by
    cases hy : g y <;> simp [hy, zip_filter_map e g l]

/-- The options `List.map g` gives, with their payloads encoded, keep after
`filterMap id` the encodings of `List.filterMap g`'s. -/
theorem filterMap_enc {α β γ : Type} (e : β → γ) (g : α → Option β) :
    ∀ l : List α, ((l.map g).map (Option.map e)).filterMap id = (l.filterMap g).map e
  | [] => rfl
  | y :: l => by
    have ih := filterMap_enc e g l
    cases hy : g y <;>
      simp only [List.map_cons, List.filterMap_cons, hy, Option.map_none, Option.map_some, id, ih]

/-- `Array.foldl` between `s` and `e` is the evaluator's fold over
`(xs.toList.drop s).take (e - s)`. -/
theorem array_foldl_eq {α β : Type} (g : β → α → β) (i : β) (xs : Array α) (s e : Nat) :
    xs.foldl g i s e = ((xs.toList.drop s).take (e - s)).foldl g i := by
  rw [Array.foldl_eq_foldl_extract, ← Array.foldl_toList, Array.toList_extract, List.extract_eq_take_drop]

/-- `Array.modify` in range is the evaluator's `set!` of the new element. -/
theorem array_modify_map {α γ : Type} (e : α → γ) (xs : Array α) (k : Nat) (f : α → α) (h : k < xs.size) :
    (xs.map e).set! k (e (f xs[k])) = (xs.modify k f).map e := by
  rw [Array.set!_eq_setIfInBounds]
  apply Array.ext
  · simp
  · intro j h1 h2
    rw [Array.getElem_setIfInBounds, Array.getElem_map, Array.getElem_map, Array.getElem_modify]
    by_cases hj : k = j
    · subst hj; simp
    · simp [hj]
    · simpa using h2

/-- `Array.modify` out of range changes nothing, as in the evaluator. -/
theorem array_modify_out {α : Type} (xs : Array α) (k : Nat) (f : α → α) (h : ¬ k < xs.size) :
    xs.modify k f = xs := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp [Array.getElem_modify]; intro; omega

/-- `Array.any` between `s` and `e` is `List.any` of the evaluator's slice. -/
theorem array_any_eq {α : Type} (p : α → Bool) (xs : Array α) (s e : Nat) :
    xs.any p s e = ((xs.toList.drop s).take (e - s)).any p := by
  apply Bool.eq_iff_iff.mpr
  rw [Array.any_iff_exists, List.any_eq_true]
  constructor
  · rintro ⟨i, h1, h2, h3, h4⟩
    refine ⟨xs[i], ?_, h4⟩
    rw [List.mem_iff_getElem]
    refine ⟨i - s, ?_, ?_⟩
    · simp; omega
    · simp; congr 1; omega
  · rintro ⟨x, hx, hp⟩
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp at hj
    refine ⟨s + j, by omega, by omega, by omega, ?_⟩
    simpa using hp

/-- `Array.all` between `s` and `e` is `List.all` of the evaluator's slice. -/
theorem array_all_eq {α : Type} (p : α → Bool) (xs : Array α) (s e : Nat) :
    xs.all p s e = ((xs.toList.drop s).take (e - s)).all p := by
  apply Bool.eq_iff_iff.mpr
  rw [Array.all_iff_forall, List.all_eq_true]
  constructor
  · intro h x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp at hj
    simpa using h (s + j) (by omega) ⟨by omega, by omega⟩
  · intro h i hi ⟨h1, h2⟩
    have := h xs[i] (by
      rw [List.mem_iff_getElem]
      refine ⟨i - s, ?_, ?_⟩
      · simp; omega
      · simp; congr 1; omega)
    exact this

end Correctness.Transcription
