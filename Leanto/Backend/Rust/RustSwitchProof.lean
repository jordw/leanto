import Leanto.Backend.Rust.RustBranchProof
/-!
# `switch` does what the proved tree's does

It is a `match`, some of whose arms are written together or left to the last one. Each arm that the value fits does what the
case does (`Good`), so whichever comes first is right.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Read (RE St B Pat blockLike)
open Model
attribute [local instance] rustLang

/-! ## What agrees mentions the same variables -/

section
variable (z : String)
mutual
theorem uses_agrees : ∀ (y : RE) (x : RE), agrees x y = true → uses z x = uses z y
  | .un o b, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h
    · simp only [uses]; exact uses_agrees b x h
    · split at h <;> first | cases h; done | skip
      simp only [Bool.and_eq_true] at h; simp only [uses]; exact uses_agrees b _ h.2
  | .method b m fs, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h
    · rename_i hk; simp only [Bool.and_eq_true, List.isEmpty_iff] at hk
      simp only [uses, hk.2, usesL, Bool.or_false]; exact uses_agrees b x h
    · split at h <;> first | cases h; done | skip
      simp only [Bool.and_eq_true] at h; simp only [uses, uses_agrees b _ h.1.2, usesL_agrees fs _ h.2]
  | .path q, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    rw [of_decide_eq_true h]
  | .int .., x, h | .chr _, x, h | .str _, x, h | .unreachable, x, h | .cont, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | simp only [uses]
  | .bin o b b', x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [Bool.and_eq_true] at h; simp only [uses, uses_agrees b _ h.1.2, uses_agrees b' _ h.2]
  | .cast b _, x, h | .field b _, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [Bool.and_eq_true] at h; simp only [uses, uses_agrees b _ h.2]
  | .isMatch b _, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [Bool.and_eq_true] at h; simp only [uses, uses_agrees b _ h.1]
  | .call g fs, x, h => by
    rw [agrees.eq_def] at h
    split at h <;> first | cases h; done | skip
    all_goals (rename_i e; cases e)
    all_goals (split at h <;> first | cases h; done | skip)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [uses, h.1, usesL_agrees fs _ h.2]
  | .index b j, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [Bool.and_eq_true] at h; simp only [uses, uses_agrees b _ h.1, uses_agrees j _ h.2]
  | .tuple fs, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [uses]; exact usesL_agrees fs _ h
  | .struct _ fs b, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [Bool.and_eq_true] at h; simp only [uses, usesF_agrees fs _ h.1.2, usesO_agrees b _ h.2]
  | .ifE q b c, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [Bool.and_eq_true] at h; simp only [uses, uses_agrees q _ h.1.1, usesB_agrees b _ h.1.2, usesE_agrees c _ h.2]
  | .ifLet _ e b c, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [Bool.and_eq_true] at h; simp only [uses, uses_agrees e _ h.1.1.2, usesB_agrees b _ h.1.2, usesE_agrees c _ h.2]
  | .matchE b bs, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [Bool.and_eq_true] at h; simp only [uses, uses_agrees b _ h.1, usesA_agrees bs _ h.2]
  | .block (.mk ss e), x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h
    · simp only [uses]; exact usesB_agrees (.mk ss e) _ h
    · split at h <;> first | cases h; done | skip
      · rename_i e'; cases e'
        have := uses_agrees _ _ h; simp only [uses, usesB, usesS, usesO, Bool.false_or] at this ⊢; exact this
      · rename_i e'; cases e'
        simp only [uses, usesB, usesS, uses1, usesO, Bool.or_false]; exact uses_agrees _ _ h
    · split at h <;> first | cases h; done | skip
      rename_i e'; cases e'
      simp only [uses, usesB, usesS, usesO, Bool.false_or]; exact uses_agrees _ x h
  | .ret b, x, h => by
    rw [agrees.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [uses]; exact uses_agrees b _ h
theorem usesL_agrees : ∀ (ys xs : List RE), agreesL xs ys = true → usesL z xs = usesL z ys
  | [], xs, h => by rw [agreesL.eq_def] at h; simp only [List.isEmpty_iff] at h; rw [h]
  | y :: ys, [], h => by rw [agreesL.eq_def] at h; cases h
  | y :: ys, x :: xs, h => by
    rw [agreesL.eq_def] at h; simp only [Bool.and_eq_true] at h; simp only [usesL, uses_agrees y x h.1, usesL_agrees ys xs h.2]
theorem usesF_agrees : ∀ (ys xs : List (String × RE)), agreesF xs ys = true → usesF z xs = usesF z ys
  | [], xs, h => by rw [agreesF.eq_def] at h; simp only [List.isEmpty_iff] at h; rw [h]
  | (_, y) :: ys, [], h => by rw [agreesF.eq_def] at h; cases h
  | (_, y) :: ys, (_, x) :: xs, h => by
    rw [agreesF.eq_def] at h; simp only [Bool.and_eq_true] at h; simp only [usesF, uses_agrees y x h.1.2, usesF_agrees ys xs h.2]
theorem usesO_agrees : ∀ (y x : Option RE), agreesO x y = true → usesO z x = usesO z y
  | none, x, h => by rw [agreesO.eq_def] at h; simp only [Option.isNone_iff_eq_none] at h; rw [h]
  | some y, none, h => by rw [agreesO.eq_def] at h; cases h
  | some y, some x, h => by rw [agreesO.eq_def] at h; simp only [usesO]; exact uses_agrees y x h
theorem usesE_agrees : ∀ (y x : Option B), agreesE x y = true → usesE z x = usesE z y
  | none, x, h => by rw [agreesE.eq_def] at h; simp only [Option.isNone_iff_eq_none] at h; rw [h]
  | some y, none, h => by rw [agreesE.eq_def] at h; cases h
  | some y, some x, h => by rw [agreesE.eq_def] at h; simp only [usesE]; exact usesB_agrees y x h
theorem usesA_agrees : ∀ (ys xs : List (List Pat × RE)), agreesA xs ys = true → usesA z xs = usesA z ys
  | [], xs, h => by rw [agreesA.eq_def] at h; simp only [List.isEmpty_iff] at h; rw [h]
  | (_, y) :: ys, [], h => by rw [agreesA.eq_def] at h; cases h
  | (_, y) :: ys, (_, x) :: xs, h => by
    rw [agreesA.eq_def] at h; simp only [Bool.and_eq_true] at h; simp only [usesA, uses_agrees y x h.1.2, usesA_agrees ys xs h.2]
theorem usesB_agrees : ∀ (y x : B), agreesB x y = true → usesB z x = usesB z y
  | .mk ts f, .mk ss e, h => by
    rw [agreesB.eq_def] at h; simp only [Bool.and_eq_true] at h; simp only [usesB, usesS_agrees ts ss h.1, usesO_agrees f e h.2]
theorem usesS_agrees : ∀ (ys xs : List St), agreesS xs ys = true → usesS z xs = usesS z ys
  | [], xs, h => by rw [agreesS.eq_def] at h; simp only [List.isEmpty_iff] at h; rw [h]
  | y :: ys, [], h => by rw [agreesS.eq_def] at h; cases h
  | y :: ys, x :: xs, h => by
    rw [agreesS.eq_def] at h; simp only [Bool.and_eq_true] at h; simp only [usesS, uses1_agrees y x h.1, usesS_agrees ys xs h.2]
theorem uses1_agrees : ∀ (y x : St), agrees1 x y = true → uses1 z x = uses1 z y
  | .letS _ _ f, x, h => by
    rw [agrees1.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [Bool.and_eq_true] at h; simp only [uses1]; exact usesO_agrees f _ h.2
  | .letElse _ f c, x, h => by
    rw [agrees1.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [Bool.and_eq_true] at h; simp only [uses1, uses_agrees f _ h.1.2, usesB_agrees c _ h.2]
  | .assign _ f, x, h => by
    rw [agrees1.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; simp only [uses1, h.1, uses_agrees f _ h.2]
  | .run f, x, h => by
    rw [agrees1.eq_def] at h; dsimp only at h
    split at h <;> first | cases h; done | skip
    simp only [uses1]; exact uses_agrees f _ h
end
end

/-! ## Arms -/

section
variable {M : Module} {σ : Model.Env} {v : Val} {Q Qi : Ctl → Prop} {D : List String}

theorem runs_agree {a b : B} (h : agreesB a b = true) (hr : Runs M σ a Q) : Runs M σ b Q := by
  obtain ⟨r, hr, hq⟩ := hr; obtain ⟨n, hn⟩ := fuel hr
  cases a with | mk ss e => cases b with | mk ts f =>
  rw [agreesB.eq_def] at h; simp only [Bool.and_eq_true] at h
  exact ⟨r, stmts_agree n ss ts e f h.1 h.2 hn, hq⟩

abbrev Group := List Pat × B × Bool
/-- If `v` fits, what is asked is done. -/
structure Good' (M : Module) (σ : Model.Env) (v : Val) (Qi : Ctl → Prop) (D : List String) (g : Group) : Prop where
  total : anyPat v g.1 ≠ none
  right : ∀ new, anyPat v g.1 = some (some new) → (g.2.2 = false → new = []) ∧ (Free D (usesB · g.2.1) → Runs M (new ++ σ) g.2.1 Qi)
def Hit (v : Val) (g : Group) : Prop := ∃ new, anyPat v g.1 = some (some new)
theorem any_append {ps qs : List Pat} : anyPat v (ps ++ qs) = match anyPat v ps with | some none => anyPat v qs | r => r := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, anyPat]
    cases Pat.run v p with
    | none => rfl
    | some o => cases o with | none => exact ih | some => rfl
def mergeStep (gs : List Group) (a : Group) : List Group :=
  if !a.2.2 && gs.any (fun g => !g.2.2 && Model.agreesB g.2.1 a.2.1) then
    gs.map fun g => if !g.2.2 && Model.agreesB g.2.1 a.2.1 then (g.1 ++ a.1, a.2.1, false) else g
  else gs ++ [a]
theorem mergeStep_ok {gs a} (h : ∀ g ∈ gs, Good' M σ v Qi D g) (ha : Good' M σ v Qi D a) :
    (∀ g ∈ mergeStep gs a, Good' M σ v Qi D g) ∧ ((∃ g ∈ gs, Hit v g) ∨ Hit v a → ∃ g ∈ mergeStep gs a, Hit v g) := by
  unfold mergeStep; split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hc
    obtain ⟨hn, g0, hg0, hf0, he0⟩ := hc
    constructor
    · intro g hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      split
      · rename_i hc'; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc'
        obtain ⟨t, r⟩ := h g' hg'
        obtain ⟨t', r'⟩ := ha
        constructor
        · dsimp only; rw [any_append]; split; exact t'; exact t
        · intro new hnew
          dsimp only at hnew ⊢; rw [any_append] at hnew
          split at hnew
          · obtain ⟨a1, a2⟩ := r' new hnew; exact ⟨fun _ => a1 hn, a2⟩
          · obtain ⟨a1, a2⟩ := r new hnew
            exact ⟨fun _ => a1 hc'.1, fun hf => runs_agree hc'.2 (a2 fun x hx => (usesB_agrees x _ _ hc'.2).trans (hf x hx))⟩
      · exact h g' hg'
    · rintro (⟨g, hg, new, hh⟩ | ⟨new, hh⟩)
      · refine ⟨_, List.mem_map_of_mem hg, ?_⟩
        split
        · exact ⟨new, by dsimp only; rw [any_append, hh]⟩
        · exact ⟨new, hh⟩
      · refine ⟨_, List.mem_map_of_mem hg0, ?_⟩
        rw [ite_eq_left (by simp [hf0, he0])]
        have := (h g0 hg0).total
        cases e : anyPat v g0.1 with
        | none => exact absurd e this
        | some o => cases o with
          | none => exact ⟨new, by dsimp only; rw [any_append, e]; exact hh⟩
          | some new' => exact ⟨new', by dsimp only; rw [any_append, e]⟩
  · constructor
    · intro g hg; rcases List.mem_append.1 hg with hg | hg
      · exact h g hg
      · rw [List.mem_singleton.1 hg]; exact ha
    · rintro (⟨g, hg, hh⟩ | hh)
      · exact ⟨g, List.mem_append_left _ hg, hh⟩
      · exact ⟨a, by simp, hh⟩
theorem merge_ok : ∀ {as gs : List Group}, (∀ g ∈ gs, Good' M σ v Qi D g) → (∀ g ∈ as, Good' M σ v Qi D g) →
    (∀ g ∈ as.foldl mergeStep gs, Good' M σ v Qi D g) ∧ ((∃ g ∈ gs, Hit v g) ∨ (∃ g ∈ as, Hit v g) → ∃ g ∈ as.foldl mergeStep gs, Hit v g)
  | [], gs, h, _ => ⟨h, fun h => h.elim id fun ⟨_, h, _⟩ => by cases h⟩
  | a :: as, gs, h, ha => by
    obtain ⟨s1, s2⟩ := mergeStep_ok h (ha a (.head _))
    obtain ⟨m1, m2⟩ := merge_ok (as := as) s1 fun g hg => ha g (.tail _ hg)
    refine ⟨m1, fun hh => m2 ?_⟩
    rcases hh with hh | ⟨g, hg, hh⟩
    · exact .inl (s2 (.inl hh))
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact .inl (s2 (.inr hh))
      · exact .inr ⟨g, hg, hh⟩
/-- The arm that is taken: the first that `v` fits. -/
theorem arm_found (F : Group → RE) : ∀ {gs : List Group}, (∀ g ∈ gs, anyPat v g.1 ≠ none) → (∃ g ∈ gs, Hit v g) →
    ∃ l g l' new, gs = l ++ g :: l' ∧ (∀ g ∈ l, ¬ Hit v g) ∧ anyPat v g.1 = some (some new) ∧ armOf v (gs.map fun g => (g.1, F g)) = some (new, F g)
  | [], _, h => by obtain ⟨_, h, _⟩ := h; cases h
  | g :: gs, ht, hh => by
    simp only [List.map_cons, armOf]
    cases e : anyPat v g.1 with
    | none => exact absurd e (ht g (.head _))
    | some o => cases o with
      | some new => exact ⟨[], g, gs, new, rfl, nofun, e, rfl⟩
      | none =>
        obtain ⟨g', hg, new, hh⟩ := hh
        rcases List.mem_cons.1 hg with rfl | hg
        · rw [e] at hh; cases hh
        · obtain ⟨l, g2, l', new2, h1, h0, h2, h3⟩ := arm_found F (fun g hg => ht g (.tail _ hg)) ⟨g', hg, new, hh⟩
          refine ⟨g :: l, g2, l', new2, by rw [h1]; rfl, fun g3 h => ?_, h2, h3⟩
          rcases List.mem_cons.1 h with rfl | h
          · rintro ⟨_, h⟩; rw [e] at h; cases h
          · exact h0 g3 h
theorem run_gives {n : Nat} {e : RE} {r} (h : runB n M σ (.mk [] (some e)) = some r) : ∃ m, eval m M σ e = some r := by
  cases n with
  | zero => simp [runB, Model.stmts] at h
  | succ n => simp only [runB, Model.stmts] at h; exact ⟨n, h⟩
theorem uses_arm {z la b} : uses z (armValue la b) = usesB z b := by
  unfold armValue; split
  · simp [uses, usesB, usesS, uses1, usesO]
  · split <;> simp [uses, usesB, usesS, usesO]
  · simp [uses]
theorem armValue_ok {new : Model.Env} {la b} (h : Runs M (new ++ σ) b fun r => Q (r.leave σ)) : RunsE M (new ++ σ) (armValue la b) fun r => Q (r.leave σ) := by
  have bl : ∀ b, Runs M (new ++ σ) b (fun r => Q (r.leave σ)) → RunsE M (new ++ σ) (.block b) fun r => Q (r.leave σ) := fun b h =>
    blockE_runs (h.imp fun r h => by rw [leave_leave]; exact h)
  unfold armValue; split
  · obtain ⟨r, hr, hq⟩ := h; obtain ⟨n, hn⟩ := fuel hr
    cases n with
    | zero => simp [runB, Model.stmts] at hn
    | succ n =>
      simp only [runB, Model.stmts] at hn
      refine ⟨r, gives_eval ⟨n, ?_⟩, hq⟩
      cases n with
      | zero => simp [eval, next] at hn
      | succ n =>
        simp only [eval] at hn ⊢
        rename_i e
        cases he : eval n M (new ++ σ) e with
        | none => rw [he] at hn; cases hn
        | some c => cases c <;> rw [he] at hn <;> exact hn
  · split
    · obtain ⟨r, hr, hq⟩ := h; obtain ⟨n, hn⟩ := fuel hr
      exact ⟨r, gives_eval (run_gives hn), hq⟩
    · exact bl _ h
  · exact bl _ h
theorem usesA_mem {z : String} {F : Group → RE} : ∀ {gs : List Group} {g}, g ∈ gs → usesA z (gs.map fun g => (g.1, F g)) = false → uses z (F g) = false
  | g' :: gs, g, hg, h => by
    simp only [List.map_cons, usesA, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h.1
    · exact usesA_mem hg h.2
/-- What a body that is one name gives. -/
theorem name_runs {a : String} (h : Runs M σ (.mk [] (some (.path [a]))) Q) (hn : σ.lookup a = none) (hg : global [a] = some v) : Q (.val v σ) := by
  obtain ⟨r, hr, hq⟩ := h
  obtain ⟨n, hn1⟩ := hr; obtain ⟨m, hm⟩ := ev_name (M := M) (σ := σ) hn hg
  have h1 := hn1 (max n m + 1) (by omega)
  obtain ⟨m', h2⟩ := run_gives h1
  have h3 := hm (max m m') (by omega); dsimp only at h3
  rw [eval_more (Nat.le_max_right m m') _ h2] at h3; cases h3; exact hq

theorem matchOf_ok {la x more} {arms : List Group} (hx : Free D (uses · x) → Evals M σ x v) (hf : Free D (usesB · (matchOf la x arms more))) (hm : Normal more)
    (ht : ∀ g ∈ arms, anyPat v g.1 ≠ none) (hh : ∃ g ∈ arms, Hit v g) (hn : ∀ a : Bool, σ.lookup (if a then "true" else "false") = none) (hD : ∀ a : Bool, D.contains (if a then "true" else "false") = false)
    (hg : ∀ l g l' new, arms = l ++ g :: l' → (∀ g ∈ l, ¬ Hit v g) → anyPat v g.1 = some (some new) →
      (g.2.2 = false → new = []) ∧ (Free D (usesB · g.2.1) → Runs M (new ++ σ) g.2.1 fun r => Go' M more Q (r.leave σ))) :
    Runs M σ (matchOf la x arms more) Q := by
  obtain ⟨l, g, l', new, g0, g1', g2, g3⟩ := arm_found (fun g => armValue la g.2.1) ht hh
  have g1 : g ∈ arms := by rw [g0]; simp
  obtain ⟨g4, g5⟩ := hg l g l' new g0 g1' g2
  have whole : Free D (usesB · (after (.run (.matchE x (arms.map fun (ps, b, _) => (ps, armValue la b)))) more)) →
      Runs M σ (after (.run (.matchE x (arms.map fun (ps, b, _) => (ps, armValue la b)))) more) Q := by
    intro hf
    obtain ⟨f1, _⟩ := free_after.1 hf
    simp only [uses1, uses] at f1
    obtain ⟨f1, f2⟩ := Free.or.1 f1
    refine after_run hm rfl (match_runs (hx f1) g3 (armValue_ok (g5 fun z hz => ?_)))
    have := usesA_mem (z := z) (F := fun g => armValue la g.2.1) g1 (f2 z hz)
    rwa [uses_arm] at this
  unfold matchOf at hf ⊢
  dsimp only at hf ⊢
  split at hf
  · rename_i ps a ps' b
    have key : ∀ (p q : Bool), a = (if p then "true" else "false") → b = (if q then "true" else "false") → p ≠ q →
        ∃ i, anyPat v ps = some i ∧ Go' M more Q (.val (.bool (i.isSome == p)) σ) := by
      intro p q ha hb hpq
      have free : ∀ (z : Bool), Free D fun x => usesB x (.mk [] (some (.path [if z then "true" else "false"]))) := by
        intro z y hy
        simp only [usesB, usesS, usesO, uses, Bool.false_or, beq_eq_false_iff_ne, ne_eq, List.cons.injEq, and_true]
        rintro rfl; rw [hD z] at hy; cases hy
      have get : ∀ (z : Bool), Runs M σ (.mk [] (some (.path [if z then "true" else "false"]))) (fun r => Go' M more Q (r.leave σ)) → Go' M more Q (.val (.bool z) σ) := by
        intro z h
        have := name_runs (v := .bool z) h (hn z) (by cases z <;> simp [global])
        simpa [Ctl.leave, Model.pop] using this
      simp only [List.map_cons, List.map_nil, armOf] at g3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at g1
      cases e : anyPat v ps with
      | none => exact absurd e (ht _ (.head _))
      | some i =>
        refine ⟨i, rfl, ?_⟩
        rw [e] at g3
        cases i with
        | some n' =>
          obtain ⟨h1, h2⟩ := hg [] _ _ n' rfl nofun e
          have h1 := h1 rfl; subst h1; subst ha
          have := get p (h2 (free p)); simpa using this
        | none =>
          rcases g1 with rfl | rfl
          · rw [e] at g2; cases g2
          · have h1 := g4 rfl; subst h1; subst hb
            have := get q (g5 (free q))
            have hq : q = (Option.isSome (none : Option Model.Env) == p) := by cases p <;> cases q <;> simp_all
            rw [← hq]; exact this
    have test : ∀ {i}, anyPat v ps = some i → Evals M σ x v → Evals M σ (.isMatch x ps) (.bool i.isSome) := by
      intro i hi ⟨n, h⟩
      refine Gives.of (fun k => (step k).eval _ _ _) ⟨n + 1, ?_⟩
      have h := h n (Nat.le_refl _); dsimp only at h
      simp only [eval]; rw [h]; simp only [next, hi]; cases i <;> rfl
    split at hf
    · rename_i hc
      rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨i, h1, h2⟩ := key true false hc.1.2 hc.2 nofun
      obtain ⟨f1, _⟩ := free_then.1 hf
      simp only [uses_gives, uses] at f1
      exact then_runs hm (.gives (evals_runs (test h1 (hx f1)) (by simpa using h2)))
    · rename_i hc
      rw [ite_eq_right hc]
      split at hf
      · rename_i hc
        rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨i, h1, h2⟩ := key false true hc.1.2 hc.2 nofun
        obtain ⟨f1, _⟩ := free_then.1 hf
        simp only [uses_gives, uses] at f1
        obtain ⟨n, ht⟩ := test h1 (hx f1)
        refine then_runs hm (.gives (evals_runs (v := .bool !i.isSome) (Gives.of (fun k => (step k).eval _ _ _) ⟨n + 1, ?_⟩) (by simpa using h2)))
        have ht := ht n (Nat.le_refl _); dsimp only at ht
        rw [eval.eq_def]; dsimp only; rw [ht]; rfl
      · rename_i hc
        rw [ite_eq_right hc]; exact whole hf
  · exact whole hf
theorem matchOf_normal {la x more arms} (hm : Normal more) : Normal (matchOf la x arms more) := by
  unfold matchOf; dsimp only; split
  · split
    · exact normal_then trivial hm
    · split
      · exact normal_then trivial hm
      · exact normal_after hm
  · exact normal_after hm
end

/-! ## The statement -/

variable [JHost] {W : W} {K : Calls} {M : Module} {S : List String} {c c' c0 : Cx} {ρ ρ' ρ0 : JEnv} {σ σ0 σ1 γ γ' : Model.Env}
  {t : Ty} {w : J} {v : Val} {Q Qi : Ctl → Prop} {la : Body.Tail} {b : B} {rest bd : List JS} {o o' : Out}
  {r : Rec} {data : Data} {value : Option JE} {s : String} {cs : List (String × List JS)} {d : List JS}

omit [JHost] in
theorem mapM_mem {α β} {g : α → Option β} : ∀ {l : List α} {r}, l.mapM g = some r → (∀ y ∈ r, ∃ x ∈ l, g x = some y) ∧ ∀ x ∈ l, ∃ y ∈ r, g x = some y
  | [], r, h => by simp at h; subst h; exact ⟨nofun, nofun⟩
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_mem hys
    constructor
    · intro z hz; rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨a, .head _, hy⟩
      · obtain ⟨x, hx, e⟩ := h1 z hz; exact ⟨x, .tail _ hx, e⟩
    · intro z hz; rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨y, .head _, hy⟩
      · obtain ⟨x, hx, e⟩ := h2 z hz; exact ⟨x, .tail _ hx, e⟩
/-- `v` is of constructor `s`, or is that constant. -/
structure Case (W : Tree.W) (K : Calls) (c : Cx) (ρ : JEnv) (data : Data) (value : Option JE) (v : Val) (s : String) : Prop where
  mem : s ∈ data.ctors.map (·.1)
  type : ∃ t, W.data t = some data
  ofValue : ∀ e, value = some e → ∃ w t, DEv K ρ e w ∧ ty c e = some t ∧ W.data t = some data ∧ Same W t w v ∧ tagged data ∧ ∀ n, Is data n w ↔ n = s
  ofName : value = none → v = .data (W.ctor data s) []
theorem case_ok (hs : State W c ρ σ) {key e} (hk : keyOf key = (e, value)) (hty : ty c e = some t) (hd : W.data t = some data) (hr : ∀ w, DEv K ρ e w → ∃ v, Evals M σ x v ∧ Same W t w v)
    (hq : DEv K ρ key (.str s)) : ∃ v, Evals M σ x v ∧ Case W K c ρ data value v s := by
  unfold keyOf at hk; split at hk <;> cases hk
  · cases hq with | mem he ho =>
    rename_i o
    obtain ⟨v, hv, sv⟩ := hr _ he
    have tg := tag_tagged hs.ok sv hd rfl ho
    have is : ∀ n, Is data n (.obj o) ↔ n = s := fun n => by
      rw [Is, ite_eq_right tg.1.1]
      constructor
      · rintro ⟨_, e, h⟩; cases e; rw [ho] at h; cases h; rfl
      · rintro rfl; exact ⟨_, rfl, ho⟩
    obtain ⟨k, fs, _, _, hl, _, _, _, hi⟩ := is_union hs.ok sv hd tg.1 tg.2
    have : s = k := (hi s).1 ((is s).2 rfl)
    subst this
    exact ⟨v, hv, List.mem_map_of_mem (f := (·.1)) (lookup_mem hl), ⟨t, hd⟩, fun e h => by cases h; exact ⟨_, t, he, hty, hd, sv, .inr tg, is⟩, nofun⟩
  · obtain ⟨v, hv, sv⟩ := hr _ hq
    refine ⟨v, hv, ?_⟩
    have : s ∈ data.ctors.map (·.1) ∧ v = .data (W.ctor data s) [] := by
      cases sv with
      | enum h1 _ _ h4 => rw [hd] at h1; cases h1; exact ⟨h4, rfl⟩
      | str => cases hd
    exact ⟨this.1, ⟨t, hd⟩, nofun, fun _ => this.2⟩

omit [JHost] in
theorem uses_matchOf {z la x more} {arms : List Group} (h : usesB z (matchOf la x arms more) = false) : usesB z more = false := by
  unfold matchOf at h; dsimp only at h; split at h
  · split at h
    · rw [uses_then, Bool.or_eq_false_iff] at h; exact h.2
    · split at h
      · rw [uses_then, Bool.or_eq_false_iff] at h; exact h.2
      · rw [uses_after, Bool.or_eq_false_iff] at h; exact h.2
  · rw [uses_after, Bool.or_eq_false_iff] at h; exact h.2

end Leanto.Backend.Rust.Tree
