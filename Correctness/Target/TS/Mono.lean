import Correctness.Target.TS.Sem

/-!
# The TypeScript evaluator is monotone in its depth index

A run that succeeds with depth `n` gives the same result with any `m ≥ n`
(`evalE_mono`, `callF_mono`): the simulation (`Sim.lean`) chooses the depth by
combining the depths its parts needed, so it needs this.
-/

namespace Correctness.Target.TS

open Leanto.Backend.TS.Ast
open Lean (Name)

/-- `x ⊑ y`: whatever `x` returns, `y` returns. -/
@[irreducible] def OLe {α : Type} (x y : Option α) : Prop := ∀ a, x = some a → y = some a

theorem OLe.refl {α : Type} (x : Option α) : OLe x x := by
  unfold OLe; exact fun _ h => h

theorem OLe.apply {α : Type} {x y : Option α} (h : OLe x y) {a : α} (hx : x = some a) : y = some a := by
  unfold OLe at h; exact h a hx

theorem OLe.intro {α : Type} {x y : Option α} (h : ∀ a, x = some a → y = some a) : OLe x y := by
  unfold OLe; exact h

theorem OLe.bind {α β : Type} {x x' : Option α} {f f' : α → Option β}
    (hx : OLe x x') (hf : ∀ a, OLe (f a) (f' a)) : OLe (x.bind f) (x'.bind f') := by
  refine OLe.intro fun b h => ?_
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨a, hx.apply ha, (hf a).apply hb⟩

/-- The bundled statement at depth `n`: every evaluation function at `n` is below
the same function at any larger depth. -/
def MonoAt (tp : TProg) (n : Nat) : Prop :=
  (∀ m, n ≤ m → ∀ env e, OLe (evalE tp n env e) (evalE tp m env e)) ∧
  (∀ m, n ≤ m → ∀ env es, OLe (evalEs tp n env es) (evalEs tp m env es)) ∧
  (∀ m, n ≤ m → ∀ env ps, OLe (evalProps tp n env ps) (evalProps tp m env ps)) ∧
  (∀ m, n ≤ m → ∀ f args, OLe (callF tp n f args) (callF tp m f args)) ∧
  (∀ m, n ≤ m → ∀ outer inner b, OLe (scopedB tp n outer inner b) (scopedB tp m outer inner b)) ∧
  (∀ m, n ≤ m → ∀ env b, OLe (execBlock tp n env b) (execBlock tp m env b)) ∧
  (∀ m, n ≤ m → ∀ env s, OLe (execStmt tp n env s) (execStmt tp m env s)) ∧
  (∀ m, n ≤ m → ∀ env e, OLe (execElse tp n env e) (execElse tp m env e)) ∧
  (∀ m, n ≤ m → ∀ env bs, OLe (runCases tp n env bs) (runCases tp m env bs)) ∧
  (∀ m, n ≤ m → ∀ env b, OLe (runLoop tp n env b) (runLoop tp m env b))

theorem monoAt_zero (tp : TProg) : MonoAt tp 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro m _
  · intro env e; refine OLe.intro fun v h => ?_; simp [evalE] at h
  · intro env es; refine OLe.intro fun vs h => ?_; simp [evalEs] at h
  · intro env ps; refine OLe.intro fun vs h => ?_; simp [evalProps] at h
  · intro f args; refine OLe.intro fun v h => ?_; simp [callF] at h
  · intro outer inner b; refine OLe.intro fun r h => ?_; simp [scopedB] at h
  · intro env b
    cases b with
    | nil => refine OLe.intro fun r h => ?_; simp [execBlock] at h ⊢; exact h
    | cons s rest => refine OLe.intro fun r h => ?_; simp [execBlock] at h
  · intro env s; refine OLe.intro fun r h => ?_; simp [execStmt] at h
  · intro env e; refine OLe.intro fun r h => ?_; simp [execElse] at h
  · intro env bs; refine OLe.intro fun r h => ?_; simp [runCases] at h
  · intro env b; refine OLe.intro fun r h => ?_; simp [runLoop] at h

theorem mapCells_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) :
    ∀ c ys, mapCells f c = some ys → mapCells g c = some ys := by
  intro c
  induction c using mapCells.induct with
  | case1 hd tl ih =>
    intro ys h
    simp only [mapCells, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨y, hy, ys', hys, he⟩ := h
    exact ⟨y, (hfg hd).apply hy, ys', ih ys' hys, he⟩
  | case2 fs hfs => intro ys h; unfold mapCells at h; split at h <;> simp_all
  | case3 c hc1 hc2 => intro ys h; unfold mapCells at h ⊢; split at h <;> simp_all

theorem listMapT_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) (c : TVal) :
    OLe (listMapT f c) (listMapT g c) := by
  refine OLe.intro fun r h => ?_
  cases c <;> simp only [listMapT, Option.map_eq_some_iff] at h ⊢ <;>
    first | (obtain ⟨ys, hys, rfl⟩ := h; exact ⟨ys, mapCells_ole hfg _ _ hys, rfl⟩) | cases h

theorem foldCells_ole {f g : TVal → TVal → Option TVal} (hfg : ∀ a h, OLe (f a h) (g a h)) :
    ∀ acc c r, foldCells f acc c = some r → foldCells g acc c = some r := by
  intro acc c
  induction acc, c using foldCells.induct with
  | case1 acc hd tl ih =>
    intro r h
    simp only [foldCells, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a', ha, hr⟩ := h
    exact ⟨a', (hfg acc hd).apply ha, ih a' r hr⟩
  | case2 acc fs hfs => intro r h; unfold foldCells at h; split at h <;> simp_all
  | case3 acc c hc1 hc2 => intro r h; unfold foldCells at h ⊢; split at h <;> simp_all

theorem listFoldlT_ole {f g : TVal → TVal → Option TVal} (hfg : ∀ a h, OLe (f a h) (g a h))
    (i c : TVal) : OLe (listFoldlT f i c) (listFoldlT g i c) := by
  cases c <;> simp only [listFoldlT] <;> first | exact OLe.refl _ | exact OLe.intro (foldCells_ole hfg _ _)

theorem allCells_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) :
    ∀ c r, allCells f c = some r → allCells g c = some r := by
  intro c
  induction c using allCells.induct with
  | case1 hd tl ih =>
    intro r h
    simp only [allCells, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, hv, hm⟩ := h
    refine ⟨v, (hfg hd).apply hv, ?_⟩
    split at hm <;> simp_all
  | case2 fs hfs => intro r h; unfold allCells at h; split at h <;> simp_all
  | case3 c hc1 hc2 => intro r h; unfold allCells at h ⊢; split at h <;> simp_all

theorem anyCells_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) :
    ∀ c r, anyCells f c = some r → anyCells g c = some r := by
  intro c
  induction c using anyCells.induct with
  | case1 hd tl ih =>
    intro r h
    simp only [anyCells, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, hv, hm⟩ := h
    refine ⟨v, (hfg hd).apply hv, ?_⟩
    split at hm <;> simp_all
  | case2 fs hfs => intro r h; unfold anyCells at h; split at h <;> simp_all
  | case3 c hc1 hc2 => intro r h; unfold anyCells at h ⊢; split at h <;> simp_all

theorem findCells_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) :
    ∀ c r, findCells f c = some r → findCells g c = some r := by
  intro c
  induction c using findCells.induct with
  | case1 hd tl ih =>
    intro r h
    simp only [findCells, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, hv, hm⟩ := h
    refine ⟨v, (hfg hd).apply hv, ?_⟩
    split at hm <;> simp_all
  | case2 fs hfs => intro r h; unfold findCells at h; split at h <;> simp_all
  | case3 c hc1 hc2 => intro r h; unfold findCells at h ⊢; split at h <;> simp_all

theorem filterL_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) :
    ∀ xs r, filterL f xs = some r → filterL g xs = some r := by
  intro xs
  induction xs with
  | nil => intro r h; simpa [filterL] using h
  | cons x xs ih =>
    intro r h
    simp only [filterL, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, hv, hm⟩ := h
    refine ⟨v, (hfg x).apply hv, ?_⟩
    split at hm
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hm ⊢
      obtain ⟨zs, hz, he⟩ := hm
      exact ⟨zs, ih _ hz, he⟩
    · exact ih _ hm
    · cases hm

theorem filterMapL_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) :
    ∀ xs r, filterMapL f xs = some r → filterMapL g xs = some r := by
  intro xs
  induction xs with
  | nil => intro r h; simpa [filterMapL] using h
  | cons x xs ih =>
    intro r h
    simp only [filterMapL, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, hv, hm⟩ := h
    refine ⟨v, (hfg x).apply hv, ?_⟩
    split at hm
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hm ⊢
      obtain ⟨zs, hz, he⟩ := hm
      exact ⟨zs, ih _ hz, he⟩
    · exact ih _ hm
    · cases hm

theorem listAllT_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) (c : TVal) :
    OLe (listAllT f c) (listAllT g c) := by
  refine OLe.intro fun r h => ?_
  cases c <;> simp only [listAllT, Option.map_eq_some_iff] at h ⊢ <;>
    first | (obtain ⟨ys, hys, rfl⟩ := h; exact ⟨ys, allCells_ole hfg _ _ hys, rfl⟩) | cases h

theorem listAnyT_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) (c : TVal) :
    OLe (listAnyT f c) (listAnyT g c) := by
  refine OLe.intro fun r h => ?_
  cases c <;> simp only [listAnyT, Option.map_eq_some_iff] at h ⊢ <;>
    first | (obtain ⟨ys, hys, rfl⟩ := h; exact ⟨ys, anyCells_ole hfg _ _ hys, rfl⟩) | cases h

theorem listFindT_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) (c : TVal) :
    OLe (listFindT f c) (listFindT g c) := by
  refine OLe.intro fun r h => ?_
  cases c <;> simp only [listFindT] at h ⊢ <;> first | exact findCells_ole hfg _ _ h | cases h

theorem listFilterT_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) (c : TVal) :
    OLe (listFilterT f c) (listFilterT g c) := by
  refine OLe.intro fun r h => ?_
  cases c <;> simp only [listFilterT, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢ <;>
    first | (obtain ⟨ys, hys, zs, hzs, he⟩ := h; exact ⟨ys, hys, zs, filterL_ole hfg _ _ hzs, he⟩) | cases h

theorem listFilterMapT_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) (c : TVal) :
    OLe (listFilterMapT f c) (listFilterMapT g c) := by
  refine OLe.intro fun r h => ?_
  cases c <;> simp only [listFilterMapT, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢ <;>
    first | (obtain ⟨ys, hys, zs, hzs, he⟩ := h; exact ⟨ys, hys, zs, filterMapL_ole hfg _ _ hzs, he⟩) | cases h

theorem optionMapTT_ole {f g : TVal → Option TVal} (hfg : ∀ h, OLe (f h) (g h)) (c : TVal) :
    OLe (optionMapTT f c) (optionMapTT g c) := by
  refine OLe.intro fun r h => ?_
  unfold optionMapTT at h ⊢
  split at h
  · exact h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, hv, he⟩ := h
    exact ⟨v, (hfg _).apply hv, he⟩
  · cases h

set_option hygiene false in
syntax "ole_close" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| ole_close) => `(tactic| repeat' (first
    | exact OLe.refl _
    | exact hE k hk _ _ | exact hEs k hk _ _ | exact hP k hk _ _ | exact hC k hk _ _
    | exact hS k hk _ _ _ | exact hB k hk _ _ | exact hSt k hk _ _ | exact hEl k hk _ _
    | exact hCs k hk _ _ | exact hL k hk _ _
    | exact listMapT_ole (fun _ => hE k hk _ _) _
    | exact listFoldlT_ole (fun _ _ => hE k hk _ _) _ _
    | exact listAllT_ole (fun _ => hE k hk _ _) _ | exact listAnyT_ole (fun _ => hE k hk _ _) _
    | exact listFindT_ole (fun _ => hE k hk _ _) _ | exact listFilterT_ole (fun _ => hE k hk _ _) _
    | exact listFilterMapT_ole (fun _ => hE k hk _ _) _
    | exact optionMapTT_ole (fun _ => hE k hk _ _) _
    | refine OLe.bind (hE k hk _ _) ?_ | refine OLe.bind (hEs k hk _ _) ?_
    | refine OLe.bind (hP k hk _ _) ?_ | refine OLe.bind (hC k hk _ _) ?_
    | refine OLe.bind (hS k hk _ _ _) ?_ | refine OLe.bind (hB k hk _ _) ?_
    | refine OLe.bind (hSt k hk _ _) ?_ | refine OLe.bind (hEl k hk _ _) ?_
    | refine OLe.bind (hCs k hk _ _) ?_ | refine OLe.bind (hL k hk _ _) ?_
    | (intro x; try dsimp only; cases x <;> try dsimp only)
    | split))

theorem monoAt_succ (tp : TProg) (n : Nat) (ih : MonoAt tp n) : MonoAt tp (n + 1) := by
  obtain ⟨hE, hEs, hP, hC, hS, hB, hSt, hEl, hCs, hL⟩ := ih
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro m hm
  all_goals obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  all_goals have hk : n ≤ k := by omega
  -- evalE
  · intro env e
    cases e with
    | bin op a b => cases op <;> simp [evalE] <;> ole_close
    | _ => simp [evalE] <;> ole_close
  -- evalEs
  · intro env es
    cases es <;> simp [evalEs] <;> ole_close
  -- evalProps
  · intro env ps
    cases ps with
    | nil => simp [evalProps]; exact OLe.refl _
    | cons p ps => obtain ⟨n', e'⟩ := p; simp [evalProps]; ole_close
  -- callF
  · intro f args
    simp only [callF]
    cases tp.fns[f]? with
    | none => exact OLe.refl _
    | some tf => dsimp only; split <;> first | exact OLe.refl _ | ole_close
  -- scopedB
  · intro outer inner b
    simp only [scopedB]; ole_close
  -- execBlock
  · intro env b
    cases b with
    | nil => simp [execBlock]; exact OLe.refl _
    | cons s rest => simp [execBlock]; ole_close
  -- execStmt
  · intro env s
    cases s <;> simp [execStmt] <;> ole_close
  -- execElse
  · intro env e
    cases e <;> simp [execElse] <;> ole_close
  -- runCases
  · intro env bs
    cases bs <;> simp [runCases] <;> ole_close
  -- runLoop
  · intro env b
    simp only [runLoop]; ole_close

theorem monoAt_all (tp : TProg) : ∀ n, MonoAt tp n
  | 0 => monoAt_zero tp
  | n + 1 => monoAt_succ tp n (monoAt_all tp n)

theorem evalE_mono {tp : TProg} {n m : Nat} {env : Env} {e : TExpr} {v : TVal}
    (hnm : n ≤ m) (h : evalE tp n env e = some v) : evalE tp m env e = some v :=
  ((monoAt_all tp n).1 m hnm env e).apply h

theorem evalEs_mono {tp : TProg} {n m : Nat} {env : Env} {es : List TExpr} {vs : List TVal}
    (hnm : n ≤ m) (h : evalEs tp n env es = some vs) : evalEs tp m env es = some vs :=
  ((monoAt_all tp n).2.1 m hnm env es).apply h

theorem evalProps_mono {tp : TProg} {n m : Nat} {env : Env} {ps : List (String × TExpr)}
    {vs : List (String × TVal)} (hnm : n ≤ m) (h : evalProps tp n env ps = some vs) :
    evalProps tp m env ps = some vs :=
  ((monoAt_all tp n).2.2.1 m hnm env ps).apply h

theorem callF_mono {tp : TProg} {n m : Nat} {f : Name} {args : List TVal} {v : TVal}
    (hnm : n ≤ m) (h : callF tp n f args = some v) : callF tp m f args = some v :=
  ((monoAt_all tp n).2.2.2.1 m hnm f args).apply h

theorem scopedB_mono {tp : TProg} {n m : Nat} {outer inner : Env} {b : List TStmt} {r : Flow}
    (hnm : n ≤ m) (h : scopedB tp n outer inner b = some r) : scopedB tp m outer inner b = some r :=
  ((monoAt_all tp n).2.2.2.2.1 m hnm outer inner b).apply h

theorem execBlock_mono {tp : TProg} {n m : Nat} {env : Env} {b : List TStmt} {r : Flow}
    (hnm : n ≤ m) (h : execBlock tp n env b = some r) : execBlock tp m env b = some r :=
  ((monoAt_all tp n).2.2.2.2.2.1 m hnm env b).apply h

theorem execStmt_mono {tp : TProg} {n m : Nat} {env : Env} {s : TStmt} {r : Flow}
    (hnm : n ≤ m) (h : execStmt tp n env s = some r) : execStmt tp m env s = some r :=
  ((monoAt_all tp n).2.2.2.2.2.2.1 m hnm env s).apply h

theorem execElse_mono {tp : TProg} {n m : Nat} {env : Env} {e : TElse} {r : Flow}
    (hnm : n ≤ m) (h : execElse tp n env e = some r) : execElse tp m env e = some r :=
  ((monoAt_all tp n).2.2.2.2.2.2.2.1 m hnm env e).apply h

theorem runLoop_mono {tp : TProg} {n m : Nat} {env : Env} {b : List TStmt} {r : Flow}
    (hnm : n ≤ m) (h : runLoop tp n env b = some r) : runLoop tp m env b = some r :=
  ((monoAt_all tp n).2.2.2.2.2.2.2.2.2 m hnm env b).apply h

end Correctness.Target.TS
