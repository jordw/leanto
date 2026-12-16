import Correctness.Passes.Rel.Basic
import Correctness.Eval.PrimsTac

/-!
# The primitives' helpers, related across two programs (link 2)

The fuel-free helpers of `evalPrimArms` (Leanto/IR/EvalPrim.lean) run the same
in two programs with the same types (`PI`): they read the program only for
its `layouts` (`keyOf`, `orderedKeyOf`, `keyEqM`). The higher-order helpers
(`decideAll`, the merges, the string searches, `list_map_idx`'s loop) are
related when their closure calls are, as `Correctness/Eval/Prims.lean` has them
`GoodAt`. `arm_rel` is `arm_go` for `RelAt`.
-/

namespace Correctness.Passes.Rel

open Leanto.IR Leanto.IR.Eval Correctness.Eval

variable {q p : Program}

/-! ## Program-independent helpers -/

theorem pi_pure {α : Type} (a : α) : PI q p (pure a : EvalM α) := fun _ => rfl

theorem pi_throw {α : Type} (e : Fault) : PI q p (throw e : EvalM α) := fun _ => rfl

theorem pi_bind {α β : Type} {m : EvalM α} {g : α → EvalM β} (hm : PI q p m)
    (hg : ∀ a, PI q p (g a)) : PI q p (m >>= g) := by
  intro s
  cases h : runM m q s with
  | error e =>
    rw [runM_bind_error _ _ _ _ e h, runM_bind_error _ _ _ _ e ((hm s) ▸ h)]
  | ok r =>
    obtain ⟨a, s1⟩ := r
    rw [runM_bind_ok _ _ _ _ a s1 h, runM_bind_ok _ _ _ _ a s1 ((hm s) ▸ h)]
    exact hg a s1

theorem pi_tick : PI q p tick := by
  intro s
  by_cases h : s.fuel = 0
  · rw [runM_tick_zero q s h, runM_tick_zero p s h]
  · rw [runM_tick_succ q s h, runM_tick_succ p s h]

theorem pi_failWith {α : Type} (msg : String) : PI q p (failWith msg : EvalM α) := fun _ => rfl

theorem pi_refuse {α : Type} (what reason : String) : PI q p (refuse what reason : EvalM α) :=
  fun _ => rfl

macro "pi_match" : tactic => `(tactic| (repeat' split) <;> first | exact pi_pure _ | exact pi_throw _ | exact pi_failWith _ | exact pi_refuse _ _)

theorem pi_natOf (v : Val) : PI q p (natOf v) := by unfold natOf; pi_match
theorem pi_intOf (v : Val) : PI q p (intOf v) := by unfold intOf; pi_match
theorem pi_boolOf (v : Val) : PI q p (boolOf v) := by unfold boolOf; pi_match
theorem pi_strOf (v : Val) : PI q p (strOf v) := by unfold strOf; pi_match
theorem pi_charOf (v : Val) : PI q p (charOf v) := by unfold charOf; pi_match
theorem pi_listOf (v : Val) : PI q p (listOf v) := by unfold listOf; pi_match
theorem pi_arrayOf (v : Val) : PI q p (arrayOf v) := by unfold arrayOf; pi_match
theorem pi_seqOf (v : Val) : PI q p (seqOf v) := by unfold seqOf; pi_match
theorem pi_optOf (v : Val) : PI q p (optOf v) := by unfold optOf; pi_match
theorem pi_floatOf (v : Val) : PI q p (floatOf v) := by unfold floatOf; pi_match
theorem pi_uintOf (v : Val) : PI q p (uintOf v) := by unfold uintOf; pi_match
theorem pi_sintOf (v : Val) : PI q p (sintOf v) := by unfold sintOf; pi_match
theorem pi_mapOf (v : Val) : PI q p (mapOf v) := by unfold mapOf; pi_match
theorem pi_tmapOf (v : Val) : PI q p (tmapOf v) := by unfold tmapOf; pi_match

/-- `read`, then an action that reads only the program's layouts. -/
theorem pi_read_bind {α : Type} {k : Program → EvalM α} (h : PI q p (k p)) (hk : k q = k p) :
    PI q p (read >>= k) := by
  intro s
  rw [runM_bind_ok _ _ q s q s rfl, runM_bind_ok _ _ p s p s rfl, hk]
  exact h s

theorem pi_keyOf (hL : q.layouts = p.layouts) (k : Val) : PI q p (keyOf k) := by
  unfold keyOf
  apply pi_read_bind
  · pi_match
  · simp only [hL]

theorem pi_orderedKeyOf (hL : q.layouts = p.layouts) (k : Val) : PI q p (orderedKeyOf k) := by
  unfold orderedKeyOf
  apply pi_read_bind
  · pi_match
  · simp only [hL]

theorem pi_orderedKeyOfKind (hL : q.layouts = p.layouts) (kind k : Val) :
    PI q p (orderedKeyOfKind kind k) := by
  unfold orderedKeyOfKind
  refine pi_bind (pi_orderedKeyOf hL k) (fun key => ?_)
  pi_match

theorem pi_mapKeyOf (hL : q.layouts = p.layouts) (m : Std.HashMap.Raw Key Val) (kv : Val) :
    PI q p (mapKeyOf m kv) := by
  unfold mapKeyOf
  exact pi_bind (pi_keyOf hL _) (fun _ => pi_pure _)

theorem pi_keyEqM (hL : q.layouts = p.layouts) (x a : Val) : PI q p (keyEqM x a) := by
  unfold keyEqM
  apply pi_read_bind
  · dsimp only
    pi_match
  · simp only [hL]

/-- A leaf: a fuel-free helper that runs the same in both programs. -/
macro "solve_pi_leaf" : tactic => `(tactic| first
  | exact pi_pure _
  | exact pi_throw _
  | exact pi_tick
  | exact pi_natOf _
  | exact pi_intOf _
  | exact pi_boolOf _
  | exact pi_strOf _
  | exact pi_charOf _
  | exact pi_listOf _
  | exact pi_arrayOf _
  | exact pi_seqOf _
  | exact pi_optOf _
  | exact pi_floatOf _
  | exact pi_uintOf _
  | exact pi_sintOf _
  | exact pi_keyOf (by assumption) _
  | exact pi_tmapOf _
  | exact pi_mapOf _
  | exact pi_orderedKeyOf (by assumption) _
  | exact pi_orderedKeyOfKind (by assumption) _ _
  | exact pi_mapKeyOf (by assumption) _ _
  | exact pi_keyEqM (by assumption) _ _
  | exact pi_refuse _ _
  | exact pi_failWith _)

macro "solve_pi" : tactic => `(tactic| repeat' (first | with_reducible refine pi_bind ?_ (fun _ => ?_) | with_reducible solve_pi_leaf))

/-- `solve_equiv` (Correctness/Eval/Prims.lean), binds first and leaves by their
head: the same proofs, fewer failed unifications. -/
macro "solve_equiv'" : tactic => `(tactic| repeat' (first | with_reducible refine equiv_bind ?_ (fun _ => ?_) | with_reducible solve_equiv_leaf))

/-! ## Higher-order helpers -/

theorem relAt_decideAll {Gq Gp : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, RelAt q p (fun j => Gq j f xs) (fun j => Gp j f xs) n) (f : Val) (xs : List Val) :
    RelAt q p (fun j => decideAll (Gq j) f xs) (fun j => decideAll (Gp j) f xs) n := by
  unfold decideAll
  apply relAt_mapM
  intro x
  exact relAt_bind (hG f [x]) (fun v => relAt_const (equiv_boolOf v) (pi_boolOf v) n)

theorem relAt_mergeM {Gq Gp : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, RelAt q p (fun j => Gq j f xs) (fun j => Gp j f xs) n) (le : Val) :
    ∀ (N : Nat) (xs ys : List Val), xs.length + ys.length ≤ N →
      RelAt q p (fun j => mergeM (Gq j) le xs ys) (fun j => mergeM (Gp j) le xs ys) n
  | 0, xs, ys, h => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy
    simp only [mergeM]
    exact relAt_pure [] n
  | N + 1, [], ys, _ => by
    simp only [mergeM]
    exact relAt_pure ys n
  | N + 1, x :: xs, [], _ => by
    have e : ∀ (G : Val → List Val → EvalM Val), mergeM G le (x :: xs) [] = pure (x :: xs) :=
      fun G => by rw [mergeM]; intro hh; cases hh
    simp only [e]
    exact relAt_pure _ n
  | N + 1, x :: xs, y :: ys, h => by
    have ih1 := relAt_mergeM hG le N (x :: xs) ys (by simp only [List.length_cons] at h ⊢; omega)
    have ih2 := relAt_mergeM hG le N xs (y :: ys) (by simp only [List.length_cons] at h ⊢; omega)
    have e : ∀ (G : Val → List Val → EvalM Val), mergeM G le (x :: xs) (y :: ys) = (do
        if ← boolOf (← G le [x, y]) then
          return x :: (← mergeM G le xs (y :: ys))
        else
          return y :: (← mergeM G le (x :: xs) ys) : EvalM (List Val)) :=
      fun G => by rw [mergeM]
    simp only [e]
    refine relAt_bind (hG le [x, y]) (fun v => ?_)
    refine relAt_bind (relAt_const (equiv_boolOf v) (pi_boolOf v) n) (fun b => ?_)
    cases b
    · exact relAt_bind ih1 (fun r => relAt_pure _ n)
    · exact relAt_bind ih2 (fun r => relAt_pure _ n)

theorem relAt_mergeSortM {Gq Gp : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, RelAt q p (fun j => Gq j f xs) (fun j => Gp j f xs) n) (le : Val) :
    ∀ (N : Nat) (xs : List Val), xs.length ≤ N →
      RelAt q p (fun j => mergeSortM (Gq j) le xs) (fun j => mergeSortM (Gp j) le xs) n
  | 0, xs, h => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx
    have e : ∀ (G : Val → List Val → EvalM Val), mergeSortM G le [] = pure [] :=
      fun G => by rw [mergeSortM, dif_pos (by simp)]
    simp only [e]
    exact relAt_pure [] n
  | N + 1, xs, h => by
    by_cases hc : xs.length < 2
    · have e : ∀ (G : Val → List Val → EvalM Val), mergeSortM G le xs = pure xs :=
        fun G => by rw [mergeSortM, dif_pos hc]
      simp only [e]
      exact relAt_pure xs n
    · have h1 := relAt_mergeSortM hG le N (xs.take ((xs.length + 1) / 2))
        (by simp only [List.length_take]; omega)
      have h2 := relAt_mergeSortM hG le N (xs.drop ((xs.length + 1) / 2))
        (by simp only [List.length_drop]; omega)
      have e : ∀ (G : Val → List Val → EvalM Val), mergeSortM G le xs = (do
          let l' ← mergeSortM G le (xs.take ((xs.length + 1) / 2))
          let r' ← mergeSortM G le (xs.drop ((xs.length + 1) / 2))
          mergeM G le l' r' : EvalM (List Val)) :=
        fun G => by rw [mergeSortM, dif_neg hc]
      simp only [e]
      refine relAt_bind h1 (fun l' => relAt_bind h2 (fun r' => ?_))
      exact relAt_mergeM hG le _ l' r' (Nat.le_refl _)

theorem relAt_searchFwdGo {hq hp : Nat → Nat → EvalM Bool} {n : Nat} (s : String)
    (hh : ∀ i, RelAt q p (fun j => hq j i) (fun j => hp j i) n) :
    ∀ (N i : Nat), String.utf8ByteSize s - i ≤ N →
      RelAt q p (fun j => searchFwdGo s (hq j) i) (fun j => searchFwdGo s (hp j) i) n
  | N, i, h => by
    have e : ∀ (hit : Nat → EvalM Bool), searchFwdGo s hit i = (do
        if ← hit i then return some i
        else if hp : i ≥ String.utf8ByteSize s then return none
        else searchFwdGo s hit (String.Pos.Raw.next s (posOf i)).byteIdx : EvalM (Option Nat)) :=
      fun hit => by rw [searchFwdGo]
    simp only [e]
    refine relAt_bind (hh i) (fun b => ?_)
    cases b
    · by_cases hi : i ≥ String.utf8ByteSize s
      · simp only [Bool.false_eq_true, if_false, dif_pos hi]
        exact relAt_pure none n
      · cases N with
        | zero => omega
        | succ M =>
          have h2 : i < (String.Pos.Raw.next s (posOf i)).byteIdx := String.Pos.Raw.lt_next s (posOf i)
          simp only [Bool.false_eq_true, if_false, dif_neg hi]
          exact relAt_searchFwdGo s hh M _ (by omega)
    · simp only [if_true]
      exact relAt_pure (some i) n
termination_by N => N

theorem relAt_searchRevGo {hq hp : Nat → Nat → EvalM Bool} {n : Nat} (s : String)
    (hh : ∀ i, RelAt q p (fun j => hq j i) (fun j => hp j i) n) :
    ∀ (N cur : Nat), cur ≤ N →
      RelAt q p (fun j => searchRevGo s (hq j) cur) (fun j => searchRevGo s (hp j) cur) n
  | N, cur, h => by
    by_cases hc : cur = 0
    · have e : ∀ (hit : Nat → EvalM Bool), searchRevGo s hit cur = pure none :=
        fun hit => by rw [searchRevGo, dif_pos hc]
      simp only [e]
      exact relAt_pure none n
    · cases N with
      | zero => omega
      | succ M =>
        have hne : posOf cur ≠ 0 := by
          intro e
          exact hc (congrArg String.Pos.Raw.byteIdx e)
        have h2 : (String.Pos.Raw.prev s (posOf cur)).byteIdx < cur :=
          String.Pos.Raw.prev_lt_of_pos s (posOf cur) hne
        have e : ∀ (hit : Nat → EvalM Bool), searchRevGo s hit cur = (do
            if ← hit (String.Pos.Raw.prev s (posOf cur)).byteIdx then
              return some (String.Pos.Raw.prev s (posOf cur)).byteIdx
            else searchRevGo s hit (String.Pos.Raw.prev s (posOf cur)).byteIdx : EvalM (Option Nat)) :=
          fun hit => by rw [searchRevGo, dif_neg hc]
        simp only [e]
        refine relAt_bind (hh _) (fun b => ?_)
        cases b
        · exact relAt_searchRevGo s hh M _ (by omega)
        · simp only [if_true]
          exact relAt_pure _ n

theorem relAt_searchFwd' {hq hp : Nat → Nat → EvalM Bool} {n : Nat} (s : String) (i : Nat)
    (hh : ∀ i, RelAt q p (fun j => hq j i) (fun j => hp j i) n) :
    RelAt q p (fun j => searchFwd s i (hq j)) (fun j => searchFwd s i (hp j)) n := by
  unfold searchFwd
  by_cases hv : String.Pos.Raw.isValid s (posOf i) = true
  · simp only [hv, if_true]
    exact relAt_searchFwdGo s hh _ i (Nat.le_refl _)
  · simp only [hv, Bool.false_eq_true, if_false]
    exact relAt_bind (relAt_const (equiv_refuse _ _) (pi_refuse _ _) n)
      (fun _ => relAt_searchFwdGo s hh _ i (Nat.le_refl _))

theorem relAt_searchRev {hq hp : Nat → Nat → EvalM Bool} {n : Nat} (s : String) (i : Nat)
    (hh : ∀ i, RelAt q p (fun j => hq j i) (fun j => hp j i) n) :
    RelAt q p (fun j => searchRev s i (hq j)) (fun j => searchRev s i (hp j)) n := by
  unfold searchRev
  by_cases hv : String.Pos.Raw.isValid s (posOf i) = true
  · simp only [hv, if_true]
    exact relAt_searchRevGo s hh i i (Nat.le_refl _)
  · simp only [hv, Bool.false_eq_true, if_false]
    exact relAt_bind (relAt_const (equiv_refuse _ _) (pi_refuse _ _) n)
      (fun _ => relAt_searchRevGo s hh i i (Nat.le_refl _))

theorem relAt_mergeM' {Gq Gp : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, RelAt q p (fun j => Gq j f xs) (fun j => Gp j f xs) n) (le : Val) (xs ys : List Val) :
    RelAt q p (fun j => mergeM (Gq j) le xs ys) (fun j => mergeM (Gp j) le xs ys) n :=
  relAt_mergeM hG le (xs.length + ys.length) xs ys (Nat.le_refl _)

theorem relAt_mergeSortM' {Gq Gp : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, RelAt q p (fun j => Gq j f xs) (fun j => Gp j f xs) n) (le : Val) (xs : List Val) :
    RelAt q p (fun j => mergeSortM (Gq j) le xs) (fun j => mergeSortM (Gp j) le xs) n :=
  relAt_mergeSortM hG le xs.length xs (Nat.le_refl _)

/-- The index loop of `list_map_idx` (`evalPrimArms.go`). -/
theorem relAt_mapIdxGo {Gq Gp : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, RelAt q p (fun j => Gq j f xs) (fun j => Gp j f xs) n) (f : Val) :
    ∀ (i : Nat) (xs : List Val),
      RelAt q p (fun j => evalPrimArms.go (Gq j) f i xs) (fun j => evalPrimArms.go (Gp j) f i xs) n
  | _, [] => by
    simp only [evalPrimArms.go]
    exact relAt_pure _ n
  | i, x :: rest => by
    simp only [evalPrimArms.go]
    refine relAt_bind (hG f [.nat i, x]) (fun v => ?_)
    refine relAt_bind (relAt_mapIdxGo hG f (i + 1) rest) (fun vs => ?_)
    exact relAt_pure _ n

/-- `arm_go` for `RelAt` (Correctness/Eval/PrimsTac.lean). `h` is the closure hypothesis. -/
macro "arm_rel " h:ident : tactic => `(tactic| repeat' first
  | (with_reducible apply relAt_const) <;> first | (solve_equiv'; done) | (solve_pi; done)
  | with_reducible exact $h _ _
  | with_reducible exact relAt_decideAll $h _ _
  | with_reducible exact relAt_mergeM' $h _ _ _
  | with_reducible exact relAt_mapIdxGo $h _ _ _
  | with_reducible refine relAt_searchFwd' _ _ (fun _ => ?_)
  | with_reducible refine relAt_searchRev _ _ (fun _ => ?_)
  | with_reducible refine relAt_forIn_list (fun _ _ => ?_) _ _
  | with_reducible exact relAt_mergeSortM' $h _ _
  | with_reducible refine relAt_foldlM (fun _ _ => ?_) _ _
  | with_reducible refine relAt_foldrM (fun _ _ => ?_) _ _
  | with_reducible refine relAt_mapM (fun _ => ?_) _
  | with_reducible refine relAt_bind ?_ (fun _ => ?_)
  | split)

end Correctness.Passes.Rel
