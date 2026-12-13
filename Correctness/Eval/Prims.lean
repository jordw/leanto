import Correctness.Eval.Combinators

/-!
# The primitives are fuel-monotone (proposals/proofs-0.8.md, M1)

`evalPrimArms apply p args` (Leanto/IR/EvalPrim.lean) is the value of primitive
`p` on `args`. Its arms are `do` blocks over the helpers `natOf`, `listOf`, ...
(each a `match` that returns or fails), over `refuse`/`failWith`, and, at the
higher-order primitives, over `apply`. The arms lemma `evalPrimArms_good` says:
if `G` is `GoodAt` at every closure call, then the arms are `GoodAt` as a whole.
One lemma covers every arm; a tactic discharges the arms by their shape.
-/

namespace Correctness.Eval

open Leanto.IR Leanto.IR.Eval

/-! ## Fuel-free helpers: `Equiv` -/

theorem equiv_read : Equiv (read : EvalM Program) := by
  intro p s k _
  rfl

theorem equiv_natOf (v : Val) : Equiv (natOf v) := by
  unfold natOf; repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _

theorem equiv_intOf (v : Val) : Equiv (intOf v) := by
  unfold intOf; repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _

theorem equiv_boolOf (v : Val) : Equiv (boolOf v) := by
  unfold boolOf; repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _

theorem equiv_strOf (v : Val) : Equiv (strOf v) := by
  unfold strOf; repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _

theorem equiv_charOf (v : Val) : Equiv (charOf v) := by
  unfold charOf; repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _

theorem equiv_listOf (v : Val) : Equiv (listOf v) := by
  unfold listOf; repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _

theorem equiv_arrayOf (v : Val) : Equiv (arrayOf v) := by
  unfold arrayOf; repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _

theorem equiv_seqOf (v : Val) : Equiv (seqOf v) := by
  unfold seqOf; repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _

theorem equiv_optOf (v : Val) : Equiv (optOf v) := by
  unfold optOf; repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _

theorem equiv_floatOf (v : Val) : Equiv (floatOf v) := by
  unfold floatOf; repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _

theorem equiv_uintOf (v : Val) : Equiv (uintOf v) := by
  unfold uintOf; repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _

theorem equiv_sintOf (v : Val) : Equiv (sintOf v) := by
  unfold sintOf; repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _

theorem equiv_failWith {α : Type} (msg : String) : Equiv (failWith msg : EvalM α) :=
  equiv_throw _

theorem equiv_refuse {α : Type} (what reason : String) : Equiv (refuse what reason : EvalM α) :=
  equiv_throw _

theorem equiv_keyOf (k : Val) : Equiv (keyOf k) := by
  unfold keyOf
  refine equiv_bind equiv_read (fun p => ?_)
  split
  · exact equiv_pure _
  · exact equiv_refuse _ _

theorem equiv_orderedKeyOf (k : Val) : Equiv (orderedKeyOf k) := by
  unfold orderedKeyOf
  refine equiv_bind equiv_read (fun p => ?_)
  repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_refuse _ _

theorem equiv_orderedKeyOfKind (kind k : Val) : Equiv (orderedKeyOfKind kind k) := by
  unfold orderedKeyOfKind
  refine equiv_bind (equiv_orderedKeyOf k) (fun key => ?_)
  repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_throw _


/-! ## Heap helpers: the state is read, the fuel is not used -/

theorem equiv_readMap (h : Nat) : Equiv (readMap h) := by
  intro p s k _
  unfold readMap
  rw [runM_bind_ok get _ p s s s (runM_get p s),
    runM_bind_ok get _ p (shiftS s k) (shiftS s k) (shiftS s k) (runM_get p _)]
  rw [show (shiftS s k).heap[h]? = s.heap[h]? from rfl]
  cases s.heap[h]? <;> rfl

theorem equiv_readTMap (h : Nat) : Equiv (readTMap h) := by
  intro p s k _
  unfold readTMap
  rw [runM_bind_ok get _ p s s s (runM_get p s),
    runM_bind_ok get _ p (shiftS s k) (shiftS s k) (shiftS s k) (runM_get p _)]
  rw [show (shiftS s k).tree[h]? = s.tree[h]? from rfl]
  cases s.tree[h]? <;> rfl

theorem runM_newMap (m : Std.HashMap Key Val) (p : Program) (s : EvalState) :
    runM (newMap m) p s = .ok (.map s.next, { s with heap := s.heap.insert s.next m, next := s.next + 1 }) := rfl

theorem equiv_newMap (m : Std.HashMap Key Val) : Equiv (newMap m) := by
  intro p s k _
  rw [runM_newMap, runM_newMap]
  simp [shiftS, shiftR]

theorem runM_newTMap (m : Std.TreeMap Key Val Key.cmp) (p : Program) (s : EvalState) :
    runM (newTMap m) p s = .ok (.tmap s.next, { s with tree := s.tree.insert s.next m, next := s.next + 1 }) := rfl

theorem equiv_newTMap (m : Std.TreeMap Key Val Key.cmp) : Equiv (newTMap m) := by
  intro p s k _
  rw [runM_newTMap, runM_newTMap]
  simp [shiftS, shiftR]

theorem equiv_mapOf (v : Val) : Equiv (mapOf v) := by
  unfold mapOf; repeat' split
  all_goals first | exact equiv_readMap _ | exact equiv_throw _

theorem equiv_tmapOf (v : Val) : Equiv (tmapOf v) := by
  unfold tmapOf; repeat' split
  all_goals first | exact equiv_readTMap _ | exact equiv_throw _

theorem equiv_mapKeyOf (m : Std.HashMap Key Val) (kv : Val) : Equiv (mapKeyOf m kv) := by
  unfold mapKeyOf
  exact equiv_bind (equiv_keyOf _) (fun _ => equiv_pure _)

theorem equiv_keyEqM (x a : Val) : Equiv (keyEqM x a) := by
  unfold keyEqM
  refine equiv_bind equiv_read (fun lay => ?_)
  dsimp only
  repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_refuse _ _


/-! ## Higher-order helpers: `GoodAt` in the closure's depth index -/

theorem goodAt_foldlM {α β : Type} {F : Nat → β → α → EvalM β} {n : Nat}
    (hF : ∀ b a, GoodAt (fun j => F j b a) n) :
    ∀ (xs : List α) (init : β), GoodAt (fun j => xs.foldlM (F j) init) n
  | [], init => by
    simp only [List.foldlM_nil]
    exact goodAt_const (equiv_pure init) n
  | a :: xs, init => by
    simp only [List.foldlM_cons]
    exact goodAt_bind (hF init a) (fun b => goodAt_foldlM hF xs b)

theorem goodAt_foldrM {α β : Type} {F : Nat → α → β → EvalM β} {n : Nat}
    (hF : ∀ a b, GoodAt (fun j => F j a b) n) :
    ∀ (xs : List α) (init : β), GoodAt (fun j => xs.foldrM (F j) init) n
  | [], init => by
    simp only [List.foldrM_nil]
    exact goodAt_const (equiv_pure init) n
  | a :: xs, init => by
    simp only [List.foldrM_cons]
    exact goodAt_bind (goodAt_foldrM hF xs init) (fun b => hF a b)

theorem goodAt_decideAll {G : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, GoodAt (fun j => G j f xs) n) (f : Val) (xs : List Val) :
    GoodAt (fun j => decideAll (G j) f xs) n := by
  unfold decideAll
  apply goodAt_mapM
  intro x
  exact goodAt_bind (hG f [x]) (fun v => goodAt_const (equiv_boolOf v) n)


theorem goodAt_mergeM {G : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, GoodAt (fun j => G j f xs) n) (le : Val) :
    ∀ (N : Nat) (xs ys : List Val), xs.length + ys.length ≤ N →
      GoodAt (fun j => mergeM (G j) le xs ys) n
  | 0, xs, ys, h => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy
    rw [show (fun j => mergeM (G j) le [] []) = fun _ => (pure [] : EvalM (List Val)) from
      funext fun j => by rw [mergeM]]
    exact goodAt_const (equiv_pure []) n
  | N + 1, [], ys, _ => by
    rw [show (fun j => mergeM (G j) le [] ys) = fun _ => (pure ys : EvalM (List Val)) from
      funext fun j => by rw [mergeM]]
    exact goodAt_const (equiv_pure ys) n
  | N + 1, x :: xs, [], _ => by
    rw [show (fun j => mergeM (G j) le (x :: xs) []) = fun _ => (pure (x :: xs) : EvalM (List Val)) from
      funext fun j => by rw [mergeM]; intro hh; cases hh]
    exact goodAt_const (equiv_pure _) n
  | N + 1, x :: xs, y :: ys, h => by
    have ih1 := goodAt_mergeM hG le N (x :: xs) ys (by simp only [List.length_cons] at h ⊢; omega)
    have ih2 := goodAt_mergeM hG le N xs (y :: ys) (by simp only [List.length_cons] at h ⊢; omega)
    rw [show (fun j => mergeM (G j) le (x :: xs) (y :: ys)) = fun j => (do
        if ← boolOf (← G j le [x, y]) then
          return x :: (← mergeM (G j) le xs (y :: ys))
        else
          return y :: (← mergeM (G j) le (x :: xs) ys) : EvalM (List Val)) from
      funext fun j => by rw [mergeM]]
    refine goodAt_bind (hG le [x, y]) (fun v => ?_)
    refine goodAt_bind (goodAt_const (equiv_boolOf v) n) (fun b => ?_)
    cases b
    · exact goodAt_bind ih1 (fun r => goodAt_const (equiv_pure _) n)
    · exact goodAt_bind ih2 (fun r => goodAt_const (equiv_pure _) n)


theorem goodAt_mergeSortM {G : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, GoodAt (fun j => G j f xs) n) (le : Val) :
    ∀ (N : Nat) (xs : List Val), xs.length ≤ N → GoodAt (fun j => mergeSortM (G j) le xs) n
  | 0, xs, h => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx
    rw [show (fun j => mergeSortM (G j) le []) = fun _ => (pure [] : EvalM (List Val)) from
      funext fun j => by rw [mergeSortM, dif_pos (by simp)]]
    exact goodAt_const (equiv_pure []) n
  | N + 1, xs, h => by
    by_cases hc : xs.length < 2
    · rw [show (fun j => mergeSortM (G j) le xs) = fun _ => (pure xs : EvalM (List Val)) from
        funext fun j => by rw [mergeSortM, dif_pos hc]]
      exact goodAt_const (equiv_pure xs) n
    · have h1 := goodAt_mergeSortM hG le N (xs.take ((xs.length + 1) / 2))
        (by simp only [List.length_take]; omega)
      have h2 := goodAt_mergeSortM hG le N (xs.drop ((xs.length + 1) / 2))
        (by simp only [List.length_drop]; omega)
      rw [show (fun j => mergeSortM (G j) le xs) = fun j => (do
          let l' ← mergeSortM (G j) le (xs.take ((xs.length + 1) / 2))
          let r' ← mergeSortM (G j) le (xs.drop ((xs.length + 1) / 2))
          mergeM (G j) le l' r' : EvalM (List Val)) from
        funext fun j => by rw [mergeSortM, dif_neg hc]]
      refine goodAt_bind h1 (fun l' => goodAt_bind h2 (fun r' => ?_))
      exact goodAt_mergeM hG le _ l' r' (Nat.le_refl _)


theorem goodAt_searchFwdGo {hit : Nat → Nat → EvalM Bool} {n : Nat} (s : String)
    (hh : ∀ p, GoodAt (fun j => hit j p) n) :
    ∀ (N p : Nat), String.utf8ByteSize s - p ≤ N → GoodAt (fun j => searchFwdGo s (hit j) p) n
  | N, p, h => by
    rw [show (fun j => searchFwdGo s (hit j) p) = fun j => (do
        if ← hit j p then return some p
        else if hp : p ≥ String.utf8ByteSize s then return none
        else searchFwdGo s (hit j) (String.Pos.Raw.next s (posOf p)).byteIdx : EvalM (Option Nat)) from
      funext fun j => by rw [searchFwdGo]]
    refine goodAt_bind (hh p) (fun b => ?_)
    cases b
    · by_cases hp : p ≥ String.utf8ByteSize s
      · simp only [Bool.false_eq_true, if_false, dif_pos hp]
        exact goodAt_const (equiv_pure none) n
      · cases N with
        | zero => omega
        | succ M =>
          have h2 : p < (String.Pos.Raw.next s (posOf p)).byteIdx := String.Pos.Raw.lt_next s (posOf p)
          simp only [Bool.false_eq_true, if_false, dif_neg hp]
          exact goodAt_searchFwdGo s hh M _ (by omega)
    · simp only [if_true]
      exact goodAt_const (equiv_pure (some p)) n
termination_by N => N


theorem goodAt_searchRevGo {hit : Nat → Nat → EvalM Bool} {n : Nat} (s : String)
    (hh : ∀ p, GoodAt (fun j => hit j p) n) :
    ∀ (N cur : Nat), cur ≤ N → GoodAt (fun j => searchRevGo s (hit j) cur) n
  | N, cur, h => by
    by_cases hc : cur = 0
    · rw [show (fun j => searchRevGo s (hit j) cur) = fun _ => (pure none : EvalM (Option Nat)) from
        funext fun j => by rw [searchRevGo, dif_pos hc]]
      exact goodAt_const (equiv_pure none) n
    · cases N with
      | zero => omega
      | succ M =>
        have hne : posOf cur ≠ 0 := by
          intro e
          exact hc (congrArg String.Pos.Raw.byteIdx e)
        have h2 : (String.Pos.Raw.prev s (posOf cur)).byteIdx < cur :=
          String.Pos.Raw.prev_lt_of_pos s (posOf cur) hne
        rw [show (fun j => searchRevGo s (hit j) cur) = fun j => (do
            if ← hit j (String.Pos.Raw.prev s (posOf cur)).byteIdx then
              return some (String.Pos.Raw.prev s (posOf cur)).byteIdx
            else searchRevGo s (hit j) (String.Pos.Raw.prev s (posOf cur)).byteIdx : EvalM (Option Nat)) from
          funext fun j => by rw [searchRevGo, dif_neg hc]]
        refine goodAt_bind (hh _) (fun b => ?_)
        cases b
        · exact goodAt_searchRevGo s hh M _ (by omega)
        · simp only [if_true]
          exact goodAt_const (equiv_pure _) n

theorem goodAt_searchFwd {hit : Nat → Nat → EvalM Bool} {n : Nat} (s : String) (q : Nat)
    (hh : ∀ p, GoodAt (fun j => hit j p) n) :
    GoodAt (fun j => searchFwd s q (hit j)) n := by
  unfold searchFwd
  by_cases hv : String.Pos.Raw.isValid s (posOf q) = true
  · simp only [hv, if_true]
    exact goodAt_searchFwdGo s hh _ q (Nat.le_refl _)
  · simp only [hv, Bool.false_eq_true, if_false]
    exact goodAt_bind (goodAt_const (equiv_refuse _ _) n) (fun _ => goodAt_searchFwdGo s hh _ q (Nat.le_refl _))


/-- A conditional whose test does not depend on the depth index. -/
theorem goodAt_ite' {α : Type} {c : Prop} [Decidable c] {X Y : Nat → EvalM α} {n : Nat}
    (hX : GoodAt X n) (hY : GoodAt Y n) : GoodAt (fun j => if c then X j else Y j) n := by
  by_cases h : c
  · simp only [h, if_true]; exact hX
  · simp only [h, if_false]; exact hY

theorem goodAt_mergeM' {G : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, GoodAt (fun j => G j f xs) n) (le : Val) (xs ys : List Val) :
    GoodAt (fun j => mergeM (G j) le xs ys) n :=
  goodAt_mergeM hG le (xs.length + ys.length) xs ys (Nat.le_refl _)

theorem goodAt_mergeSortM' {G : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, GoodAt (fun j => G j f xs) n) (le : Val) (xs : List Val) :
    GoodAt (fun j => mergeSortM (G j) le xs) n :=
  goodAt_mergeSortM hG le xs.length xs (Nat.le_refl _)

theorem goodAt_searchFwd' {hit : Nat → Nat → EvalM Bool} {n : Nat} (s : String) (q : Nat)
    (hh : ∀ p, GoodAt (fun j => hit j p) n) : GoodAt (fun j => searchFwd s q (hit j)) n :=
  goodAt_searchFwd s q hh

theorem goodAt_searchRev {hit : Nat → Nat → EvalM Bool} {n : Nat} (s : String) (q : Nat)
    (hh : ∀ p, GoodAt (fun j => hit j p) n) : GoodAt (fun j => searchRev s q (hit j)) n := by
  unfold searchRev
  by_cases hv : String.Pos.Raw.isValid s (posOf q) = true
  · simp only [hv, if_true]
    exact goodAt_searchRevGo s hh q q (Nat.le_refl _)
  · simp only [hv, Bool.false_eq_true, if_false]
    exact goodAt_bind (goodAt_const (equiv_refuse _ _) n) (fun _ => goodAt_searchRevGo s hh q q (Nat.le_refl _))

/-- Discharge an `Equiv` goal for a fuel-free action built from the helpers. -/
macro "solve_equiv_leaf" : tactic => `(tactic| first
  | exact equiv_pure _
  | exact equiv_throw _
  | exact equiv_read
  | exact equiv_tick
  | exact equiv_natOf _
  | exact equiv_intOf _
  | exact equiv_boolOf _
  | exact equiv_strOf _
  | exact equiv_charOf _
  | exact equiv_listOf _
  | exact equiv_arrayOf _
  | exact equiv_seqOf _
  | exact equiv_optOf _
  | exact equiv_floatOf _
  | exact equiv_uintOf _
  | exact equiv_sintOf _
  | exact equiv_keyOf _
  | exact equiv_tmapOf _
  | exact equiv_mapOf _
  | exact equiv_orderedKeyOf _
  | exact equiv_orderedKeyOfKind _ _
  | exact equiv_mapKeyOf _ _
  | exact equiv_keyEqM _ _
  | exact equiv_newMap _
  | exact equiv_newTMap _
  | exact equiv_refuse _ _
  | exact equiv_failWith _)

/-- An `Equiv` goal: a leaf, or a bind of leaves (any depth). -/
macro "solve_equiv" : tactic => `(tactic| repeat' (first | solve_equiv_leaf | refine equiv_bind ?_ (fun _ => ?_)))

end Correctness.Eval
