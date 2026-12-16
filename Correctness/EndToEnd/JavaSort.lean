import Correctness.EndToEnd.JavaArrays

/-!
# Java link: `List.mergeSort` (`Rt.mergeSort`)

`Rt.mergeSort` is Lean's algorithm (split after `(n + 1) / 2`, sort both
halves, merge taking from the left when `le x y`), written with indices and
loops. Run in the evaluator's monad it is the evaluator's `mergeSortM`, the same
comparator applications in the same order (`jMergeSort_eq`), so the link needs
nothing of the comparator. Its `xs.size() + 1` is an `int`: the link assumes
fewer than `Integer.MAX_VALUE` elements.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval

/-! ## Models -/

-- model: `int` `+` wraps modulo 2^32 (JLS §15.18.2) and `/` rounds toward zero (JLS §15.17.2).
def jIAdd (a b : Int) : Int := jIntValue (a + b)
def jIDiv (a b : Int) : Int := a.tdiv b

/-- `le.apply(x, y)`, a `Boolean` (as `jApplyBool`). -/
def jApplyBool2 (ap : Val → List Val → EvalM Val) (f : Val) (x y : Val) : EvalM Bool := do
  boolOf (← jApply ap f [x, y])

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> mergeSort(List<A> xs, BiFunction<A, A, Boolean> le) {
    if (xs.size() < 2) return xs;
    int mid = (xs.size() + 1) / 2;
    List<A> l = mergeSort(xs.subList(0, mid), le);
    List<A> r = mergeSort(xs.subList(mid, xs.size()), le);
    List<A> out = new ArrayList<>(xs.size());
    int i = 0;
    int j = 0;
    while (i < l.size() && j < r.size()) {
      if (le.apply(l.get(i), r.get(j))) out.add(l.get(i++));
      else out.add(r.get(j++));
    }
    while (i < l.size()) out.add(l.get(i++));
    while (j < r.size()) out.add(r.get(j++));
    return frozen(out);
  }
-/
/-- A tail loop of `Rt.mergeSort`'s merge: `l`'s elements from index `i` (the `getD` is never
reached: `i < l.size()`). -/
def jCopyLoop (l : List Val) : Int → List Val → List Val
  | i, out =>
    if i < jSize l then jCopyLoop l (i + 1) (jArrayListAdd out ((jGet? l i.toNat).getD .unit)) else out
termination_by i => (jSize l - i).toNat

/-- The first loop of `Rt.mergeSort`'s merge, then the two tail loops. -/
def jMergeLoop (ap : Val → List Val → EvalM Val) (f : Val) (l r : List Val) :
    Int → Int → List Val → EvalM (List Val)
  | i, j, out =>
    if h : jAnd (jLt i (jSize l)) (jLt j (jSize r)) then do
      if (← jApplyBool2 ap f ((jGet? l i.toNat).getD .unit) ((jGet? r j.toNat).getD .unit)) then
        jMergeLoop ap f l r (i + 1) j (jArrayListAdd out ((jGet? l i.toNat).getD .unit))
      else jMergeLoop ap f l r i (j + 1) (jArrayListAdd out ((jGet? r j.toNat).getD .unit))
    else pure (jCopyLoop r j (jCopyLoop l i out))
termination_by i j => (jSize l - i).toNat + (jSize r - j).toNat
decreasing_by
  all_goals
    simp only [jAnd, jLt, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

/-- `int mid = (xs.size() + 1) / 2;` -/
def jMid (xs : List Val) : Int := jIDiv (jIAdd (jSize xs) 1) 2

/-- `Rt.mergeSort`. Where a half would not be shorter, `subList` throws
(`IndexOutOfBoundsException`, for a negative `mid`: `xs.size() + 1` overflowing at
`Integer.MAX_VALUE` elements), modelled as a failure; for fewer elements the halves are
always shorter (`jMergeSort_eq`). -/
def jMergeSort (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) : EvalM (List Val) :=
  if jLt (jSize xs) 2 then pure xs else
    if _h : (jSubList xs 0 (jMid xs)).length < xs.length ∧
        (jSubList xs (jMid xs) (jSize xs)).length < xs.length then do
      let l ← jMergeSort ap f (jSubList xs 0 (jMid xs))
      let r ← jMergeSort ap f (jSubList xs (jMid xs) (jSize xs))
      let out ← jMergeLoop ap f l r 0 0 jListOf
      pure (frozen out)
    else failWith "IndexOutOfBoundsException"
termination_by xs.length
decreasing_by all_goals omega

/-! ## Statement -/

def JLListMergeSort : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
  (xs : List Val) (f v : Val), xs.length < 2147483647 →
  runM (evalPrim ap .list_merge_sort [.list xs, f]) p s = .ok (v, s') →
  runM (do return Val.list (← jMergeSort ap f xs)) p s = .ok (v, s')

/-! ## Proofs -/

theorem jCopyLoop_eq (l : List Val) : ∀ (n i : Nat) (out : List Val), l.length - i = n →
    jCopyLoop l i out = out ++ l.drop i
  | 0, i, out, hn => by
    rw [jCopyLoop, ite_eq_right_of_eq_false _ _ (eq_false (by simp only [jSize]; omega)),
      List.drop_of_length_le (by omega)]
    simp
  | n + 1, i, out, hn => by
    have hi : i < l.length := by omega
    rw [jCopyLoop, ite_eq_left_of_eq_true _ _ (eq_true (by simp only [jSize]; omega))]
    simp only [jGet?, Int.toNat_natCast, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [show ((i : Int) + 1) = ((i + 1 : Nat) : Int) by omega, jCopyLoop_eq l n (i + 1) _ (by omega),
      List.drop_eq_getElem_cons hi]
    simp [jArrayListAdd]

theorem mergeM_nil_right (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) :
    mergeM ap f xs [] = pure xs := by
  cases xs <;> rw [mergeM] <;> simp

theorem jMergeLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) (l r : List Val) :
    ∀ (n i j : Nat) (out : List Val), l.length - i + (r.length - j) = n → i ≤ l.length → j ≤ r.length →
    jMergeLoop ap f l r i j out = (do let m ← mergeM ap f (l.drop i) (r.drop j); pure (out ++ m))
  | n, i, j, out, hn, hi, hj => by
    rw [jMergeLoop]
    by_cases hc : i < l.length ∧ j < r.length
    · obtain ⟨hil, hjr⟩ := hc
      have hc' : jAnd (jLt i (jSize l)) (jLt j (jSize r)) = true := by simp [jAnd, jLt, jSize]; omega
      simp only [hc', ↓reduceDIte]
      simp only [jGet?, Int.toNat_natCast, List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hjr,
        Option.getD_some, List.drop_eq_getElem_cons hil, List.drop_eq_getElem_cons hjr]
      rw [mergeM]
      simp only [jApplyBool2, jApply, bind_assoc]
      congr 1; funext fv
      congr 1; funext b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show ((j : Int) + 1) = ((j + 1 : Nat) : Int) by omega,
          jMergeLoop_eq ap f l r (l.length - i + (r.length - (j + 1))) i (j + 1) _ rfl hi (by omega),
          ← List.drop_eq_getElem_cons hil]
        simp [jArrayListAdd]
      · simp only [↓reduceIte]
        rw [show ((i : Int) + 1) = ((i + 1 : Nat) : Int) by omega,
          jMergeLoop_eq ap f l r (l.length - (i + 1) + (r.length - j)) (i + 1) j _ rfl (by omega) hj,
          ← List.drop_eq_getElem_cons hjr]
        simp [jArrayListAdd]
    · have hc' : jAnd (jLt i (jSize l)) (jLt j (jSize r)) = false := by simp [jAnd, jLt, jSize]; omega
      simp only [hc', Bool.false_eq_true, ↓reduceDIte]
      rw [jCopyLoop_eq l _ i out rfl, jCopyLoop_eq r _ j _ rfl]
      by_cases hil : i < l.length
      · have hjr : r.length ≤ j := by omega
        rw [List.drop_of_length_le hjr, mergeM_nil_right]
        simp
      · rw [List.drop_of_length_le (show l.length ≤ i by omega), mergeM]
        simp
termination_by n => n
decreasing_by all_goals omega

theorem jMergeSort_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (n : Nat) (xs : List Val), xs.length = n → n < 2147483647 → jMergeSort ap f xs = mergeSortM ap f xs
  | n, xs, hn, hmax => by
    rw [jMergeSort, mergeSortM]
    have c : jLt (jSize xs) 2 = decide (xs.length < 2) := by
      simp only [jLt, jSize]; exact decide_eq_decide.mpr (by omega)
    rw [c]
    by_cases h2 : xs.length < 2
    · simp [h2]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      have hmid : jMid xs = (((xs.length + 1) / 2 : Nat) : Int) := by
        simp only [jMid, jIDiv, jIAdd, jSize]
        rw [jIntValue_small (by omega) (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]
        omega
      have hl : jSubList xs 0 (jMid xs) = xs.take ((xs.length + 1) / 2) := by
        rw [hmid]; simp only [jSubList, Int.sub_zero, Int.toNat_natCast]; rfl
      have hr : jSubList xs (jMid xs) (jSize xs) = xs.drop ((xs.length + 1) / 2) := by
        rw [hmid]; simp only [jSubList, jSize, Int.toNat_natCast]
        rw [List.take_of_length_le (by simp; omega)]
      have hlt : (xs.take ((xs.length + 1) / 2)).length < xs.length ∧
          (xs.drop ((xs.length + 1) / 2)).length < xs.length := by
        simp only [List.length_take, List.length_drop]; omega
      have hc : (jSubList xs 0 (jMid xs)).length < xs.length ∧
          (jSubList xs (jMid xs) (jSize xs)).length < xs.length := by rw [hl, hr]; exact hlt
      simp only [hc, and_self, dite_true]
      rw [hl, hr, jMergeSort_eq ap f _ (xs.take ((xs.length + 1) / 2)) rfl (by rw [List.length_take]; omega),
        jMergeSort_eq ap f _ (xs.drop ((xs.length + 1) / 2)) rfl (by rw [List.length_drop]; omega)]
      refine congrArg (_ >>= ·) (funext fun l => ?_)
      refine congrArg (_ >>= ·) (funext fun r => ?_)
      have hm := jMergeLoop_eq ap f l r _ 0 0 jListOf rfl (Nat.zero_le _) (Nat.zero_le _)
      simp only [Int.natCast_zero] at hm
      rw [hm]
      simp only [jListOf, List.nil_append, frozen, bind_pure, List.drop_zero]
termination_by n => n
decreasing_by all_goals (subst hn; simp; omega)

theorem jlink_list_merge_sort : JLListMergeSort := by
  intro ap p s s' xs f v hmax h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf, seqVal] at h
  rw [jMergeSort_eq ap f _ xs rfl hmax]
  simpa using h

end Correctness.EndToEnd
