/-!
# `runtime/ts/runtime.ts`: `mergeSort` equals `List.mergeSort` (M4, beyond arithmetic)

A JavaScript array is a Lean `List` of its elements in index order (as in `TSList.lean`);
the comparison `le` is a pure function `A → A → Bool` (a generated closure is pure).
The runtime's `mergeSort` is Lean's algorithm, so the claim is equality, with no
assumption on `le` (it need not be a total preorder).

The `while` loops are transcribed as recursive functions over the loop's variables `i`, `j`
and `out`; each is proved to do what the loop does (`mergeLoop_spec`, `drain_spec`). Host
clauses (ECMA-262, all trivial here): `xs.slice(a, b)` copies elements `a … b - 1` (`take`
and `drop` of the list), `Math.floor((n + 1) / 2)` is `(n + 1) / 2` on a natural number
(division of two non-negative integers, exact), `out.push(x)` appends `x`.
-/

namespace Correctness.Runtime.TSSort

variable {A : Type} [Inhabited A]

/-- -- model: `xs.slice(0, mid)` and `xs.slice(mid)` (ECMA-262, `Array.prototype.slice`
with non-negative bounds): the first `mid` elements and the rest. -/
def jsSliceTo (xs : List A) (mid : Nat) : List A := xs.take mid

def jsSliceFrom (xs : List A) (mid : Nat) : List A := xs.drop mid

/-- -- model: `Math.floor((n + 1) / 2)` for a length `n`: the quotient of two natural numbers
is exact in a `number` below 2^53, and `floor` of it is the Euclidean quotient. -/
def jsHalf (n : Nat) : Nat := (n + 1) / 2

/-- The first `while`: `while (i < l.length && j < r.length) { if (le(l[i]!, r[j]!))
out.push(l[i++]!); else out.push(r[j++]!); }`. It returns the final `i`, `j` and `out`. -/
def mergeLoop (le : A → A → Bool) (l r : List A) (i j : Nat) (out : List A) :
    Nat × Nat × List A :=
  if h : i < l.length ∧ j < r.length then
    if le (l[i]!) (r[j]!) then mergeLoop le l r (i + 1) j (out ++ [l[i]!])
    else mergeLoop le l r i (j + 1) (out ++ [r[j]!])
  else (i, j, out)
termination_by (l.length - i) + (r.length - j)

/-- `while (i < l.length) out.push(l[i++]!)`. -/
def drain (l : List A) (i : Nat) (out : List A) : List A :=
  if i < l.length then drain l (i + 1) (out ++ [l[i]!]) else out
termination_by l.length - i

/- source: runtime/ts/runtime.ts
export function mergeSort<A>(xs: readonly A[], le: (a: A, b: A) => boolean): readonly A[] {
  if (xs.length < 2) return xs;
  const mid = Math.floor((xs.length + 1) / 2);
  const l = mergeSort(xs.slice(0, mid), le);
  const r = mergeSort(xs.slice(mid), le);
  const out: A[] = [];
  let i = 0;
  let j = 0;
  while (i < l.length && j < r.length) {
    if (le(l[i]!, r[j]!)) out.push(l[i++]!);
    else out.push(r[j++]!);
  }
  while (i < l.length) out.push(l[i++]!);
  while (j < r.length) out.push(r[j++]!);
  return out;
}
-/
def mergeSort (le : A → A → Bool) (xs : List A) : List A :=
  if xs.length < 2 then xs
  else
    let mid := jsHalf xs.length
    let l := mergeSort le (jsSliceTo xs mid)
    let r := mergeSort le (jsSliceFrom xs mid)
    let st := mergeLoop le l r 0 0 []
    drain r st.2.1 (drain l st.1 st.2.2)
termination_by xs.length
decreasing_by
  all_goals simp_wf
  all_goals simp [jsSliceTo, jsSliceFrom, jsHalf]
  all_goals omega

theorem mergeLoop_spec (le : A → A → Bool) (l r : List A) :
    ∀ (i j : Nat) (out : List A),
      (mergeLoop le l r i j out).2.2 ++ l.drop (mergeLoop le l r i j out).1
        ++ r.drop (mergeLoop le l r i j out).2.1 = out ++ List.merge (l.drop i) (r.drop j) le := by
  intro i j out
  induction i, j, out using mergeLoop.induct (le := le) (l := l) (r := r) with
  | case1 i j out h hle ih =>
    rw [mergeLoop]
    simp only [h, hle, and_self, dite_true, if_true]
    rw [ih]
    have hi : i < l.length := h.1
    have hj : j < r.length := h.2
    rw [getElem!_pos l i hi]
    have e1 : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
    have e2 : r.drop j = r[j] :: r.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [getElem!_pos l i hi] at hle
    rw [getElem!_pos r j hj] at hle
    rw [e1, e2, List.merge, if_pos hle]
    simp
  | case2 i j out h hle ih =>
    rw [mergeLoop]
    simp only [h, hle, and_self, dite_true]
    simp only [Bool.false_eq_true, if_false]
    rw [ih]
    have hi : i < l.length := h.1
    have hj : j < r.length := h.2
    rw [getElem!_pos r j hj]
    have e1 : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
    have e2 : r.drop j = r[j] :: r.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [getElem!_pos l i hi, getElem!_pos r j hj] at hle
    rw [e1, e2, List.merge, if_neg (by simpa using hle)]
    simp
  | case3 i j out h =>
    rw [mergeLoop]
    simp only [h, dite_false]
    by_cases hi : i < l.length
    · have hj : r.length ≤ j := Nat.le_of_not_lt (fun hc => h ⟨hi, hc⟩)
      rw [List.drop_of_length_le hj, List.merge_right]
      simp
    · rw [List.drop_of_length_le (by omega : l.length ≤ i), List.nil_merge]
      simp

theorem drain_spec (l : List A) : ∀ (i : Nat) (out : List A), drain l i out = out ++ l.drop i := by
  intro i out
  induction i, out using drain.induct (l := l) with
  | case1 i out h ih =>
    rw [drain, if_pos h, ih, getElem!_pos l i h, List.drop_eq_getElem_cons h]
    simp
  | case2 i out h =>
    rw [drain, if_neg h, List.drop_of_length_le (by omega)]
    simp

/-- Lean's definition, unfolded one step on a list of length at least two. -/
theorem leanMergeSort_split (le : A → A → Bool) (xs : List A) (h : 2 ≤ xs.length) :
    List.mergeSort xs le =
      List.merge (List.mergeSort (xs.take ((xs.length + 1) / 2)) le)
        (List.mergeSort (xs.drop ((xs.length + 1) / 2)) le) le := by
  match xs, h with
  | a :: b :: t, _ =>
    rw [List.mergeSort]
    simp [List.MergeSort.Internal.splitInTwo, List.splitAt_eq]

/-- The three loops together: the merge of `l` and `r`. -/
theorem finish_eq (le : A → A → Bool) (l r : List A) :
    drain r (mergeLoop le l r 0 0 []).2.1 (drain l (mergeLoop le l r 0 0 []).1
      (mergeLoop le l r 0 0 []).2.2) = List.merge l r le := by
  have := mergeLoop_spec le l r 0 0 []
  simp only [List.drop_zero, List.nil_append] at this
  rw [drain_spec, drain_spec]
  simpa [List.append_assoc] using this

/-- The runtime's `mergeSort` is `List.mergeSort`, for every `le`. -/
theorem mergeSort_correct (le : A → A → Bool) (xs : List A) :
    mergeSort le xs = List.mergeSort xs le := by
  induction xs using mergeSort.induct (le := le) with
  | case1 xs h =>
    rw [mergeSort, if_pos h]
    match xs, h with
    | [], _ => simp
    | [a], _ => simp
    | a :: b :: t, h => exact absurd h (by simp)
  | case2 xs h mid ihl ihr =>
    rw [mergeSort, if_neg h]
    have h2 : 2 ≤ xs.length := by omega
    rw [leanMergeSort_split le xs h2]
    have ihl' : mergeSort le (xs.take ((xs.length + 1) / 2))
        = (xs.take ((xs.length + 1) / 2)).mergeSort le := ihl
    have ihr' : mergeSort le (xs.drop ((xs.length + 1) / 2))
        = (xs.drop ((xs.length + 1) / 2)).mergeSort le := ihr
    simp only [jsSliceTo, jsSliceFrom, jsHalf]
    rw [ihl', ihr']
    exact finish_eq le _ _
