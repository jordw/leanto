import Correctness.EndToEnd.RubyMaps
import Correctness.EndToEnd.JavaClosures

/-!
# Ruby links: `bool_eq`, `nat_shr`, `array_empty`, `list_find`, `array_modify`,
`array_erase_idx_bang`, `list_merge_sort`

`bool_eq` and `nat_shr` print `==` and `>>`, and `array_empty` prints `[]`. The others call the
runtime (runtime/rb/lib/leanto/runtime.rb, quoted below). `list_find` returns at the first
element its block accepts, so it runs a prefix of the evaluator's applications (which decide
every element first): its link says it finds the same value, as `list_any`'s does.
`array_modify` runs the closure once, on the element at `i`, as the evaluator does.
`merge_sort` is Lean's algorithm with indices (split after `(n + 1) / 2`, merge taking from
the left when `le x y`): the evaluator's `mergeSortM`, the same comparator applications in the
same order (`rbMergeSort_eq`, after Java's `jMergeSort_eq`; Ruby's Integers need no bound).
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open Correctness.Runtime.Ruby

/-! ## Models -/

-- model: `true == b` and `false == b` are true iff `b` is the same object (TrueClass#==,
-- FalseClass#==): on the booleans, equality.
def rbBoolEq (a b : Bool) : Bool := decide (a = b)

/-- `a >> b`, on `Integer`s: floor division by `2^b` (`HostRbShr`, Correctness/Runtime/Ruby.lean). -/
def rbNatShr (a b : Int) : Int := HostRbShr a b.toNat

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_find(xs)
      if xs.is_a?(Array)
        xs.each { |x| return Some.new(x) if yield(x) }
      else
        while xs
          return Some.new(xs.head) if yield(xs.head)

          xs = xs.tail
        end
      end
      NONE
    end
-/
-- model: `xs.each { |x| … }` runs the block on the elements in order; `return` inside it
-- returns from `list_find` (Array#each; doc/syntax/calling_methods.rdoc, blocks). Both loops
-- run the block on the elements in order and return at the first one it accepts.
def rbFind (ap : Val → List Val → EvalM Val) (f : Val) : List Val → EvalM (Option Val)
  | [] => pure rbNone
  | x :: xs => do if (← rbYieldBool ap f x) then pure (rbSome x) else rbFind ap f xs

def rbListFind (ap : Val → List Val → EvalM Val) (f : Val) (q : RSeq) : EvalM (Option Val) :=
  rbFind ap f q.elems

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_modify(xs, i, f)
      xs = seq_a(xs)
      return xs if i >= xs.length

      xs.dup.tap { |out| out[i] = f.(xs[i]) }
    end
-/
-- model: `xs[i]`, for `0 <= i < xs.length`, is the element at `i` (Array#[]); `xs.dup` is a
-- new Array of the same elements and `out[i] = y` replaces its element at `i` (Array#dup,
-- Array#[]=; `tap` returns its receiver).
def rbArrayModify (ap : Val → List Val → EvalM Val) (f : Val) (q : RSeq) (i : Nat) :
    EvalM (List Val) :=
  let xs := rbSeqA q
  if i ≥ xs.length then pure xs
  else do
    let y ← rbCall ap f [xs.getD i .unit]
    pure (xs.set i y)

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_erase_idx_bang(xs, i) = (xs = seq_a(xs)) && i < xs.length ? erase_idx(xs, i) : []
-/
/- source: runtime/rb/lib/leanto/runtime.rb
    def erase_idx(xs, i)
      return xs if i >= xs.length

      xs[0...i] + xs[(i + 1)..]
    end
-/
-- model: `a && b ? c : d` is `(a && b) ? c : d` (doc/syntax/precedence.rdoc); an Array is
-- truthy, so the test is `i < xs.length`. `xs[0...i]` and `xs[(i + 1)..]` are the elements
-- before `i` and after it, and `+` concatenates (Array#[] with a Range, Array#+).
def rbArrayEraseIdxBang (q : RSeq) (i : Nat) : List Val :=
  let xs := rbSeqA q
  if i < xs.length then (if i ≥ xs.length then xs else xs.take i ++ xs.drop (i + 1)) else []

/- source: runtime/rb/lib/leanto/runtime.rb
    def merge_sort(xs, le)
      return xs if xs.length < 2

      mid = (xs.length + 1) / 2
      l = merge_sort(xs[0...mid], le)
      r = merge_sort(xs[mid..], le)
      out = []
      i = j = 0
      while i < l.length && j < r.length
        if le.(l[i], r[j])
          out << l[i]
          i += 1
        else
          out << r[j]
          j += 1
        end
      end
      out.concat(l[i..]).concat(r[j..])
    end
-/
-- model: the `while` loop runs while both indices are in range; `le.(a, b)` calls the
-- comparator (Proc#call), tested for truth as `if` does (`boolOf`, as `rbYieldBool`); `out <<
-- x` appends (Array#<<); `l[i]`, `0 <= i < l.length`, is the element at `i`; `l[i..]`, for
-- `i <= l.length`, is the elements from `i` (Array#[] with a Range); `concat` appends
-- (Array#concat). The `getD` is never reached: `i < l.length`.
/-- `merge_sort`'s `while` loop and the two `concat`s. -/
def rbMergeLoop (ap : Val → List Val → EvalM Val) (f : Val) (l r : List Val) :
    Nat → Nat → List Val → EvalM (List Val)
  | i, j, out =>
    if _h : i < l.length ∧ j < r.length then do
      if (← boolOf (← rbCall ap f [l.getD i .unit, r.getD j .unit])) then
        rbMergeLoop ap f l r (i + 1) j (out ++ [l.getD i .unit])
      else rbMergeLoop ap f l r i (j + 1) (out ++ [r.getD j .unit])
    else pure (out ++ l.drop i ++ r.drop j)
termination_by i j => (l.length - i) + (r.length - j)
decreasing_by all_goals omega

-- model: `xs[0...mid]` is the first `mid` elements and `xs[mid..]` the rest (Array#[] with a
-- Range); `(xs.length + 1) / 2` on non-negative Integers is the Nat division.
def rbMergeSort (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) : EvalM (List Val) :=
  if _h : xs.length < 2 then pure xs else do
    let mid := (xs.length + 1) / 2
    let l ← rbMergeSort ap f (xs.take mid)
    let r ← rbMergeSort ap f (xs.drop mid)
    rbMergeLoop ap f l r 0 0 []
termination_by xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop]; omega)

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_merge_sort(xs, le) = same_kind(xs, merge_sort(seq_a(xs), le))
-/
def rbListMergeSort (ap : Val → List Val → EvalM Val) (f : Val) (q : RSeq) : EvalM RSeq := do
  return rbSameKind q (← rbMergeSort ap f (rbSeqA q))

/-! ## Statements -/

def RLBoolEq : Prop := ∀ (a b : Bool) v, RRan .bool_eq [.bool a, .bool b] v → v = .bool (rbBoolEq a b)

def RLArrayEmpty : Prop := ∀ v, RRan .array_empty [] v → v = .array #[]

def RLListFind : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f a : Val) (q : RSeq) (v : Val),
    rseqOf a = some q → runM (evalPrim ap .list_find [f, a]) p s = .ok (v, s') →
    ∃ s'', runM (do return Val.opt (← rbListFind ap f q)) p s = .ok (v, s'')

def RLArrayModify : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (a f : Val) (q : RSeq) (i : Nat)
    (v : Val), rseqOf a = some q → runM (evalPrim ap .array_modify [a, .nat i, f]) p s = .ok (v, s') →
    runM (do return Val.array (← rbArrayModify ap f q i).toArray) p s = .ok (v, s')

def RLArrayEraseIdxBang : Prop :=
  ∀ (a : Val) (q : RSeq) (i : Nat) v, rseqOf a = some q → RRan .array_erase_idx_bang [a, .nat i] v →
    v = .array (rbArrayEraseIdxBang q i).toArray

def RLListMergeSort : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (a f : Val) (q : RSeq) (v : Val),
    rseqOf a = some q → runM (evalPrim ap .list_merge_sort [a, f]) p s = .ok (v, s') →
    runM (do return (← rbListMergeSort ap f q).val) p s = .ok (v, s')

/-! ## Proofs -/

theorem rlink_bool_eq : RLBoolEq := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have := rb_arms_bool_bin (f := fun x y => x == y) (fun {_ _} => by unfold evalPrimArms; rfl)
    (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [this]; cases a <;> cases b <;> rfl

theorem arms_nat_shr' (h : runM (evalPrimArms ap .nat_shr [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (Nat.shiftRight x y) ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem rlink_nat_shr : RNatBin .nat_shr rbNatShr := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_nat_shr' (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  refine ⟨_, hv, ?_⟩
  unfold rbNatShr HostRbShr HostRbFloorDiv
  rw [Int.toNat_natCast, show a.shiftRight b = a >>> b from rfl, Nat.shiftRight_eq_div_pow]
  have : ((2 : Int) ^ b) = ((2 ^ b : Nat) : Int) := by push_cast; rfl
  rw [this, Int.fdiv_eq_ediv]
  simp only [Int.natCast_ediv, Int.natCast_pow, Int.cast_ofNat_Int]
  rw [ite_eq_left (.inl (Int.pow_nonneg (by decide)))]
  simp

theorem rlink_array_empty : RLArrayEmpty := by
  rintro v ⟨ap, p, s, s', h⟩
  have h1 := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h1; dsimp only at h1
  exact (runM_pure_ok' h1).1

theorem rbFind_eq (ap : Val → List Val → EvalM Val) (f : Val) : ∀ xs, rbFind ap f xs = jFind ap f xs
  | [] => rfl
  | x :: xs => by simp only [rbFind, jFind, rbYieldBool_eq, rbFind_eq ap f xs, rbSome, jOptOf]

theorem rlink_list_find : RLListFind := by
  intro ap p s s' f a q v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [rseqOf_elems hq] at h1; cases h1
  obtain ⟨bs, s3, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
  obtain ⟨s'', h5⟩ := jFind_prefix ap f p _ s bs _ h3
  refine ⟨s'', ?_⟩
  rw [rbListFind, rbFind_eq]
  exact runM_bind_ok _ _ _ _ _ _ h5

theorem rlink_array_modify : RLArrayModify := by
  intro ap p s s' a f q i v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨xs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [arrayOf_q hq] at h1; cases h1
  dsimp only [natOf] at h2; simp only [pure_bind] at h2
  unfold rbArrayModify
  rw [rbSeqA_elems]
  by_cases hi : i < q.elems.length
  · simp only [List.size_toArray, hi, ↓reduceDIte] at h2
    simp only [show ¬ i ≥ q.elems.length by omega, ↓reduceIte, rbCall, bind_assoc, pure_bind,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simpa [Array.set!, Array.setIfInBounds, hi] using h2
  · simp only [List.size_toArray, hi, ↓reduceDIte] at h2
    simp only [show i ≥ q.elems.length by omega, ↓reduceIte, pure_bind]
    exact h2

theorem rlink_array_erase_idx_bang : RLArrayEraseIdxBang := by
  rintro a q i v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨xs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [arrayOf_q hq] at h1; cases h1
  dsimp only [natOf] at h2; simp only [pure_bind] at h2
  unfold rbArrayEraseIdxBang
  rw [rbSeqA_elems]
  by_cases hi : i < q.elems.length
  · simp only [List.size_toArray, hi, ↓reduceIte] at h2
    rw [(runM_pure_ok' h2).1]
    simp only [hi, ↓reduceIte, show ¬ i ≥ q.elems.length by omega]
    congr 1
    apply Array.ext'
    simp [Array.eraseIdx!, hi, List.eraseIdx_eq_take_drop_succ]
  · simp only [List.size_toArray, hi, ↓reduceIte] at h2
    rw [(runM_pure_ok' h2).1]
    simp [hi]

theorem mergeM_nil_right' (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) :
    mergeM ap f xs [] = pure xs := by
  cases xs <;> rw [mergeM] <;> simp

theorem rbMergeLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) (l r : List Val) :
    ∀ (n i j : Nat) (out : List Val), l.length - i + (r.length - j) = n → i ≤ l.length → j ≤ r.length →
    rbMergeLoop ap f l r i j out = (do let m ← mergeM ap f (l.drop i) (r.drop j); pure (out ++ m))
  | n, i, j, out, hn, hi, hj => by
    rw [rbMergeLoop]
    by_cases hc : i < l.length ∧ j < r.length
    · obtain ⟨hil, hjr⟩ := hc
      simp only [hil, hjr, and_self, ↓reduceDIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hjr, Option.getD_some,
        List.drop_eq_getElem_cons hil, List.drop_eq_getElem_cons hjr]
      rw [mergeM]
      simp only [rbCall, bind_assoc]
      congr 1; funext fv
      congr 1; funext b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [rbMergeLoop_eq ap f l r (l.length - i + (r.length - (j + 1))) i (j + 1) _ rfl hi (by omega),
          ← List.drop_eq_getElem_cons hil]
        simp
      · simp only [↓reduceIte]
        rw [rbMergeLoop_eq ap f l r (l.length - (i + 1) + (r.length - j)) (i + 1) j _ rfl (by omega) hj,
          ← List.drop_eq_getElem_cons hjr]
        simp
    · simp only [hc, ↓reduceDIte]
      by_cases hil : i < l.length
      · have hjr : r.length ≤ j := by omega
        rw [List.drop_of_length_le hjr, mergeM_nil_right']
        simp
      · rw [List.drop_of_length_le (show l.length ≤ i by omega), mergeM]
        simp
termination_by n => n
decreasing_by all_goals omega

theorem rbMergeSort_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (n : Nat) (xs : List Val), xs.length = n → rbMergeSort ap f xs = mergeSortM ap f xs
  | n, xs, hn => by
    rw [rbMergeSort, mergeSortM]
    by_cases h2 : xs.length < 2
    · simp [h2]
    · simp only [h2, ↓reduceDIte]
      rw [rbMergeSort_eq ap f _ (xs.take ((xs.length + 1) / 2)) rfl,
        rbMergeSort_eq ap f _ (xs.drop ((xs.length + 1) / 2)) rfl]
      refine congrArg (_ >>= ·) (funext fun l => ?_)
      refine congrArg (_ >>= ·) (funext fun r => ?_)
      rw [rbMergeLoop_eq ap f l r _ 0 0 [] rfl (Nat.zero_le _) (Nat.zero_le _)]
      simp
termination_by n => n
decreasing_by all_goals (subst hn; simp; omega)

theorem rlink_list_merge_sort : RLListMergeSort := by
  intro ap p s s' a f q v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [rseqOf_elems hq] at h1; cases h1
  simp only [rbListMergeSort, rbSeqA_elems, rbMergeSort_eq ap f _ q.elems rfl, bind_assoc, pure_bind,
    rbSameKind_val]
  exact h2

/-- info: 'Correctness.EndToEnd.rlink_list_merge_sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.rlink_list_merge_sort

/-- info: 'Correctness.EndToEnd.rlink_list_find' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.rlink_list_find

end Correctness.EndToEnd
