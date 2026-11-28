-- !benchmark @start import type=solution
import Std.Data.HashSet
-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux
def inArray (a : Array Int) (x : Int) : Bool :=
  a.any (fun y => y = x)
-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux

@[reducible, simp]
def dissimilarElements_precond (a : Array Int) (b : Array Int) : Prop :=
  -- !benchmark @start precond
  True
  -- !benchmark @end precond


-- !benchmark @start code_aux
-- !benchmark @end code_aux


def dissimilarElements (a : Array Int) (b : Array Int) (h_precond : dissimilarElements_precond (a) (b)) : Array Int :=
  -- !benchmark @start code
  let res := a.foldl (fun acc x => if !inArray b x then acc.insert x else acc) Std.HashSet.emptyWithCapacity
  let res := b.foldl (fun acc x => if !inArray a x then acc.insert x else acc) res
  (res.toList.mergeSort (· ≤ ·)).toArray
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] dissimilarElements
