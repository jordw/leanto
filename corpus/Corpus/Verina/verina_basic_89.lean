-- !benchmark @start import type=solution

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux

-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux
@[reducible, simp]
def SetToSeq_precond (s : List Int) : Prop :=
  -- !benchmark @start precond
  True
  -- !benchmark @end precond


-- !benchmark @start code_aux

-- !benchmark @end code_aux


def SetToSeq (s : List Int) (h_precond : SetToSeq_precond (s)) : List Int :=
  -- !benchmark @start code
  s.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] SetToSeq
