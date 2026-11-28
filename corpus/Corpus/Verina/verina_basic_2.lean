-- !benchmark @start import type=solution

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux

-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux

@[reducible, simp]
def findSmallest_precond (s : Array Nat) : Prop :=
  -- !benchmark @start precond
  True
  -- !benchmark @end precond


-- !benchmark @start code_aux

-- !benchmark @end code_aux


def findSmallest (s : Array Nat) (h_precond : findSmallest_precond (s)) : Option Nat :=
  -- !benchmark @start code
  s.toList.min?
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] findSmallest
