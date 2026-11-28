-- !benchmark @start import type=solution

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux

-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux

@[reducible, simp]
def cubeElements_precond (a : Array Int) : Prop :=
  -- !benchmark @start precond
  True
  -- !benchmark @end precond


-- !benchmark @start code_aux

-- !benchmark @end code_aux


def cubeElements (a : Array Int) (h_precond : cubeElements_precond (a)) : Array Int :=
  -- !benchmark @start code
  a.map (fun x => x * x * x)
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] cubeElements
