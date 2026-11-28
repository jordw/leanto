-- !benchmark @start import type=solution

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux

-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux
@[reducible, simp]
def UpdateElements_precond (a : Array Int) : Prop :=
  -- !benchmark @start precond
  a.size ≥ 8
  -- !benchmark @end precond


-- !benchmark @start code_aux

-- !benchmark @end code_aux


def UpdateElements (a : Array Int) (h_precond : UpdateElements_precond (a)) : Array Int :=
  -- !benchmark @start code
  let a1 := a.set! 4 ((a[4]!) + 3)
  let a2 := a1.set! 7 516
  a2
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] UpdateElements
