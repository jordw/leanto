-- !benchmark @start import type=solution

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux

-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux

@[reducible, simp]
def differenceMinMax_precond (a : Array Int) : Prop :=
  -- !benchmark @start precond
  a.size > 0
  -- !benchmark @end precond


-- !benchmark @start code_aux

-- !benchmark @end code_aux


def differenceMinMax (a : Array Int) (h_precond : differenceMinMax_precond (a)) : Int :=
  -- !benchmark @start code
  let rec loop (i : Nat) (minVal maxVal : Int) : Int :=
    if i < a.size then
      let x := a[i]!
      let newMin := if x < minVal then x else minVal
      let newMax := if x > maxVal then x else maxVal
      loop (i + 1) newMin newMax
    else
      maxVal - minVal
  loop 1 (a[0]!) (a[0]!)
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] differenceMinMax
