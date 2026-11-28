-- !benchmark @start import type=solution

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux

-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux
@[reducible]
def moveZeroes_precond (xs : List Int) : Prop :=
  -- !benchmark @start precond
  True
  -- !benchmark @end precond


-- !benchmark @start code_aux
-- Count how many times a specific value appears in the list

-- !benchmark @end code_aux


def moveZeroes (xs : List Int) (h_precond : moveZeroes_precond (xs)) : List Int :=
  -- !benchmark @start code
  let nonzeros := xs.filter (fun x => x ≠ 0)
  let zeros := xs.filter (fun x => x = 0)
  nonzeros ++ zeros
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] moveZeroes
