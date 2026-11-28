-- !benchmark @start import type=solution

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux

-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux
@[reducible, simp]
def DivisionFunction_precond (x : Nat) (y : Nat) : Prop :=
  -- !benchmark @start precond
  True
  -- !benchmark @end precond


-- !benchmark @start code_aux
def divMod (x y : Nat) : Int × Int :=
  let q : Int := Int.ofNat (x / y)
  let r : Int := Int.ofNat (x % y)
  (r, q)
-- !benchmark @end code_aux


def DivisionFunction (x : Nat) (y : Nat) (h_precond : DivisionFunction_precond (x) (y)) : Int × Int :=
  -- !benchmark @start code
  if y = 0 then (Int.ofNat x, 0) else divMod x y
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] DivisionFunction
