-- !benchmark @start import type=solution

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start import type=llm
-- !benchmark @end import

-- !benchmark @start import type=test
-- !benchmark @end import

-- !benchmark @start solution_aux
-- !benchmark @end solution_aux
-- !benchmark @start precond_aux
-- !benchmark @end precond_aux

def swapFirstAndLast_precond (a : Array Int) : Prop :=
  -- !benchmark @start precond
  a.size > 0
  -- !benchmark @end precond

-- !benchmark @start code_aux
-- !benchmark @end code_aux


def swapFirstAndLast (a : Array Int) (h_precond: swapFirstAndLast_precond a) : Array Int :=
  -- !benchmark @start code
  let first := a[0]!
  let last := a[a.size - 1]!
  a.set! 0 last |>.set! (a.size - 1) first
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] swapFirstAndLast
