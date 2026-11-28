-- !benchmark @start import type=solution

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux

-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux
@[reducible, simp]
def modify_array_element_precond (arr : Array (Array Nat)) (index1 : Nat) (index2 : Nat) (val : Nat) : Prop :=
  -- !benchmark @start precond
  index1 < arr.size ∧
  index2 < (arr[index1]!).size
  -- !benchmark @end precond


-- !benchmark @start code_aux
def updateInner (a : Array Nat) (idx val : Nat) : Array Nat :=
  a.set! idx val
-- !benchmark @end code_aux


def modify_array_element (arr : Array (Array Nat)) (index1 : Nat) (index2 : Nat) (val : Nat) (h_precond : modify_array_element_precond (arr) (index1) (index2) (val)) : Array (Array Nat) :=
  -- !benchmark @start code
  let inner := arr[index1]!
  let inner' := updateInner inner index2 val
  arr.set! index1 inner'
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] modify_array_element
