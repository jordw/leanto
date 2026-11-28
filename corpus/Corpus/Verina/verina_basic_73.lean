-- !benchmark @start import type=solution

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux

-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux
@[reducible, simp]
def Match_precond (s : String) (p : String) : Prop :=
  -- !benchmark @start precond
  s.toList.length = p.toList.length
  -- !benchmark @end precond


-- !benchmark @start code_aux

-- !benchmark @end code_aux


def Match (s : String) (p : String) (h_precond : Match_precond (s) (p)) : Bool :=
  -- !benchmark @start code
  let sList := s.toList
  let pList := p.toList
  let rec loop (i : Nat) : Bool :=
    if i < sList.length then
      if (sList[i]! ≠ pList[i]!) ∧ (pList[i]! ≠ '?') then false
      else loop (i + 1)
    else true
  loop 0
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] Match
