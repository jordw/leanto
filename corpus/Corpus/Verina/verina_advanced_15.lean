-- !benchmark @start import type=solution

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux

-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux
@[reducible]
def increasingTriplet_precond (nums : List Int) : Prop :=
  -- !benchmark @start precond
  True
  -- !benchmark @end precond


-- !benchmark @start code_aux

-- !benchmark @end code_aux


def increasingTriplet (nums : List Int) (h_precond : increasingTriplet_precond (nums)) : Bool :=
  -- !benchmark @start code
  if nums.length < 3 then
    false
  else
    let rec loop (xs : List Int) (first : Option Int) (second : Option Int) : Bool :=
    match xs with
    | [] => false
    | x :: rest =>
      match first with
      | none => loop rest (some x) none
      | some f =>
        if x ≤ f then loop rest (some x) second
        else match second with
        | none => loop rest first (some x)
        | some s =>
          if x ≤ s then loop rest first (some x)
          else true
  loop nums none none
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] increasingTriplet
