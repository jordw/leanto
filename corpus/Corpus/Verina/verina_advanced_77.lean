-- !benchmark @start import type=solution

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux

-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux
@[reducible, simp]
def trapRainWater_precond (height : List Nat) : Prop :=
  -- !benchmark @start precond
  True
  -- !benchmark @end precond


-- !benchmark @start code_aux
def trapLoop (height : List Nat) (left right leftMax rightMax water : Nat) : Nat :=
  if h : left < right then
    let hLeft := height[left]!
    let hRight := height[right]!
    if hLeft < hRight then
      let (leftMax, water) :=
        if hLeft >= leftMax then (hLeft, water) else (leftMax, water + (leftMax - hLeft))
      trapLoop height (left + 1) right leftMax rightMax water
    else
      let (rightMax, water) :=
        if hRight >= rightMax then (hRight, water) else (rightMax, water + (rightMax - hRight))
      trapLoop height left (right - 1) leftMax rightMax water
  else
    water
termination_by right - left
-- !benchmark @end code_aux


def trapRainWater (height : List Nat) (h_precond : trapRainWater_precond (height)) : Nat :=
  -- !benchmark @start code
  trapLoop height 0 (height.length - 1) 0 0 0
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] trapRainWater
