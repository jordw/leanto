-- !benchmark @start import type=solution
import Std.Data.HashSet

-- !benchmark @end import
import Leanto.Attr

-- !benchmark @start solution_aux
open Std
-- !benchmark @end solution_aux

-- !benchmark @start precond_aux

-- !benchmark @end precond_aux
@[reducible, simp]
def longestConsecutive_precond (nums : List Int) : Prop :=
  -- !benchmark @start precond
  List.Nodup nums
  -- !benchmark @end precond


-- !benchmark @start code_aux

-- !benchmark @end code_aux


def longestConsecutive (nums : List Int) (h_precond : longestConsecutive_precond (nums)) : Nat :=
  -- !benchmark @start code
  Id.run do
    let mut set := HashSet.emptyWithCapacity
    for x in nums do
      set := set.insert x

    let mut maxLen := 0

    for x in nums do
      if !set.contains (x - 1) then
        let mut curr := x
        let mut length := 1
        for _ in List.range nums.length do
          if set.contains (curr + 1) then
            curr := curr + 1
            length := length + 1
          else
            break
        maxLen := Nat.max maxLen length

    return maxLen
  -- !benchmark @end code

-- added by corpus/vendor.mjs
attribute [leanto] longestConsecutive
