import Lean.Data.Json

/-! Lean's results of `n >>> m` on `Nat`, for the boundary cases of
tests/go/natshr_test.go: values from 0 to 2^1000+7 (below and above the
64-bit word boundary), and shift counts from 0 to 2^64+7 (around 2^32, where
rt.go's `Nat.Shr` once returned 0 for any count above 2^32-1, and around
2^63 and 2^64, where a count is a big `Nat`). `Nat.shiftRight_eq_div_pow`
says `n >>> m = n / 2 ^ m`; where m is at most 4000, `main` checks that in Lean
itself and fails otherwise. Larger counts are not evaluated as 2^m (Lean's
runtime shifts by a count below 2^63 without building the power).
JSON: decimal strings, each case `{"n", "m", "result"}`. -/

open Lean

def values : List Nat := [0, 1, 5, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1,
  2 ^ 100 + 12345, 2 ^ 200 - 1, 2 ^ 1000 + 7]

def shifts : List Nat := [0, 1, 63, 64, 65, 100, 999, 1000, 1001,
  2 ^ 32 - 2, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 32 + 5, 2 ^ 63 - 1, 2 ^ 64, 2 ^ 64 + 7]

def main : IO Unit := do
  let mut out : Array Json := #[]
  for n in values do
    for m in shifts do
      let r := n >>> m
      if m ≤ 4000 && r != n / 2 ^ m then
        throw (IO.userError s!"Lean: {n} >>> {m} = {r}, but {n} / 2^{m} differs")
      out := out.push (Json.mkObj [("n", .str (toString n)), ("m", .str (toString m)),
        ("result", .str (toString r))])
  IO.println (Json.mkObj [("cases", .arr out)]).pretty
