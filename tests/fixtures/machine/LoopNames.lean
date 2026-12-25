import Leanto
/-! Public functions whose names are also those that leanto would give to the loops of others: each keeps its name, and nothing of how
Lean does a `for` is left to see (tests/genout/loops.sh). -/
namespace Fixtures.LoopNames

@[leanto] def sum (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do s := s + x
  return s
@[leanto] def sumLoop (n : Nat) : Nat := n + 1

/-- Makes its list as a loop. -/
@[leanto] def split : List Nat → List Nat
  | [] => []
  | x :: xs => x / 2 :: split xs
@[leanto] def splitOnto (n : Nat) : Nat := n + 2

/-- An early result, `break` and `continue`, over a list, a range and a range by steps. -/
@[leanto] def first (k : Nat) (xs : List Nat) : Option Nat := Id.run do
  let mut seen := 0
  for x in xs do
    if x == 0 then continue
    if x == 1 then break
    if k < x then return some (x + seen)
    seen := seen + 1
  for i in [0:k] do
    if i == 9 then return none
    for j in [0:i:2] do
      if j == 7 then break
      seen := seen + j
  return some seen

end Fixtures.LoopNames
