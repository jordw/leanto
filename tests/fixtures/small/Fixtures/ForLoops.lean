import Leanto
/-! `for` in `Id.run do`: over lists, arrays and ranges, with `break`, `continue` and `return` out of the loop. -/
namespace Small.Fixtures.ForLoops

/-- Several variables, `break` and `continue`. -/
def sums (xs : Array Nat) : Nat × Nat := Id.run do
  let mut s := 0
  let mut n := 0
  for x in xs do
    if x == 0 then break
    if x == 1 then continue
    s := s + x
    n := n + 1
  return (s, n)
/-- A result from inside of the loop, or what comes after it. -/
def firstOver (k : Nat) (xs : List Nat) : Option Nat := Id.run do
  let mut seen := 0
  for x in xs do
    if k < x then return some (x + seen)
    seen := seen + 1
  if seen == 3 then return some 0
  return none
/-- A loop in a loop, with a result from inside of both. -/
def find (k : Nat) (xss : List (List Nat)) : Option (Nat × Nat) := Id.run do
  let mut i := 0
  for xs in xss do
    let mut j := 0
    for x in xs do
      if x == k then return some (i, j)
      j := j + 1
    i := i + 1
  return none
/-- Ranges: from 0, from a number, by steps, up to and with the last. -/
def ranges (n : Nat) : List Nat := Id.run do
  let mut out := []
  for i in [0:n] do out := i :: out
  for i in [3:n] do out := i :: out
  for i in [1:n:3] do out := i :: out
  for i in 2...n do out := i :: out
  for i in 2...=n do out := i :: out
  return out
def grid (n m : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for i in [0:n] do
    for j in [0:m] do
      if (i + j) % 2 == 0 then out := out.push (i * 10 + j)
  return out
/-- Pairs taken apart, and two lists side by side. -/
def join (xs : Array (Nat × String)) (ys : List Nat) : String := Id.run do
  let mut s := ""
  for (n, t) in xs, y in ys, i in [0:9] do
    s := if n < y then s ++ t ++ toString i else t ++ s
  return s
@[leanto] def sumOver (k : Nat) (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do
    if x > k then s := s + x
  return s

def shown (xs : List Nat) : String := " ".intercalate (xs.map toString)
def pair : Option (Nat × Nat) → String
  | none => "-"
  | some (a, b) => toString a ++ "/" ++ toString b
@[leanto] def report (n : Nat) : String :=
  let xs := [2, 5, 1, n, 7]
  let (s, k) := sums xs.toArray
  "; ".intercalate [pair (some (s, k)), shown (firstOver 6 xs).toList, shown (firstOver 2 [n % 4, 1, 0]).toList,
    pair (find n [[], [9, 4], [5, 3, 1]]), pair (find 3 [[], [n], [5, 3, 1]]), shown (ranges (n % 10)), shown (grid (n % 5) 3).toList,
    join #[(1, "a"), (5, "b"), (3, "c")] [n, 5, 4], toString (sumOver n xs)]

end Small.Fixtures.ForLoops
