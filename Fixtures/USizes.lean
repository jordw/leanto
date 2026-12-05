import Leanto

/-! `USize` is Lean's `USize` on a 64-bit platform, the only kind leanto
supports: a `UInt64`, whose arithmetic wraps (TypeScript audit #7). The size
and index of a `for` loop over an array, which Lean's compiler makes
`USize`s, stay `Nat`s (`Fixtures.ArrayLoops`), also when the loop's state is
a `USize` (`sumScaled`) or the user's code reads `xs.usize` too
(`loopAndSize`, `sizeAsState`). `Fixtures.Cases.run` replays these as `usize.*`. -/

namespace Fixtures.USizes

-- what every expected value here assumes
#guard System.Platform.numBits = 64

@[leanto] def add (a b : USize) : USize := a + b
@[leanto] def sub (a b : USize) : USize := a - b
@[leanto] def mul (a b : USize) : USize := a * b
@[leanto] def divMod (a b : USize) : USize × USize := (a / b, a % b)
@[leanto] def bits (a b : USize) : List USize := [a &&& b, a ||| b, a ^^^ b, a <<< b, a >>> b, ~~~a]
@[leanto] def ofNat (n : Nat) : USize := USize.ofNat n
@[leanto] def toNat (a : USize) : Nat := a.toNat
@[leanto] def compare3 (a b : USize) : Bool × Bool × Bool := (a < b, a ≤ b, a == b)
@[leanto] def lit : USize := 18446744073709551615 + 7

/-- Conversions to and from the other widths. -/
@[leanto] def widths (a : USize) : Nat × Nat × Nat × Nat :=
  (a.toUInt8.toNat, a.toUInt32.toNat, a.toUInt64.toNat, (a.toUInt32.toUSize * 3).toNat)

/-- A `USize` as the state of a `for` loop over an array: the loop's index
is a `Nat`, its state a `UInt64`. -/
@[leanto] def sumScaled (xs : Array Nat) (k : USize) : USize := Id.run do
  let mut acc : USize := 0
  for x in xs do
    acc := acc + x.toUSize * k
  return acc

/-- The user's own `usize` and `uget`. -/
@[leanto] def sizeTimes (xs : Array Nat) (k : USize) : USize := xs.usize * k
@[leanto] def getAt (xs : Array Nat) (i : USize) : Nat :=
  if h : i.toNat < xs.size then xs.uget i h else 0

/-- `xs.usize` in a function with a `for` loop over `xs`: Lean's compiler
shares it with the loop's size, which stays a `Nat` for the loop. -/
@[leanto] def loopAndSize (xs : Array Nat) (k : USize) : Nat × USize := Id.run do
  let mut acc := 0
  for x in xs do
    acc := acc + x
  return (acc, xs.usize * k)

/-- `xs.usize` as the initial state of a loop over `xs`. -/
@[leanto] def sizeAsState (xs : Array Nat) (k : USize) : USize := Id.run do
  let mut acc : USize := xs.usize
  for x in xs do
    acc := acc + x.toUSize * k
  return acc + 1

#guard add 1 18446744073709551615 = 0
#guard sub 0 1 = 18446744073709551615
#guard (ofNat (2 ^ 64 + 5)).toNat = 5
#guard lit.toNat = 6

def nums (arg : String) : List Nat := (arg.splitOn ",").filterMap String.toNat?

def showNats (xs : List Nat) : String := ",".intercalate (xs.map toString)

/-- `w` on the numbers in `arg` (`a,b`, or `k,x₁,x₂,…` for the array
functions), each read as a `USize` with `USize.ofNat` (wrapping). -/
@[leanto] def runUSize (w arg : String) : String :=
  let ns := nums arg
  let a := USize.ofNat (ns.headD 0)
  let b := USize.ofNat ((ns.drop 1).headD 0)
  let xs := (ns.drop 1).toArray
  if w == "add" then toString (add a b).toNat
  else if w == "sub" then toString (sub a b).toNat
  else if w == "mul" then toString (mul a b).toNat
  else if w == "divMod" then let (q, r) := divMod a b; showNats [q.toNat, r.toNat]
  else if w == "bits" then showNats ((bits a b).map USize.toNat)
  else if w == "ofNat" then toString (ofNat (ns.headD 0)).toNat
  else if w == "toNat" then toString (toNat a)
  else if w == "compare" then let (lt, le, eq) := compare3 a b; s!"{lt} {le} {eq}"
  else if w == "lit" then toString lit.toNat
  else if w == "widths" then let (p, q, r, s) := widths a; showNats [p, q, r, s]
  else if w == "sumScaled" then toString (sumScaled xs a).toNat
  else if w == "sizeTimes" then toString (sizeTimes xs a).toNat
  else if w == "getAt" then toString (getAt xs a)
  else if w == "loopAndSize" then let (n, u) := loopAndSize xs a; showNats [n, u.toNat]
  else if w == "sizeAsState" then toString (sizeAsState xs a).toNat
  else "unknown"

end Fixtures.USizes
