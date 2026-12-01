import Leanto

/-! `for` loops over an `Array`: Lean compiles them to a loop over a `USize`
index (`Array.forIn'Unsafe.loop`), which leanto reads as a `Nat` (the index
stays below the array's size). With `break`, `continue`, early `return`, a
`throw` in `Except`, nested loops and a structure as the loop state.
`Fixtures.Cases.run` replays them as `arrays.*`. -/

namespace Fixtures.ArrayLoops

@[leanto] def sumArr (xs : Array Nat) : Nat := Id.run do
  let mut acc := 0
  for x in xs do
    acc := acc + x
  return acc

@[leanto] def firstBig (xs : Array Nat) (k : Nat) : Option Nat := Id.run do
  for x in xs do
    if x > k then return some x
  return none

@[leanto] def sumUntil (xs : Array Nat) : Nat := Id.run do
  let mut acc := 0
  for x in xs do
    if x == 0 then break
    if x % 2 == 0 then continue
    acc := acc + x
  return acc

/-- A part of the array: `extract` (`for x in xs[a:b]` is a `Subarray`, not
supported yet). -/
@[leanto] def sumRange (xs : Array Nat) (a b : Nat) : Nat := Id.run do
  let mut acc := 0
  for x in xs.extract a b do
    acc := acc + x
  return acc

@[leanto] def checkArr (xs : Array Nat) : Except String Nat := do
  let mut acc := 0
  for x in xs do
    if x == 0 then throw "zero"
    acc := acc + x
  return acc

/-- Nested loops, building an array. -/
@[leanto] def pairs (xs : Array Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for x in xs do
    for y in xs do
      if x < y then out := out.push (x, y)
  return out

structure Stats where
  count : Nat
  max : Nat
  names : List String

/-- Several mutable variables, and an array of strings. -/
@[leanto] def stats (ws : Array String) : Stats := Id.run do
  let mut s : Stats := { count := 0, max := 0, names := [] }
  let mut seen := 0
  for w in ws do
    seen := seen + 1
    if w.length > s.max then s := { s with max := w.length }
    s := { s with count := s.count + 1, names := w :: s.names }
  return { s with count := seen }

def nums (arg : String) : Array Nat :=
  if arg.isEmpty then #[] else ((arg.splitOn ",").map (·.toNat?.getD 0)).toArray

/-- `runArrays w arg`: `arg` is comma-separated numbers (`sumRange`: the last
two are the bounds; `stats`: words). -/
@[leanto] def runArrays (w arg : String) : String :=
  let xs := nums arg
  if w == "sum" then toString (sumArr xs)
  else if w == "firstBig" then
    match firstBig xs 5 with
    | some n => s!"some {n}"
    | none => "none"
  else if w == "sumUntil" then toString (sumUntil xs)
  else if w == "sumRange" then
    let n := xs.size
    toString (sumRange (xs.extract 0 (n - 2)) (xs.getD (n - 2) 0) (xs.getD (n - 1) 0))
  else if w == "check" then
    match checkArr xs with
    | .ok n => s!"ok {n}"
    | .error e => s!"error {e}"
  else if w == "pairs" then toString (pairs xs).toList
  else if w == "stats" then
    let s := stats (if arg.isEmpty then #[] else (arg.splitOn ",").toArray)
    s!"{s.count} {s.max} {s.names}"
  else "unknown"

end Fixtures.ArrayLoops
