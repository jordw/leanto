import Leanto

/-! Edge cases of Lean semantics and of code shapes that some backends print
specially (Java: unsigned 64-bit operations on `long`, boxed `==`, lambdas
capturing reassigned locals, simultaneous assignment, `switch` on an enum
feeding a join point). Expected values: `tests/vectors/Edge.lean`. Not part
of `Examples`, so it does not change the TS/Ruby snapshots. -/

namespace Examples.Edge

/-- `UInt64` compares, divides and converts as unsigned, also above 2^63. -/
@[leanto] def u64Ops (a b : UInt64) : Bool × Bool × UInt64 × UInt64 × Nat :=
  (a < b, a ≤ b, a / b, a % b, a.toNat)

/-- Shifts take the amount modulo the width. -/
@[leanto] def u64Shift (a k : UInt64) : UInt64 × UInt64 := (a <<< k, a >>> k)

@[leanto] def u32Shift (a k : UInt32) : UInt32 × UInt32 := (a <<< k, a >>> k)

@[leanto] def u8Not (a : UInt8) : UInt8 := ~~~a

@[leanto] def u64OfNat (n : Nat) : UInt64 := n.toUInt64

@[leanto] def u64Arith (a b : UInt64) : UInt64 × UInt64 × UInt64 := (a + b, a - b, a * b)

/-- `==` on values read back from lists (boxed in Java), beyond the small-value cache. -/
@[leanto] def u64PairsEq (xs ys : List UInt64) : List Bool := List.zipWith (fun a b => a == b) xs ys

@[leanto] def natOps (a b : Nat) : Nat × Nat × Nat := (a - b, a / b, a % b)

@[leanto] def natShifts (a k : Nat) : Nat × Nat := (a >>> k, a <<< k)

@[leanto] def intOps (a b : Int) : Int × Int × Nat × Nat := (a / b, a % b, a.toNat, a.natAbs)

@[leanto] def strLen (s : String) : Nat := s.length

@[leanto] inductive Color where
  | red | green | blue

/-- A `match` on an enum whose arms meet in a join point. -/
@[leanto] def pick (c : Color) (n : Nat) : Nat :=
  let k := match c with
    | .red => n + 1
    | .green => n * 2
    | .blue => n + 7
  k * k + k

/-- Parameters swapped on each iteration: a simultaneous assignment. -/
@[leanto] def swapLoop : Nat → Nat → Nat → Nat × Nat
  | 0, a, b => (a, b)
  | n + 1, a, b => swapLoop n b (a + 1)

/-- Lambdas that capture a loop variable. -/
@[leanto] def captureLoop (xs : List Nat) : Nat := Id.run do
  let mut acc := 1
  for x in xs do
    acc := (xs.map fun y => y * acc + x).foldl (· + ·) 0
  return acc

/-- Closures built in a loop, each capturing the loop's state at its iteration. -/
@[leanto] def closures (xs : List Nat) : List Nat := Id.run do
  let mut acc := 0
  let mut fs : List (Nat → Nat) := []
  for x in xs do
    acc := acc + x
    fs := (fun y => y * 10 + acc) :: fs
  return fs.map (· 1)

/-- A closure capturing the loop state itself. -/
@[leanto] def selfRefs (xs : List Nat) : List Nat := Id.run do
  let mut fs : List (Nat → Nat) := []
  for x in xs do
    fs := (fun y => y + x * (fs.map (· 0)).length) :: fs
  return fs.map (· 1)

end Examples.Edge
