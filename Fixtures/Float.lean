import Fixtures.Replay

/-!
# `Float` (IEEE-754 binary64) semantics

The operations exactly as Lean's runtime does them, for the replayed cases
(`Fixtures/Replay/Float.lean`) that check every language against Lean's
answers, on the edges: NaN, ±Inf, ±0, ties-to-even rounding, division by
zero, truncation, and `Float.toString` (C's `%f`). `Float32` is not
supported. `Float`'s conversions to `Int8`..`Int64` and back are the
signed fixed-width primitives, covered with the IntN side in
`Fixtures/IntN` (`Float.toIntN`, `IntN.toFloat`).
-/

namespace Fixtures.Float

open Fixtures.Replay

/-- `0.0 / 0.0` (a `NaN`): a def, because every suite term printing a literal
`x / x` compiles to an identical operand pair in every language, which Java's
Error Prone rejects (`IdentityBinaryExpression`); `Float.nan`/`inf` fold to
their bit patterns. -/
@[leanto] def nan : Float := _root_.Float.nan
/-- `1.0 / 0.0` (`+Inf`). -/
@[leanto] def inf : Float := _root_.Float.inf
/-- `-(1.0 / 0.0)` (`-Inf`). -/
@[leanto] def negInf : Float := -_root_.Float.inf

@[leanto] def add (a b : Float) : Float := a + b
@[leanto] def sub (a b : Float) : Float := a - b
@[leanto] def mul (a b : Float) : Float := a * b
@[leanto] def div (a b : Float) : Float := a / b
@[leanto] def neg (x : Float) : Float := -x
-- `_root_`: inside `namespace Fixtures.Float`, the bare `Float.abs` would be
-- this very definition
@[leanto] def abs (x : Float) : Float := _root_.Float.abs x
@[leanto] def minf (a b : Float) : Float := Min.min a b
@[leanto] def maxf (a b : Float) : Float := Max.max a b
@[leanto] def sqrt (x : Float) : Float := _root_.Float.sqrt x
@[leanto] def pow (a b : Float) : Float := _root_.Float.pow a b
/-- `2 ^ n` as a Float (`Float.pow 2.0 (n.toFloat)`, exact while `n ≤ 1023`;
`2 ^ 1024` overflows to `Inf`). -/
@[leanto] def pow2 (n : Nat) : Float := _root_.Float.pow 2.0 n.toFloat
@[leanto] def floor (x : Float) : Float := _root_.Float.floor x
@[leanto] def ceil (x : Float) : Float := _root_.Float.ceil x
@[leanto] def round (x : Float) : Float := _root_.Float.round x

@[leanto] def isNaN (x : Float) : Bool := x.isNaN
@[leanto] def isInf (x : Float) : Bool := x.isInf
@[leanto] def isFinite (x : Float) : Bool := x.isFinite

@[leanto] def toU8 (x : Float) : UInt8 := Float.toUInt8 x
@[leanto] def toU16 (x : Float) : UInt16 := Float.toUInt16 x
@[leanto] def toU32 (x : Float) : UInt32 := Float.toUInt32 x
@[leanto] def toU64 (x : Float) : UInt64 := Float.toUInt64 x

@[leanto] def ofNat (n : Nat) : Float := n.toFloat
@[leanto] def ofNatBits (n : Nat) : UInt64 := n.toFloat.toBits
@[leanto] def ofInt (n : Int) : Float := n.toFloat
/-- `Float.ofScientific m s e`, `s` as 0/1: the fast path (`2.5`: `25, true,
1`) and the slow path through `Float.Model.ofScientific` (`5e-324`,
`1e300`), which no host parses the same way without a correctly rounded
decimal conversion. -/
@[leanto] def ofScientificBits (m s e : Nat) : UInt64 :=
  (Float.ofScientific m (s == 1) e).toBits

@[leanto] def toStr (x : Float) : String := _root_.Float.toString x
@[leanto] def bits (x : Float) : UInt64 := Float.toBits x
@[leanto] def fromBits (b : UInt64) : Float := Float.ofBits b

@[leanto] def eq (a b : Float) : Bool := a == b
@[leanto] def ne (a b : Float) : Bool := a != b
@[leanto] def lt (a b : Float) : Bool := a < b
@[leanto] def le (a b : Float) : Bool := a ≤ b

end Fixtures.Float
