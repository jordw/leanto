import Fixtures.Replay

/-!
# Signed fixed-width integers (`Int8`..`Int64`, `ISize`)

The operations exactly as Lean's runtime does them, for the replayed cases
(`Fixtures/Replay/IntN.lean`) that check every language against Lean's
answers. Values wrap modulo `2^bits`; `/` and `%` are the twos-complement
machine ops (`BitVec.sdiv`/`srem`: truncating, sign of the dividend; by zero
`div` is 0 and `mod` is the dividend; `min / -1` wraps to `min`), shifts move
by the amount `smod` the width (arithmetic right), `ofNat`/`ofInt` take the
value modulo the width, `toNat` maps negatives to 0.
-/

namespace Fixtures.IntN

@[leanto] def ofNat8 (n : Nat) : Int8 := Int8.ofNat n
@[leanto] def ofInt8 (n : Int) : Int8 := Int8.ofInt n
@[leanto] def ofNat16 (n : Nat) : Int16 := Int16.ofNat n
@[leanto] def ofInt16 (n : Int) : Int16 := Int16.ofInt n
@[leanto] def ofNat32 (n : Nat) : Int32 := Int32.ofNat n
@[leanto] def ofInt32 (n : Int) : Int32 := Int32.ofInt n
@[leanto] def ofNat64 (n : Nat) : Int64 := Int64.ofNat n
@[leanto] def ofInt64 (n : Int) : Int64 := Int64.ofInt n

@[leanto] def toInt8 (x : Int8) : Int := x.toInt
@[leanto] def toInt16 (x : Int16) : Int := x.toInt
@[leanto] def toInt32 (x : Int32) : Int := x.toInt
@[leanto] def toInt64 (x : Int64) : Int := x.toInt
@[leanto] def toNat8 (x : Int8) : Nat := x.toNatClampNeg
@[leanto] def toNat16 (x : Int16) : Nat := x.toNatClampNeg
@[leanto] def toNat32 (x : Int32) : Nat := x.toNatClampNeg
@[leanto] def toNat64 (x : Int64) : Nat := x.toNatClampNeg

-- arithmetic (wrapping)
@[leanto] def add8 (a b : Int8) : Int8 := a + b
@[leanto] def sub8 (a b : Int8) : Int8 := a - b
@[leanto] def mul8 (a b : Int8) : Int8 := a * b
@[leanto] def div8 (a b : Int8) : Int8 := a / b
@[leanto] def mod8 (a b : Int8) : Int8 := a % b
@[leanto] def neg8 (a : Int8) : Int8 := -a
@[leanto] def abs8 (a : Int8) : Int8 := a.abs
@[leanto] def pow8 (a : Int8) (n : Nat) : Int8 := a ^ n

@[leanto] def add16 (a b : Int16) : Int16 := a + b
@[leanto] def div16 (a b : Int16) : Int16 := a / b
@[leanto] def mod16 (a b : Int16) : Int16 := a % b
@[leanto] def mul32 (a b : Int32) : Int32 := a * b
@[leanto] def div32 (a b : Int32) : Int32 := a / b
@[leanto] def mod32 (a b : Int32) : Int32 := a % b
@[leanto] def add64 (a b : Int64) : Int64 := a + b
@[leanto] def sub64 (a b : Int64) : Int64 := a - b
@[leanto] def div64 (a b : Int64) : Int64 := a / b
@[leanto] def mod64 (a b : Int64) : Int64 := a % b
@[leanto] def mul64 (a b : Int64) : Int64 := a * b

-- bitwise
@[leanto] def land8 (a b : Int8) : Int8 := a &&& b
@[leanto] def lor8 (a b : Int8) : Int8 := a ||| b
@[leanto] def xor8 (a b : Int8) : Int8 := a ^^^ b
@[leanto] def not8 (a : Int8) : Int8 := ~~~a
@[leanto] def shl8 (a b : Int8) : Int8 := a <<< b
@[leanto] def shr8 (a b : Int8) : Int8 := a >>> b
@[leanto] def shr16 (a b : Int16) : Int16 := a >>> b
@[leanto] def shr64 (a b : Int64) : Int64 := a >>> b

-- comparisons
@[leanto] def eq8 (a b : Int8) : Bool := a == b
@[leanto] def lt8 (a b : Int8) : Bool := a < b
@[leanto] def le8 (a b : Int8) : Bool := a ≤ b
@[leanto] def lt16 (a b : Int16) : Bool := a < b
@[leanto] def lt32 (a b : Int32) : Bool := a < b
@[leanto] def lt64 (a b : Int64) : Bool := a < b

-- inter-width conversions (sign extend / truncate)
@[leanto] def widen8to16 (a : Int8) : Int16 := a.toInt16
@[leanto] def widen8to64 (a : Int8) : Int64 := a.toInt64
@[leanto] def trunc16to8 (a : Int16) : Int8 := a.toInt8
@[leanto] def trunc32to8 (a : Int32) : Int8 := a.toInt8
@[leanto] def trunc64to16 (a : Int64) : Int16 := a.toInt16

-- to/from UIntN (bit reinterpretation)
@[leanto] def uintToInt8 (u : UInt8) : Int8 := u.toInt8
@[leanto] def intToUint8 (x : Int8) : UInt8 := x.toUInt8
@[leanto] def intToUint16 (x : Int16) : UInt16 := x.toUInt16
@[leanto] def uint16ToInt8 (u : UInt16) : Int8 := Int8.ofUInt8 (u.toUInt8)

-- to/from Float
@[leanto] def toFloat8 (x : Int8) : Float := x.toFloat
@[leanto] def toFloat16 (x : Int16) : Float := x.toFloat
@[leanto] def toFloat32 (x : Int32) : Float := x.toFloat
@[leanto] def toFloat64 (x : Int64) : Float := x.toFloat
@[leanto] def toFloatBits64 (x : Int64) : UInt64 := x.toFloat.toBits
@[leanto] def fromFloat8 (x : Float) : Int8 := Float.toInt8 x
@[leanto] def fromFloat16 (x : Float) : Int16 := Float.toInt16 x
@[leanto] def fromFloat32 (x : Float) : Int32 := Float.toInt32 x
@[leanto] def fromFloat64 (x : Float) : Int64 := Float.toInt64 x

-- constants: the boundaries
@[leanto] def max8 : Int8 := Int8.maxValue
@[leanto] def min8 : Int8 := Int8.minValue
@[leanto] def max16 : Int16 := Int16.maxValue
@[leanto] def min16 : Int16 := Int16.minValue
@[leanto] def max64 : Int64 := Int64.maxValue
@[leanto] def min64 : Int64 := Int64.minValue

end Fixtures.IntN