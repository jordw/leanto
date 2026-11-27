import Leanto

/-! `Int` and fixed-width integers: semantics that differ from JS/Python/Ruby. -/

namespace Examples.Numbers

/-- `Int` division and modulo are Euclidean: the remainder is never negative. -/
@[leanto] def divMod (a b : Int) : Int × Int := (a / b, a % b)

@[leanto] def intOps (a b : Int) : Int := -a + b * 2 - (a - b)

@[leanto] def clampToNat (a : Int) : Nat := a.toNat

@[leanto] def absDiff (a b : Nat) : Nat := (Int.ofNat a - Int.ofNat b).natAbs

@[leanto] def isNeg (a : Int) : Bool := a < 0

@[leanto] def sign : Int → Int
  | .ofNat 0 => 0
  | .ofNat _ => 1
  | .negSucc _ => -1

/-- `UInt64` wraps modulo 2^64. -/
@[leanto] def wrap64 (a b : UInt64) : UInt64 := a * b + 1

@[leanto] def wrap8 (a b : UInt8) : UInt8 := a - b

@[leanto] def mix (a : UInt32) : UInt32 := (a <<< 5) ^^^ (a >>> 3) &&& 0xFFFF

@[leanto] def u8ToNat (a : UInt8) : Nat := a.toNat + 1

@[leanto] def natToU16 (n : Nat) : UInt16 := n.toUInt16

@[leanto] def udiv (a b : UInt32) : UInt32 × UInt32 := (a / b, a % b)

end Examples.Numbers
