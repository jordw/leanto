import Leanto
/-! Call-only host callbacks of every accepted type, called with and returning boundary values (the largest
UIntN, a negative Int, the empty string, characters beyond the BMP). CallbacksReprCheck compares the host's
answers with Lean's; CallbacksReprBadHost checks that a result outside the type stops the generated code. -/
namespace Small.Fixtures.CallbacksRepr

@[leanto] def viaNat (f : Nat → Nat) (x : Nat) : Nat := f x
@[leanto] def viaInt (f : Int → Int) (x : Int) : Int := f x
@[leanto] def viaU8 (f : UInt8 → UInt8) (x : UInt8) : UInt8 := f x
@[leanto] def viaU16 (f : UInt16 → UInt16) (x : UInt16) : UInt16 := f x
@[leanto] def viaU32 (f : UInt32 → UInt32) (x : UInt32) : UInt32 := f x
@[leanto] def viaU64 (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f x
@[leanto] def viaChar (f : Char → Char) (x : Char) : Char := f x
@[leanto] def viaStr (f : String → String) (x : String) : String := f x
@[leanto] def viaBool (f : Bool → Bool) (x : Bool) : Bool := f x

end Small.Fixtures.CallbacksRepr
