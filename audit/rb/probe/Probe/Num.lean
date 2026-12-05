import Leanto
namespace Probe.Num

@[leanto] def natSub (a b : Nat) : Nat := a - b
@[leanto] def natDiv (a b : Nat) : Nat := a / b
@[leanto] def natMod (a b : Nat) : Nat := a % b
@[leanto] def natPow (a b : Nat) : Nat := a ^ b
@[leanto] def natShr (a b : Nat) : Nat := a >>> b
@[leanto] def natShl (a b : Nat) : Nat := a <<< b
@[leanto] def natXor (a b : Nat) : Nat := a ^^^ b
@[leanto] def natTestBit (a b : Nat) : Bool := a.testBit b
@[leanto] def natHex (a : Nat) : String := String.ofList (Nat.toDigits 16 a)
@[leanto] def natRepr (a : Nat) : String := toString a
@[leanto] def natSucc (a : Nat) : Nat := a.succ
@[leanto] def natMin (a b : Nat) : Nat := min a b
@[leanto] def natBle (a b : Nat) : Bool := a ≤ b

@[leanto] def intDiv (a b : Int) : Int := a / b
@[leanto] def intMod (a b : Int) : Int := a % b
@[leanto] def intBmod (a : Int) (b : Nat) : Int := a.bmod b
@[leanto] def intPow (a : Int) (b : Nat) : Int := a ^ b
@[leanto] def intNatAbs (a : Int) : Nat := a.natAbs
@[leanto] def intToNat (a : Int) : Nat := a.toNat
@[leanto] def intSign (a : Int) : Int := a.sign
@[leanto] def intRepr (a : Int) : String := toString a
@[leanto] def intNeg (a : Int) : Int := - a
@[leanto] def intSubNat (a b : Nat) : Int := (a : Int) - b

@[leanto] def u8Add (a b : UInt8) : UInt8 := a + b
@[leanto] def u8Sub (a b : UInt8) : UInt8 := a - b
@[leanto] def u8Mul (a b : UInt8) : UInt8 := a * b
@[leanto] def u8Div (a b : UInt8) : UInt8 := a / b
@[leanto] def u8Mod (a b : UInt8) : UInt8 := a % b
@[leanto] def u8Shl (a b : UInt8) : UInt8 := a <<< b
@[leanto] def u8Shr (a b : UInt8) : UInt8 := a >>> b
@[leanto] def u8Not (a : UInt8) : UInt8 := ~~~a
@[leanto] def u8OfNat (n : Nat) : UInt8 := n.toUInt8
@[leanto] def u8ToU64 (a : UInt8) : UInt64 := a.toUInt64
@[leanto] def u64Add (a b : UInt64) : UInt64 := a + b
@[leanto] def u64Sub (a b : UInt64) : UInt64 := a - b
@[leanto] def u64Mul (a b : UInt64) : UInt64 := a * b
@[leanto] def u64Shl (a b : UInt64) : UInt64 := a <<< b
@[leanto] def u64Shr (a b : UInt64) : UInt64 := a >>> b
@[leanto] def u64Not (a : UInt64) : UInt64 := ~~~a
@[leanto] def u64ToU8 (a : UInt64) : UInt8 := a.toUInt8
@[leanto] def u64ToU32 (a : UInt64) : UInt32 := a.toUInt32
@[leanto] def u64OfNat (n : Nat) : UInt64 := n.toUInt64
@[leanto] def u32Mul (a b : UInt32) : UInt32 := a * b
@[leanto] def u32Lt (a b : UInt32) : Bool := a < b
@[leanto] def u16Sub (a b : UInt16) : UInt16 := a - b
@[leanto] def u64Div (a b : UInt64) : UInt64 := a / b
@[leanto] def u64Mod (a b : UInt64) : UInt64 := a % b
@[leanto] def u64Xor (a b : UInt64) : UInt64 := a ^^^ b
@[leanto] def u64Lor (a b : UInt64) : UInt64 := a ||| b
@[leanto] def u64Land (a b : UInt64) : UInt64 := a &&& b
@[leanto] def u64ToNat (a : UInt64) : Nat := a.toNat
@[leanto] def usizeAdd (a b : USize) : USize := a + b

@[leanto] def finAdd (a b : Fin 7) : Fin 7 := a + b
@[leanto] def finSub (a b : Fin 7) : Fin 7 := a - b
@[leanto] def finMul (a b : Fin 7) : Fin 7 := a * b
@[leanto] def finOfNat (n : Nat) : Fin 7 := Fin.ofNat 7 n

/-- a hash-like mixing loop on UInt64, common in real code -/
@[leanto] def fnv (s : String) : UInt64 :=
  s.toList.foldl (fun h c => (h ^^^ c.toNat.toUInt64) * 1099511628211) 14695981039346656037

end Probe.Num
