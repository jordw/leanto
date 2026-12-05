import Probe.Common
/-! Numbers: Int division variants, UIntN wrapping and conversions, Fin. -/
namespace Probe.Num
open Probe

@[leanto] def ediv (a b : Int) : Int := a / b
@[leanto] def emod (a b : Int) : Int := a % b
@[leanto] def bmod (a : Int) (b : Nat) : Int := a.bmod b
@[leanto] def ipow (a : Int) (b : Nat) : Int := a ^ b
@[leanto] def ntestBit (a b : Nat) : Bool := a.testBit b
@[leanto] def isign (a : Int) : Int := a.sign
@[leanto] def irepr (a : Int) : String := toString a
@[leanto] def hex (a : Nat) : String := String.ofList (Nat.toDigits 16 a)

@[leanto] def u8add (a b : UInt8) : UInt8 := a + b
@[leanto] def u8sub (a b : UInt8) : UInt8 := a - b
@[leanto] def u8mul (a b : UInt8) : UInt8 := a * b
@[leanto] def u8shl (a b : UInt8) : UInt8 := a <<< b
@[leanto] def u8shr (a b : UInt8) : UInt8 := a >>> b
@[leanto] def u8not (a : UInt8) : UInt8 := ~~~a
@[leanto] def u8ofNat (n : Nat) : UInt8 := n.toUInt8
@[leanto] def u64ofNat (n : Nat) : UInt64 := UInt64.ofNat n
@[leanto] def u64toU8 (a : UInt64) : UInt8 := a.toUInt8
@[leanto] def u8toU64 (a : UInt8) : UInt64 := a.toUInt64
@[leanto] def u32toNatSub (a : UInt32) : Nat := a.toNat - 1
@[leanto] def u64mul (a b : UInt64) : UInt64 := a * b
@[leanto] def u64div (a b : UInt64) : UInt64 := a / b
@[leanto] def u64mod (a b : UInt64) : UInt64 := a % b
@[leanto] def u16shlBig (a : UInt16) (b : UInt16) : UInt16 := a <<< b
@[leanto] def usizeAdd (a b : USize) : USize := a + b
@[leanto] def u32ofNatLit : UInt32 := 4294967297
@[leanto] def u8lit : UInt8 := 255 + 1
@[leanto] def u64land (a b : UInt64) : UInt64 := a &&& b
@[leanto] def u8xor (a b : UInt8) : UInt8 := a ^^^ b
@[leanto] def u8decEq (a b : UInt8) : Bool := a == b
@[leanto] def u8lt (a b : UInt8) : Bool := a < b

@[leanto] def finAdd (a b : Fin 5) : Fin 5 := a + b
@[leanto] def finSub (a b : Fin 5) : Fin 5 := a - b
@[leanto] def finMul (a b : Fin 7) : Fin 7 := a * b
@[leanto] def finOfNat (n : Nat) : Fin 5 := Fin.ofNat 5 n
@[leanto] def finLast : Fin 5 := Fin.last 4

@[leanto] def natShr (a b : Nat) : Nat := a >>> b
@[leanto] def natShl (a b : Nat) : Nat := a <<< b
@[leanto] def natLxor (a b : Nat) : Nat := a ^^^ b
@[leanto] def intToNat (a : Int) : Nat := a.toNat
@[leanto] def intNeg (a : Int) : Int := - - a
@[leanto] def mixed (a : Nat) (b : Int) : Int := (a : Int) - b * 2 / 3 % 5
@[leanto] def natCmp (a b : Nat) : Ordering := compare a b
@[leanto] def intMax (a b : Int) : Int := max a b

def ints : List Int := [0, 1, -1, 7, -7, 3, -3, 2^64, -(2^64) - 5]
def nats : List Nat := [0, 1, 2, 3, 7, 255, 256, 2^53 + 1, 2^64 - 1, 2^64, 2^70 + 12345]
def u8s : List UInt8 := [0, 1, 2, 7, 8, 9, 127, 128, 200, 255]
def u64s : List UInt64 := [0, 1, 2, 255, 256, 2^32, 2^63, 2^64 - 1]

def pairs {α β} (xs : List α) (ys : List β) : List (α × β) := xs.flatMap fun a => ys.map (a, ·)

def cases : List String :=
  (pairs ints ints).flatMap (fun (a, b) =>
    [case "ediv" [j a, j b] (ediv a b), case "emod" [j a, j b] (emod a b)]) ++
  (pairs ints [0, 1, 2, 3, 7, 10]).flatMap (fun ((a : Int), (b : Nat)) =>
    [case "bmod" [j a, j b] (bmod a b), case "ipow" [j a, j b] (ipow a b)]) ++
  nats.flatMap (fun a => [case "hex" [j a] (hex a),
    case "u8ofNat" [j a] (u8ofNat a), case "u64ofNat" [j a] (u64ofNat a),
    case "finOfNat" [j a] (finOfNat a).val]) ++
  (pairs nats [0, 1, 3, 64, 65]).flatMap (fun (a, b) =>
    [case "ntestBit" [j a, j b] (ntestBit a b),
     case "natShr" [j a, j b] (natShr a b), case "natShl" [j a, j b] (natShl a b), case "natLxor" [j a, j b] (natLxor a b),
     case "natCmp" [j a, j b] (natCmp a b)]) ++
  ints.flatMap (fun a => [case "isign" [j a] (isign a), case "irepr" [j a] (irepr a), case "intToNat" [j a] (intToNat a),
    case "intNeg" [j a] (intNeg a)]) ++
  (pairs ints ints).map (fun (a, b) => case "intMax" [j a, j b] (intMax a b)) ++
  (pairs [0, 5, 100] ints).map (fun ((a : Nat), b) => case "mixed" [j a, j b] (mixed a b)) ++
  (pairs u8s u8s).flatMap (fun (a, b) =>
    [case "u8add" [j a, j b] (u8add a b), case "u8sub" [j a, j b] (u8sub a b), case "u8mul" [j a, j b] (u8mul a b),
     case "u8shl" [j a, j b] (u8shl a b), case "u8shr" [j a, j b] (u8shr a b), case "u8xor" [j a, j b] (u8xor a b),
     case "u8decEq" [j a, j b] (u8decEq a b), case "u8lt" [j a, j b] (u8lt a b)]) ++
  u8s.flatMap (fun a => [case "u8not" [j a] (u8not a), case "u8toU64" [j a] (u8toU64 a)]) ++
  u64s.flatMap (fun a => [case "u64toU8" [j a] (u64toU8 a)]) ++
  (pairs u64s u64s).flatMap (fun (a, b) =>
    [case "u64mul" [j a, j b] (u64mul a b), case "u64div" [j a, j b] (u64div a b), case "u64mod" [j a, j b] (u64mod a b),
     case "u64land" [j a, j b] (u64land a b)]) ++
  ([0, 1, 4294967295] : List UInt32).map (fun a => case "u32toNatSub" [j a] (u32toNatSub a)) ++
  (pairs ([1, 0x8000, 0xFFFF] : List UInt16) ([0, 1, 15, 16, 17, 31, 32, 0xFFFF] : List UInt16)).map
    (fun (a, b) => case "u16shlBig" [j a, j b] (u16shlBig a b)) ++
  (pairs ([0, 1, 2^63, 2^64 - 1] : List USize) ([0, 1, 2^63, 2^64 - 1] : List USize)).map
    (fun (a, b) => case "usizeAdd" [j a, j b] (usizeAdd a b)) ++
  [case "u32ofNatLit" [] u32ofNatLit, case "u8lit" [] u8lit, case "finLast" [] (finLast.val)] ++
  (pairs (List.finRange 5) (List.finRange 5)).flatMap (fun (a, b) =>
    [case "finAdd" [j a.val, j b.val] (finAdd a b).val, case "finSub" [j a.val, j b.val] (finSub a b).val]) ++
  (pairs (List.finRange 7) (List.finRange 7)).map (fun (a, b) => case "finMul" [j a.val, j b.val] (finMul a b).val)

#eval emit "Num" cases
end Probe.Num
