import Leanto
/-! Unusual but ordinary Lean: identifiers, literals, shapes. -/
namespace Probe.Odd

@[leanto] def größe (α : Nat) (x' : Nat) : Nat := α + x'
@[leanto] def isOk? (n : Nat) : Bool := n > 3
@[leanto] def tmpNames (x x2 x3 y : Nat) : Nat :=
  let x4 := x + x2
  let y2 := x4 * x3
  y2 + y
@[leanto] def chars : List Char := ['\'', '\\', '\x01', '"', '😀', '\t', '{', 'é']
@[leanto] def strs : List String := ["{x}", "\"q\"", "a\x01b", "\x7f", "tab\there", "😀", "\r\n"]
@[leanto] def bigU64 : UInt64 := 18446744073709551615
@[leanto] def u8s : List UInt8 := [0, 255, 7]
@[leanto] def optU8 : Option UInt8 := some 200
@[leanto] def minI : Int := -9223372036854775808
@[leanto] def bigLits : List Nat := [18446744073709551615, 18446744073709551616]

@[leanto] structure Inner where
  a : Nat
  b : String
@[leanto] structure Outer where
  inner : Inner
  tag : Nat

@[leanto] def deepSet (o : Outer) : Outer := { o with inner.a := o.inner.a + 1 }

@[leanto] def letRec (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + k)
  go n 0

@[leanto] def multiMatch : Nat → Option Nat → String → String
  | 0, _, _ => "zero"
  | _, none, "" => "none-empty"
  | n, some m, s => s!"{n}{m}{s}"
  | _, none, s => s

@[leanto] def fins (i : Fin 5) : Nat := i.val * 2

@[leanto] def shadow (x : Nat) : Nat :=
  let x := x + 1
  let x := x * 2
  let f := fun (x : Nat) => x + 100
  f x + x

@[leanto] def sumU8 (xs : List UInt8) : UInt8 := xs.foldl (· + ·) 0

@[leanto] def report : List String :=
  [toString (größe 1 2), toString (isOk? 4), toString (tmpNames 1 2 3 4),
   toString (chars.map Char.toNat), toString (strs.map String.length), toString strs,
   toString bigU64.toNat, toString (u8s.map UInt8.toNat), toString ((optU8.map UInt8.toNat).getD 0),
   toString minI, toString bigLits,
   toString (deepSet { inner := { a := 1, b := "x" }, tag := 2 }).inner.a,
   toString (letRec 10), multiMatch 0 none "", multiMatch 1 none "", multiMatch 2 (some 3) "s",
   multiMatch 1 none "t", toString (fins 3), toString (shadow 5), toString (sumU8 [200, 100]).toNat]

end Probe.Odd
