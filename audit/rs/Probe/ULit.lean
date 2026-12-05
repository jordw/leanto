import Leanto
import Std.Data.HashMap
/-! UIntN literals in contexts where the Rust printer has no expected type.
Each def is its own crate item; rustc reports the failing ones. -/
namespace Probe.ULit
open Std

@[leanto] def inList : List UInt8 := [1, 2]
@[leanto] def inArray : Array UInt32 := #[1, 2]
@[leanto] def inPair : UInt8 × UInt16 := (1, 2)
@[leanto] def inPairList : List (UInt8 × Nat) := [(1, 2)]
@[leanto] def inSome : Option UInt64 := some 5
@[leanto] def inOk : Except String UInt8 := .ok 5
@[leanto] def mapKey (m : HashMap UInt8 Nat) : HashMap UInt8 Nat := m.insert 5 1
@[leanto] def mapVal (m : HashMap Nat UInt8) : HashMap Nat UInt8 := m.insert 5 1
@[leanto] def mapGet (m : HashMap UInt8 Nat) : Nat := m.getD 5 0
@[leanto] def push (xs : Array UInt8) : Array UInt8 := xs.push 7
@[leanto] def cons (xs : List UInt16) : List UInt16 := 7 :: xs
@[leanto] def contains (xs : List UInt8) : Bool := xs.contains 3
@[leanto] def ite (b : Bool) : UInt8 := if b then 1 else 2
@[leanto] def getD (xs : Array UInt8) : UInt8 := xs.getD 0 9
@[leanto] def optD (o : Option UInt32) : UInt32 := o.getD 4
@[leanto] structure S where
  a : UInt8
  b : List UInt8
@[leanto] def mkS : S := { a := 1, b := [2, 3] }
@[leanto] def gen {α : Type} (x : α) : List α := [x, x]
@[leanto] def genAt : List UInt8 := gen 3
@[leanto] def lam : List UInt8 := [1, 2].map (· + 1)
@[leanto] def foldU (xs : List UInt8) : UInt8 := xs.foldl (· + ·) 0
@[leanto] def cmpLit (x : UInt8) : Bool := x == 3 || x < 2
@[leanto] def bigU (x : UInt64) : UInt64 := x + 18446744073709551615

end Probe.ULit
