import Leanto
namespace Probe.Big

@[leanto] def strTake (s : String) (n : Nat) : String := (s.take n).copy
@[leanto] def strDrop (s : String) (n : Nat) : String := (s.drop n).copy
@[leanto] def strGet (s : String) (n : Nat) : Char := String.Pos.Raw.get s ⟨n⟩
@[leanto] def strExtract (s : String) (a b : Nat) : String := String.Pos.Raw.extract s ⟨a⟩ ⟨b⟩
@[leanto] def strNext (s : String) (n : Nat) : Nat := (String.Pos.Raw.next s ⟨n⟩).byteIdx
@[leanto] def strPrev (s : String) (n : Nat) : Nat := (String.Pos.Raw.prev s ⟨n⟩).byteIdx
@[leanto] def listGet? (xs : List Nat) (i : Nat) : Option Nat := xs[i]?
@[leanto] def arrGet? (xs : Array Nat) (i : Nat) : Option Nat := xs[i]?
@[leanto] def arrGetD (xs : Array Nat) (i : Nat) : Nat := xs.getD i 7
@[leanto] def arrSet (xs : Array Nat) (i : Nat) : Array Nat := xs.set! i 9
@[leanto] def listSet (xs : List Nat) (i : Nat) : List Nat := xs.set i 9
@[leanto] def rot (xs : List Nat) (n : Nat) : List Nat := xs.rotateLeft n
@[leanto] def eraseIdx (xs : List Nat) (i : Nat) : List Nat := xs.eraseIdx i
@[leanto] def extract (xs : Array Nat) (a b : Nat) : Array Nat := xs.extract a b
@[leanto] def drop (xs : List Nat) (n : Nat) : List Nat := xs.drop n
@[leanto] def take (xs : List Nat) (n : Nat) : List Nat := xs.take n
@[leanto] def testBit (a n : Nat) : Bool := a.testBit n
@[leanto] def shr (a n : Nat) : Nat := a >>> n
@[leanto] def pow (a n : Nat) : Nat := a ^ n
@[leanto] def ipow (a : Int) (n : Nat) : Int := a ^ n
@[leanto] def u8OfBig (n : Nat) : UInt8 := n.toUInt8
@[leanto] def charOf (n : Nat) : Char := Char.ofNat n
@[leanto] def digits (n : Nat) : Nat := (toString n).length
@[leanto] def ofDigits (s : String) : Option Nat := s.toNat?
@[leanto] def iota (n : Nat) : Nat := (List.range n).length
@[leanto] def zipIdx (xs : List String) (n : Nat) : List (String × Nat) := xs.zipIdx n

end Probe.Big
