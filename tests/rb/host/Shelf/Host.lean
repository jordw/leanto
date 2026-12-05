import Leanto
-- Values from host code (finding #8 of audit/rb/REPORT.md): a value that
-- is none of a type's constructors, or a number of the wrong kind, raises
-- ArgumentError instead of giving nil or a wrong result
namespace Shelf.Host

@[leanto] inductive Level where
  | low | mid | high
  deriving Leanto.EncodeJson

@[leanto] inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  | dot
  deriving Leanto.EncodeJson

@[leanto] structure Item where
  qty : Nat
  delta : Int
  deriving Leanto.EncodeJson

@[leanto] def levelRank : Level → Nat
  | .low => 1 | .mid => 2 | .high => 3

@[leanto] def area : Shape → Nat
  | .circle r => 3 * r * r
  | .rect w h => w * h
  | .dot => 0

@[leanto] def scale (k : Nat) (d : Int) (b : UInt8) : Int := k * d + b.toNat

end Shelf.Host
