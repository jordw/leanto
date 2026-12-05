import Leanto
/-! `Nat53`/`Int53` at the host boundary: Lean's values always satisfy
`val ≤ max53` (a proof field); the Rust API takes a bare `u64`/`i64`. -/
namespace Probe.Bounded
open Leanto

@[leanto] def addN (a b : Nat53) : Nat53 := a + b
@[leanto] def mulN (a b : Nat53) : Nat53 := a * b
@[leanto] def addI (a b : Int53) : Int53 := a + b
@[leanto] def negI (a : Int53) : Int53 := -a

@[leanto] def report : List String :=
  [toString (addN (Nat53.ofNat (2^60)) 1).val, toString (negI (Int53.ofInt (-(2^60)))).val]

end Probe.Bounded
