import Leanto
/-! A host function's result compared inside of `decide`: Lean's term has the comparison twice, as what is decided and in what
decides it, and the call is made once. Refused before 0.12.6 as a call that can run more than once. -/
namespace Small.Fixtures.CallbacksDecide

@[leanto] def atLeast (score : Nat → Nat) (limit m : Nat) : Bool := decide (limit ≤ score m)
@[leanto] def within (score : Nat → Nat) (low high a b : Nat) : Bool := decide (low ≤ score a ∧ ¬ score b ≤ high)
@[leanto] def same (name : Nat → String) (n : Nat) (s : String) : Bool := decide (name n = s) || n == 0
@[leanto] def count (score : Nat → Nat) (limit : Nat) (ms : List Nat) : Nat := (ms.filter fun m => decide (limit < score m)).length

end Small.Fixtures.CallbacksDecide
