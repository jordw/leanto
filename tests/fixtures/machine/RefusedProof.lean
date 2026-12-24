import Leanto
/-! Exported functions that take a proof are refused; one that such a function helps is not (tests/genout/refusals.sh). -/
namespace Fixtures.RefusedProof

@[leanto] def share (total people : Nat) (_h : people ≠ 0) : Nat := total / people
@[leanto] def first (xs : List Nat) (h : 0 < xs.length) : Nat := xs[0]

def helper (total people : Nat) (_h : people ≠ 0) : Nat := total / people
@[leanto] def shareOf (total people : Nat) : Option Nat := if h : people ≠ 0 then some (helper total people h) else none

end Fixtures.RefusedProof
