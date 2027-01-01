import Leanto
/-! Functions of Lean's with a type inside that depends on a value: once refused with the words of Lean's kernel. -/
namespace Small.Fixtures.RefusedLibrary
@[leanto] def sorted (xs : List Nat) : Array Nat := xs.toArray.qsort (· < ·)
@[leanto] def place (xs : List Nat) : Option Nat := xs.toArray.idxOf? 3
end Small.Fixtures.RefusedLibrary
