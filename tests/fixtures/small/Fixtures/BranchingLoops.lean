import Leanto
/-! Loops that go round with one of several constructors, as an `if` says. -/
namespace Small.Fixtures.BranchingLoops
inductive Mode where
  | idle (n : Nat)
  | busy (k : Nat) (s : String)
@[leanto] def run : Nat → Mode → Nat
  | 0, .idle n => n
  | 0, .busy k s => k + s.length
  | n + 1, .idle k => run n (if k % 2 == 0 then .busy (k + 1) "a" else .idle (k + 2))
  | n + 1, .busy k _ => run n (.idle (k + 3))
inductive Rope where
  | leaf (n : Nat)
  | node (a b : Rope)
@[leanto] def grow : Nat → Rope → Nat
  | 0, .leaf n => n
  | 0, .node _ _ => 0
  | n + 1, r => grow n (if n % 2 == 0 then .node r (.leaf n) else .leaf n)
@[leanto] def report (n : Nat) : String :=
  toString (run n (.idle n)) ++ " " ++ toString (run (n + 1) (.busy n "abc")) ++ " " ++ toString (grow n (.leaf 5)) ++ " " ++ toString (grow (n + 1) (.leaf 5))
end Small.Fixtures.BranchingLoops
