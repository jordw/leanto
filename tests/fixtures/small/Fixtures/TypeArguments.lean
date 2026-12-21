import Leanto
/-!
# `f(a < b, c > (d))`

TypeScript reads `a < b, c > (d)` as a call of `a` with the types `b` and `c`, where JavaScript has two comparisons.
-/
namespace Small.Fixtures.TypeArguments

def count (p q : Bool) (n : Nat) : Nat := match n with
  | 0 => (if p then 1 else 0) + (if q then 2 else 0)
  | n + 1 => count q p n

@[leanto] def inCall (a b c x y : Nat) (p : Bool) : Nat :=
  count (decide (a < b)) (!decide (c ≤ if p then x else y)) 1

@[leanto] def inPair (a b c x y : Nat) (p : Bool) : Bool × Bool :=
  (decide (a < b), !decide (c ≤ if p then x else y))

@[leanto] def inArray (a b c x y : Nat) (p : Bool) : Array Bool :=
  #[decide (a < b), !decide (c ≤ if p then x else y)]

@[leanto] def inBrackets (a c x y : Nat) (p : Bool) : Bool :=
  decide (a < if !decide (c ≤ if p then x else y) then x else y)

@[leanto] def separate (a b c x y : Nat) (p : Bool) : Bool :=
  decide (a < b) && !decide (c ≤ if p then x else y)

end Small.Fixtures.TypeArguments
