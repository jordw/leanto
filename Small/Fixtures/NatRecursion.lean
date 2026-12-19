import Leanto
/-! Bounded recursion on a `Nat` argument is accepted: its depth is the
argument's value (here a small exponent), as in 0.7. Only non-tail
recursion over a `List` or `Array`, whose depth is the input's length,
is refused. From a trial on real code (`pow10`, `pow2`). -/
namespace Small.Fixtures.NatRecursion

@[leanto] def pow10 : Nat → Nat
  | 0 => 1
  | n + 1 => 10 * pow10 n

@[leanto] def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

@[leanto] def scale (cents : Nat) (digits : Nat) : Nat := cents * pow10 digits

end Small.Fixtures.NatRecursion
