import Leanto

/-!
# Short-circuit `&&` and `||` (proofs-0.8 M3, docs/findings.md)

Lean's `and` and `or` are lazy in their second argument, and the backends
emit `&&` and `||`, so a branch that returns `x || e` must not evaluate `e`
when `x` is `true`. `simpBool` rewrites `if x then x else e` into `x || e`
and `if x then e else x` into `x && e`; both shapes are here, each with an `e`
that faults on the empty list (`xs[0]!` panics there, and the evaluator faults
on the read) so that evaluating it would show.

The replayed cases (`Fixtures/Replay/LazyBool.lean`) take their results from
Lean, where the operand is not evaluated.
-/

namespace Fixtures.LazyBool

/-- The first element, or `false` when there is none: `xs[0]!` panics on `[]`
and returns the default, so the call itself is what would show a fault. -/
@[leanto] def headBool (xs : List Bool) : Bool := xs[0]!

/-- `x || headBool xs`, written as the `if` that `simpBool` turns into it. -/
@[leanto] def orElseHead (x : Bool) (xs : List Bool) : Bool :=
  if x then x else headBool xs

/-- `x && headBool xs`, written as the `if` that `simpBool` turns into it. -/
@[leanto] def andHead (x : Bool) (xs : List Bool) : Bool :=
  if x then headBool xs else x

end Fixtures.LazyBool
