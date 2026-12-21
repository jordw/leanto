import tests.fixtures.machine.MachineSym

/-! Review finding: `leanto check` accepts a `canon` that is not an orbit
representative (Leanto/Machine.lean, `auditSymmetry`, `IsSymmetry.canon_rel`).

`constCanon` is `symBuggy` (whose invariant fails after two inputs) with
`canon := fun _ => start` and the full audit of `symGood`. The audit checks
that `canon` is unchanged by each symmetry, that the step commutes, and that
invariants and `settled` agree: a constant `canon` passes all of them. The
quotient then has one state, so the search reports OK for a machine that
fails (`symBuggyPlain`, without `canon`). `tests/machine/review.sh` compares
the two verdicts; it fails while the bug is there. -/

namespace Fixtures.ReviewConstantCanon

open Leanto Fixtures.MachineSym

@[leanto_machine] def constCanon : Machine St In :=
  { symBuggy with canon := some fun _ => start }

end Fixtures.ReviewConstantCanon
