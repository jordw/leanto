import Leanto

/-! Explored models in the contract (M2, proposals/rpc-interface.md): models
tagged `@[leanto_explore]` whose step is, or mentions, public functions, and
what `leanto contract --records` makes of a record of each. Not imported by
the root `Fixtures`: nothing here is generated into the language trees.
`tests/contract/records.sh` runs the models with `--record`, reads the records
and snapshots the result.

* `tick`: stepped by `counter` (through the helper `counterStep`), whose
  invariant holds: "explored within bounds" once a current record exists
* `tickBad`: stepped by `runaway`, whose invariant is violated: never listed
* `other`: mentioned by `unrecorded`, a model nobody recorded: never listed
* `plain`: no model at all
-/

open Leanto Leanto.Explore

namespace Fixtures.ContractExplore

@[leanto] def tick (n : Nat) : Nat := if n < 3 then n + 1 else n

@[leanto] def tickBad (n : Nat) : Nat := n + 1

@[leanto] def other (n : Nat) : Nat := n * 2

@[leanto] def plain (n : Nat) : Nat := n

/-- A structure, not a bare `Nat`: written when the explorer merged the
states 0 and 1 of a `Nat` (fixed 2026-12-11; Fixtures/ExploreFingerprint.lean
is the regression test). -/
structure Count where
  n : Nat
  deriving BEq, Hashable, Repr

structure Bounds where
  /-- how many ticks the counter may be asked for -/
  top : Nat := 4

/-- The helper in the model's own module that mentions `tick`. -/
def counterStep (s : Count) (_ : Unit) : Count := ⟨tick s.n⟩

/-- A counter driven by `tick`: it never exceeds 3. -/
@[leanto_explore] def counter (b : Bounds) : Spec Count Unit where
  init := [⟨0⟩]
  actions s := if s.n < b.top then [()] else []
  step := counterStep
  properties := [
    .invariant "atMostThree" (·.n ≤ 3) "tick saturates at 3",
    .reachable "reachesThree" (·.n == 3)]

/-- A counter driven by `tickBad`: it does not stop, so its invariant fails. -/
@[leanto_explore] def runaway : Spec Count Unit where
  init := [⟨0⟩]
  actions s := if s.n < 6 then [()] else []
  step s _ := ⟨tickBad s.n⟩
  properties := [.invariant "atMostThree" (·.n ≤ 3)]

/-- Never recorded. -/
@[leanto_explore] def unrecorded : Spec Count Unit where
  init := [⟨0⟩]
  actions s := if s.n < 3 then [()] else []
  step s _ := ⟨other s.n⟩
  properties := [.invariant "small" (·.n ≤ 100)]

end Fixtures.ContractExplore
