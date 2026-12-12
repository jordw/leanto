import Leanto

/-! What an explore record may claim (tests/contract/records-strict.sh):

* `guardFn`: used by `guarded` only in its actions' `if` condition, which
  the model assumes rather than runs as a step: not "explored"
* `guardStep`: `guarded`'s step: explored
* `coarseStep`: stepped by `coarse`, whose `Hashable` looks at `id` only.
  A fingerprinted search merges `⟨1, false⟩` and `⟨1, true⟩` and never sees
  the violating `⟨2, true⟩`; `--record` explores exact states, so the record
  says violated and `coarseStep` is never listed
-/

open Leanto Leanto.Explore

namespace Fixtures.ContractExploreGuard

@[leanto] def guardFn (n : Nat) : Bool := n < 3

@[leanto] def guardStep (n : Nat) : Nat := n + 1

@[leanto] def coarseStep (n : Nat) : Nat := n + 1

structure Count where
  n : Nat
  deriving BEq, Hashable, Repr

@[leanto_explore] def guarded : Spec Count Unit where
  init := [⟨0⟩]
  actions s := if guardFn s.n then [()] else []
  step s _ := ⟨guardStep s.n⟩
  properties := [
    .invariant "atMostThree" (·.n ≤ 3),
    .reachable "reachesThree" (·.n == 3)]

/-- Two states with the same `id` hash alike: a lawful but coarse instance. -/
structure Tagged where
  id : Nat
  bad : Bool
  deriving BEq, Repr

instance : Hashable Tagged := ⟨fun s => hash s.id⟩

@[leanto_explore] def coarse : Spec Tagged Bool where
  init := [⟨0, false⟩]
  actions s := if s.id == 0 then [false, true] else if s.id < 3 then [false] else []
  step s a := if s.id == 0 then ⟨coarseStep s.id, a⟩ else ⟨coarseStep s.id, s.bad⟩
  properties := [.invariant "neverBadAtTwo" (fun s => !(s.id == 2 && s.bad))]

end Fixtures.ContractExploreGuard
