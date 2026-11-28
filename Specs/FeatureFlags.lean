import Examples.FeatureFlags

/-!
# Spec: feature-flag rollouts

`inRollout flag userId p` admits a user when their bucket for the flag is
below `p`. The useful properties, for every flag, user and percentage (no
assumptions): buckets are in `0..99`; raising the percentage never removes
anyone; 0% admits nobody; 100% or more admits everybody. That the bucket is
the same in every language is not a theorem: the conformance vectors
(tests/vectors/featureflags.json) check it.
-/

namespace Examples.FeatureFlags.Spec
open Examples.FeatureFlags

/-- Every bucket is one of `0, 1, …, 99`. -/
def bucketBelow100 : Prop := ∀ flag userId, bucket flag userId < 100

/-- Raising a rollout's percentage only adds users. -/
def monotone : Prop :=
  ∀ flag userId p q, p ≤ q → inRollout flag userId p = true → inRollout flag userId q = true

/-- A 0% rollout admits nobody. -/
def nobodyAtZero : Prop := ∀ flag userId, inRollout flag userId 0 = false

/-- A rollout of 100% or more admits everybody. -/
def everybodyFrom100 : Prop := ∀ flag userId p, 100 ≤ p → inRollout flag userId p = true

end Examples.FeatureFlags.Spec
