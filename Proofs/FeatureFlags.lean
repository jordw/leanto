import Specs.FeatureFlags

/-! # Proofs: feature-flag rollouts (`Specs/FeatureFlags.lean`) -/

open Examples.FeatureFlags

theorem Examples.FeatureFlags.bucketBelow100 : Spec.bucketBelow100 := fun _ _ =>
  Nat.mod_lt _ (by decide)

theorem Examples.FeatureFlags.monotone : Spec.monotone := by
  intro flag userId p q hpq h
  simp only [inRollout, decide_eq_true_eq] at *
  omega

theorem Examples.FeatureFlags.nobodyAtZero : Spec.nobodyAtZero := by
  intro flag userId
  simp [inRollout]

theorem Examples.FeatureFlags.everybodyFrom100 : Spec.everybodyFrom100 := by
  intro flag userId p hp
  have := bucketBelow100 flag userId
  simp only [inRollout, decide_eq_true_eq]
  omega
