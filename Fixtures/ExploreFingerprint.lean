import Leanto

/-! The explorer's fingerprint set and the fingerprint 0 (docs/findings.md,
2026-12-11). `hash` is the identity on `Nat`, so the states 0 and 1 of a bare
`Nat` model have the fingerprints 0 and 1. The set used to store 0 as 1, so
state 1 was taken for state 0, already seen, and never expanded: state 2 was
never reached, and `twoIsBad`'s invariant was reported to hold. Run by
tests/explore/run.sh, with and without `--exact` (both must find the
violation after 2 steps). -/

open Leanto.Explore

namespace Fixtures.ExploreFingerprint

/-- Counts 0, 1, 2, 3; the state 2 breaks the invariant. -/
@[leanto_explore] def natCounter : Spec Nat Unit where
  init := [0]
  actions s := if s < 3 then [()] else []
  step s _ := s + 1
  properties := [.invariant "twoIsBad" (· != 2) "the state 2 is reached after two steps"]

end Fixtures.ExploreFingerprint
