import Leanto

/-! `--require-spec=all` (docs/guide.md, "Failing early"): `clamp` has a proved
spec and a tested-only one. `--require-spec` (one) passes it, since one proved
spec is enough; `--require-spec=all` fails it and names `clampKeeps` as tested
only (tests/contract/spec-gate.sh). -/

namespace Fixtures.SpecGateTested

@[leanto] def clamp (n : Nat) : Nat := if n < 10 then 10 else n

namespace Spec
def clampAtLeastTen : Prop := ∀ n, 10 ≤ clamp n

/-- Checked by tests only. -/
@[leanto_unproved] def clampKeeps : Prop := ∀ n, 10 ≤ n → clamp n = n
end Spec

theorem clampAtLeastTen : Spec.clampAtLeastTen := by
  intro n; unfold clamp; split <;> omega

end Fixtures.SpecGateTested
