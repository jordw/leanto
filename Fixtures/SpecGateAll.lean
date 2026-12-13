import Leanto

/-! `--require-spec=all` (docs/guide.md, "Failing early"): every spec that
mentions `double` is proved and says something about it, so the gate passes
at every strength. `doubleIsPlusSelf` is a meaningful `f n = g n` (with `g` a
different function from `double`), and must not be flagged as vacuous. -/

namespace Fixtures.SpecGateAll

@[leanto] def double (n : Nat) : Nat := 2 * n

def plusSelf (n : Nat) : Nat := n + n

namespace Spec
def doubleIsPlusSelf : Prop := ∀ n, double n = plusSelf n
def doubleEven : Prop := ∀ n, double n % 2 = 0
end Spec

theorem doubleIsPlusSelf : Spec.doubleIsPlusSelf := by
  intro n; unfold double plusSelf; omega

theorem doubleEven : Spec.doubleEven := by
  intro n; unfold double; omega

end Fixtures.SpecGateAll
