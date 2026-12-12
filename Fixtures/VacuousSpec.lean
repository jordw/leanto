import Leanto

/-! Vacuous specs (Leanto/Vacuous.lean, docs/guide.md): `f` has three proved
specs that say nothing about it, `selfEq` (`f n = f n`), `trueConclusion` (a
conclusion of `True`) and `hypOwn` (`f n = 3 → f n = 3`), and one meaningful
spec, `sameValue`, whose two sides are different functions. `leanto check`
warns about the three and not about `sameValue`; `--require-spec` (one)
passes `f`, and `--require-spec=all` fails it and names the three
(tests/contract/vacuous.sh). -/

namespace Fixtures.VacuousSpec

@[leanto] def f (n : Nat) : Nat := 3 * n

def tripled (n : Nat) : Nat := n + n + n

namespace Spec
def selfEq : Prop := ∀ n, f n = f n
def trueConclusion : Prop := ∀ n, f n = 3 → True
def hypOwn : Prop := ∀ n, f n = 3 → f n = 3
def sameValue : Prop := ∀ n, f n = tripled n
end Spec

theorem selfEq : Spec.selfEq := by
  intro n; rfl

theorem trueConclusion : Spec.trueConclusion := by
  intro n _; trivial

theorem hypOwn : Spec.hypOwn := by
  intro n h; exact h

theorem sameValue : Spec.sameValue := by
  intro n; unfold f tripled; omega

end Fixtures.VacuousSpec
