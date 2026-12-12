import Leanto

/-! The contract block shows at most five spec lines, strongest first
(Leanto/Backend/Common.lean, `contractLinesOf`), so the lines it leaves out
are the weakest; its last line must say what they are
(tests/contract/cap.sh). `fee` has five proved specs and one tested-only
spec: the tested-only one is the line left out. -/

open Leanto

namespace Fixtures.ContractCap

@[leanto] def fee (n : Nat) : Nat := if n > 100 then 5 else 0

namespace Spec
def feeSmall : Prop := ∀ n, fee n ≤ 5
def feeA : Prop := ∀ n, fee n ≤ 6
def feeB : Prop := ∀ n, fee n ≤ 7
def feeC : Prop := ∀ n, fee n ≤ 8
def feeD : Prop := ∀ n, fee n ≤ 9
/-- Checked by tests only. -/
@[leanto_unproved] def feeZeroBelow : Prop := ∀ n, n ≤ 100 → fee n = 0
end Spec

theorem feeSmall : Spec.feeSmall := by intro n; unfold fee; split <;> omega
theorem feeA : Spec.feeA := by intro n; unfold fee; split <;> omega
theorem feeB : Spec.feeB := by intro n; unfold fee; split <;> omega
theorem feeC : Spec.feeC := by intro n; unfold fee; split <;> omega
theorem feeD : Spec.feeD := by intro n; unfold fee; split <;> omega

end Fixtures.ContractCap
