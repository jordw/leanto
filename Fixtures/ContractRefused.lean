import Leanto

/-! `leanto gen --proofs` refuses a listed spec whose proof is missing, uses
`sorry` or a non-standard axiom, with the spec's location (the expected
errors are in `tests/errors/ContractRefused.txt`). One function per case, so
each spec is listed. -/

namespace Fixtures.ContractRefused

@[leanto] def withSorry (n : Nat) : Nat := n + 1
@[leanto] def withoutProof (n : Nat) : Nat := n + 2
@[leanto] def withAxiom (n : Nat) : Nat := n + 3

namespace Spec
def sorryCase : Prop := ∀ n, withSorry n = n + 1
def missingCase : Prop := ∀ n, withoutProof n = n + 2
def axiomCase : Prop := ∀ n, withAxiom n = n
end Spec

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem sorryCase : Spec.sorryCase := sorry

axiom wrong : ∀ n, withAxiom n = n

theorem axiomCase : Spec.axiomCase := wrong

end Fixtures.ContractRefused
