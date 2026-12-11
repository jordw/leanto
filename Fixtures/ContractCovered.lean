import Leanto

/-! `--require-spec` (proposals/rpc-interface.md): every public function here
has a spec, but `clampLow` only a tested-only one. `gen --proofs --require-spec`
fails on `clampLow`; `--require-spec=any` passes. -/

namespace Fixtures.ContractCovered

@[leanto] def triple (n : Nat) : Nat := 3 * n

@[leanto] def clampLow (n : Nat) : Nat := if n < 10 then 10 else n

namespace Spec
def tripleAdds : Prop := ∀ n, triple n = n + n + n

/-- Checked by tests only. -/
@[leanto_unproved] def clampLowAtLeastTen : Prop := ∀ n, 10 ≤ clampLow n
end Spec

theorem tripleAdds : Spec.tripleAdds := by
  intro n; simp [triple]; omega

end Fixtures.ContractCovered
