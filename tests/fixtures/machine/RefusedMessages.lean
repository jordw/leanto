import Leanto
/-! What gen says when a function has no spec that counts (tests/genout/messages.sh): only a hypothesis of its one spec mentions it. -/
namespace Fixtures.RefusedMessages

@[leanto] def spend (balance cents : Nat) : Option Nat := if cents ≤ balance then some (balance - cents) else none

/-- Says nothing if `spend` never gives `some`. -/
def Spec.spendLess : Prop := ∀ b c r, spend b c = some r → r ≤ b
theorem spendLess : Spec.spendLess := by
  intro b c r h; unfold spend at h; split at h
  · cases h; exact Nat.sub_le ..
  · cases h

end Fixtures.RefusedMessages
