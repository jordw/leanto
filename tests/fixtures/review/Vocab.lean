import Leanto.Specs
import Leanto.Vocab

/-!
# `@[leanto_vocab]` cases for `leanto review`

The three readability targets of the review brief, with and without terminology:
the same statements are in this module (annotated functions) and the output
shows what is user-supplied (`«…»`) and what the renderer established.
-/

namespace ReviewVocab

@[leanto_vocab "discounted price" (cents "original price" "cents") (percent "discount percentage" "percent")]
def discounted (cents percent : Nat) : Nat := cents * (100 - percent) / 100

@[leanto_vocab "included in the rollout" (flag "feature flag") (userId "user") (p "rollout percentage" "percent")]
def inRollout (flag : String) (userId : String) (p : Nat) : Bool := flag.length + userId.length < p

@[leanto_vocab "refund" (paid "payment amount" "cents") (requested "requested refund amount" "cents")]
def refund (paid requested : Nat) : Nat := min paid requested

def plain (cents percent : Nat) : Nat := cents * percent

/-- One parameter labelled, the other not. -/
@[leanto_vocab "scaled amount" (cents "amount" "cents")]
def scaled (cents factor : Nat) : Nat := cents * factor

namespace Spec

@[leanto_unproved] def discountAtMost : Prop := ∀ cents percent, discounted cents percent ≤ cents
@[leanto_unproved] def discountPlain : Prop := ∀ cents percent, plain cents percent ≤ cents
@[leanto_unproved] def rolloutMonotone : Prop :=
  ∀ flag userId p q, p ≤ q → inRollout flag userId p = true → inRollout flag userId q = true
@[leanto_unproved] def refundAtMost : Prop := ∀ paid requested, refund paid requested ≤ paid
@[leanto_unproved] def nestedArgs : Prop := ∀ a b : Nat, refund (a + 1) (b - 1) ≤ a + 1
@[leanto_unproved] def halfLabelled : Prop := ∀ a b : Nat, scaled a b ≥ 0
@[leanto_unproved] def inNegation : Prop := ∀ cents percent, ¬ discounted cents percent > cents

end Spec
end ReviewVocab
