import Specs.{{name}}

/-!
# Proofs of `Specs/{{name}}.lean`

One theorem per promise, its type the promise's name. Lean checks each
proof when it builds; `{{check}}` checks that every promise has one.
-/

namespace {{name}}

theorem discountNeverRaises : Spec.discountNeverRaises := by
  intro cents percent
  simp only [discounted]
  omega

theorem subtotalOfAppend : Spec.subtotalOfAppend := by
  intro a b
  simp [subtotal]

end {{name}}
