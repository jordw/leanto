import Examples.Cart

/-!
# Proposed spec: cart totals

What a checkout relies on: the subtotal is the sum of `unitCents * qty`, so
it does not depend on the order of the items and adding items adds their
subtotals; and the tier discount is a percentage that grows with the tier
and never exceeds 100. Proved in `Proofs/Cart.lean`. Proposed, not adopted:
`Specs/` is human-owned. No assumptions: any list of items.
-/

namespace Examples.Cart.Spec
open Examples.Cart

/-- The subtotal of two carts put together is the sum of their subtotals, and reordering
the items does not change it. -/
def subtotalAdditive : Prop := ∀ a b : List LineItem,
  subtotal (a ++ b) = subtotal a + subtotal b ∧ (a.Perm b → subtotal a = subtotal b)

/-- A line item costs `unitCents * qty`: a cart of one item has that subtotal; an item with
quantity `0` or price `0` adds nothing. -/
def subtotalLine : Prop := ∀ (sku : String) (unitCents qty : Nat),
  subtotal [{ sku, unitCents, qty }] = unitCents * qty

/-- The tier discount is a percentage (at most 100) and a higher tier never gets less. -/
def tierPctOrdered : Prop :=
  (∀ t, tierPct t ≤ 100) ∧ tierPct .basic ≤ tierPct .silver ∧ tierPct .silver ≤ tierPct .gold

end Examples.Cart.Spec
