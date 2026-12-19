import {{name}}.Api

/-!
# What {{name}} promises

Each `def` of type `Prop` here is a promise about `Api.lean`, proved in
`Proof.lean` beside it; `{{check}}` (models check) fails if a promise has
no proof. Under the convention in `leanto.toml`, every exported function
needs a proved spec by default.
-/

namespace {{name}}.Spec

/-- A line's total is its price times its quantity. -/
def total_eq : Prop :=
  ∀ item : LineItem, item.total = item.unitCents * item.qty

/-- A discount never raises the price. -/
def discountNeverRaises : Prop :=
  ∀ cents percent, discounted cents percent ≤ cents

/-- Splitting an order in two does not change what it costs. -/
def subtotalOfAppend : Prop :=
  ∀ a b, subtotal (a ++ b) = subtotal a + subtotal b

end {{name}}.Spec
