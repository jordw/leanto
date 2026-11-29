import Leanto

namespace Shop.Cart

@[leanto] structure LineItem where
  sku       : String
  unitCents : Nat
  qty       : Nat

@[leanto] def subtotal (items : List LineItem) : Nat :=
  items.foldl (fun acc i => acc + i.unitCents * i.qty) 0

/-- Truncating division and subtraction: the generated code calls leanto's
runtime (written next to it by `gen`). -/
@[leanto] def discounted (cents pct : Nat) : Nat :=
  cents - cents * pct / 100

end Shop.Cart
