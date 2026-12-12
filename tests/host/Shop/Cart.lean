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

/-! Lean's results for the values tests/host/run.sh checks in TypeScript and
Ruby: the host project's build fails if they change. -/
#guard subtotal [⟨"a", 250, 3⟩, ⟨"b", 99, 1⟩] == 849
#guard subtotal [] == 0
#guard discounted 849 15 == 722
#guard discounted 10 200 == 0

end Shop.Cart
