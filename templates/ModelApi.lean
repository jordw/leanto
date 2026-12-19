import Leanto

/-!
# {{name}}: a model (see leanto.toml)

Everything marked `@[leanto]` is this model's public API, generated into
{{lang_name}} in `{{out}}/` by `{{gen}}`; the helpers it uses follow. The
model's specs are in `Spec.lean` beside this file, proved in `Proof.lean`,
and its public interface is committed in `schema.json`. Delete this example
when you no longer need it, or grow it into your rules.

`Nat` is a natural number: never negative (`3 - 5` is `0`), never
overflows. In {{lang_name}} it is {{nat_type}}. A list your app passes in
is best an `Array`: {{lang_name}} gets its own array type.
-/

namespace {{name}}

open Leanto

/-- A line of an order, as your app passes it in. -/
@[leanto] structure LineItem where
  sku : String
  unitCents : Nat
  qty : Nat

/-- What one line costs. -/
@[leanto] def LineItem.total (item : LineItem) : Nat :=
  item.unitCents * item.qty

/-- What the whole order costs. -/
@[leanto] def subtotal (items : Array LineItem) : Nat :=
  items.foldl (fun acc item => acc + item.total) 0

/-- Take `percent` percent off, rounding the discount down. A percent over
100 counts as 100. -/
@[leanto] def discounted (cents percent : Nat) : Nat :=
  cents - cents * min percent 100 / 100

end {{name}}
