import Leanto

/-!
# {{name}}: rules your app calls

Everything marked `@[leanto]` is generated into {{lang_name}} in
`{{out}}/` by `{{gen}}`; the helpers it uses follow. Write your own rules
here (or in modules under `{{name}}/`, imported from this file) and delete
this example when you no longer need it.

`Nat` is a natural number: never negative (`3 - 5` is `0`), never
overflows. In {{lang_name}} it is {{nat_type}}. For ids, counts,
quantities and timestamps, which never come near 2^53, use `Nat53` (or
`Int53`): it is {{nat53_type}} in {{lang_name}}, so your code passes its
own numbers with nothing to convert. Keep `Nat` for amounts that are
summed or multiplied without a known bound, such as money totals.
https://github.com/jordw/leanto/blob/main/docs/guide.md#numbers-nat-or-nat53-for-ids-counts-and-times
-/

namespace {{name}}

open Leanto

/-- A line of an order, as your app passes it in. -/
@[leanto] structure LineItem where
  sku : String
  unitCents : Nat
  /-- A count: a plain number in {{lang_name}}. -/
  qty : Nat53

/-- What one line costs. -/
@[leanto] def LineItem.total (item : LineItem) : Nat :=
  item.unitCents * item.qty.val

/-- What the whole order costs. -/
@[leanto] def subtotal (items : List LineItem) : Nat :=
  (items.map LineItem.total).sum

/-- Take `percent` percent off, rounding the discount down. A percent over
100 counts as 100. -/
@[leanto] def discounted (cents percent : Nat) : Nat :=
  cents - cents * min percent 100 / 100

end {{name}}
