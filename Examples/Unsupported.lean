import Leanto

/-! Constructs leanto does not support yet. `tests/errors/` snapshots the
located errors they produce. -/

namespace Examples.Unsupported

/-- Higher-order, `Option`, `Except`. -/
@[leanto] def findPrice (items : List (String × Nat)) (sku : String) : Except String Nat :=
  match items.find? (fun p => p.1 == sku) with
  | some (_, c) => .ok c
  | none => .error s!"unknown sku {sku}"

/-- Dependent type: `Fin n`. -/
@[leanto] def finVal {n : Nat} (i : Fin n) : Nat := i.val + n

/-- `Except` do-block with `for`/`let mut`/`throw` (M3 preview). -/
@[leanto] def checkAll (xs : List Nat) : Except String Nat := do
  let mut acc := 0
  for x in xs do
    if x == 0 then throw "zero"
    acc := acc + x
  return acc

/-- Nested `Option` would collapse to `null`. -/
@[leanto] def nested (o : Option (Option Nat)) : Nat :=
  match o with
  | some (some n) => n
  | _ => 0

end Examples.Unsupported
