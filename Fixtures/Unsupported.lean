import Leanto
import Std.Data.HashSet
import Std.Data.HashMap

/-! Constructs leanto does not support yet. `tests/errors/` snapshots the
located errors they produce. -/

namespace Fixtures.Unsupported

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

/-- The order of a hash map's entries comes from Lean's bucket layout. -/
@[leanto] def mapEntries (m : Std.HashMap Nat Nat) : List (Nat × Nat) := m.toList

/-- Likewise the order of a hash set's elements, even through a do-block. -/
@[leanto] def setElems (xs : List Nat) : List Nat := Id.run do
  let mut s : Std.HashSet Nat := {}
  for x in xs do s := s.insert x
  return s.toList

structure Key where
  a : List Nat
  deriving BEq, Hashable

/-- Generated maps compare keys by value: builtin key types, and pairs,
structures and enums of them (not lists). -/
@[leanto] def keyed (m : Std.HashMap Key Nat) : Nat := m.size

end Fixtures.Unsupported
