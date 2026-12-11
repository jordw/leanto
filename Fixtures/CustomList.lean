import Leanto

/-!
# List operations with a deliberately non-structural `BEq` / `Max` / `Min`

`List.contains`, `List.elem`, `Array.contains`, `List.erase` and
`List.max?`/`List.min?` must use the instance Lean is given, not host
structural equality/order. The instances here are for builtin element
types (`String`, `Nat`), passed explicitly with `@…`, so the elaborated
term carries the custom instance argument: case-insensitive `String`
equality, parity `Nat` equality, `String` order by length, and reversed
`Nat` order. Expected values come from Lean (`Fixtures/Replay/CustomList`).
-/

namespace Fixtures.CustomList

def lower (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- Case-insensitive `String` equality (not structural). -/
@[instance_reducible] def ciBEq : BEq String := ⟨fun a b => lower a == lower b⟩

/-- Equality of `Nat`s by parity (not structural). -/
@[instance_reducible] def parityBEq : BEq Nat := ⟨fun a b => a % 2 == b % 2⟩

/-- `String` order by length (not lexicographic). -/
@[instance_reducible] def byLenMax : Max String := ⟨fun a b => if a.length ≥ b.length then a else b⟩
@[instance_reducible] def byLenMin : Min String := ⟨fun a b => if a.length ≤ b.length then a else b⟩

/-- Reversed `Nat` order: `max` is `Nat.min`. -/
@[instance_reducible] def revMaxNat : Max Nat := ⟨fun a b => Nat.min a b⟩
@[instance_reducible] def revMinNat : Min Nat := ⟨fun a b => Nat.max a b⟩

@[leanto] def containsCI (xs : List String) (x : String) : Bool :=
  @List.contains String ciBEq xs x

@[leanto] def elemCI (x : String) (xs : List String) : Bool :=
  @List.elem String ciBEq x xs

@[leanto] def arrayContainsCI (xs : Array String) (x : String) : Bool :=
  @Array.contains String ciBEq xs x

@[leanto] def containsParity (xs : List Nat) (x : Nat) : Bool :=
  @List.contains Nat parityBEq xs x

@[leanto] def eraseParity (xs : List Nat) (x : Nat) : List Nat :=
  @List.erase Nat parityBEq xs x

@[leanto] def maxByLen (xs : List String) : Option String :=
  @List.max? String byLenMax xs

@[leanto] def minByLen (xs : List String) : Option String :=
  @List.min? String byLenMin xs

@[leanto] def maxRev (xs : List Nat) : Option Nat :=
  @List.max? Nat revMaxNat xs

@[leanto] def minRev (xs : List Nat) : Option Nat :=
  @List.min? Nat revMinNat xs

@[leanto] def maxPairRev (a b : Nat) : Nat :=
  @Max.max Nat revMaxNat a b

/-- The standard instances, as a control: structural equality/order. -/
@[leanto] def containsStd (xs : List String) (x : String) : Bool := xs.contains x
@[leanto] def maxStd (xs : List Nat) : Option Nat := xs.max?

end Fixtures.CustomList
