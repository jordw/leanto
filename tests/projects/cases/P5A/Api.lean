import Leanto

/-! `Except` in a type of a model that the third doesn't use itself. -/
namespace P5A

@[leanto] structure Entry (α : Type) where
  kind : Except Nat Char
  of : α
@[leanto] def size (e : Entry Nat) : Nat := (match e.kind with | .error n => n | .ok c => c.toNat) + e.of
@[leanto] def report (n : Nat) : String := s!"{size { kind := .error n, of := n }}"

end P5A
