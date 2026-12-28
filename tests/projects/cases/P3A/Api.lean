import Leanto

/-! A model that takes `Except` by way of another model's file; a file that is used by a type of its alone, and one that isn't used at all. -/
namespace P3A

@[leanto] structure Cell (α : Type) where
  value : Except String α
@[leanto] def value (c : Cell Nat) : Nat := match c.value with | .ok n => n | .error e => e.length
@[leanto] def report (n : Nat) : String := s!"{value ⟨if n % 2 == 0 then .ok n else .error "odd"⟩}"

end P3A
