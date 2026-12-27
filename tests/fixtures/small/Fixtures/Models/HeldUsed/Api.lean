import tests.fixtures.small.Fixtures.Models.Held.Api
/-! What Held has, at a number alone; and a type of its own in terms of it. -/
namespace Small.Fixtures.Models.HeldUsed
open Small.Fixtures.Models.Held

structure Row (α : Type) where
  a : Span α
  b : Slot α
@[leanto] def make (n : Nat) : Span Nat := ⟨n, if n = 0 then none else some (n + 2)⟩
@[leanto] def row (r : Row Nat) : Nat := width r.a + slot r.b
@[leanto] def report (n : Nat) : String := s!"{width (make n)} {row ⟨make n, ⟨some n⟩⟩} {row ⟨⟨n, some 100⟩, ⟨none⟩⟩}"
end Small.Fixtures.Models.HeldUsed
