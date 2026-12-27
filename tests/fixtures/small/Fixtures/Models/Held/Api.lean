import Leanto
/-! Types whose parameter this model uses at an option too, so that its file says of `Span` both what it is and what an option of it holds;
`HeldUsed` uses them, and has no such use itself. -/
namespace Small.Fixtures.Models.Held

structure Span (α : Type) where
  least : α
  most : Option α
structure Slot (α : Type) where
  v : Option α
@[leanto] def width (s : Span Nat) : Nat := s.most.getD 9 - s.least
@[leanto] def widthOpt (s : Span (Option Nat)) : Nat := (s.most.getD none).getD 9 - s.least.getD 0
@[leanto] def slot (s : Slot Nat) : Nat := s.v.getD 3
@[leanto] def slotOpt (s : Slot (Option Nat)) : Nat := match s.v with | none => 0 | some none => 1 | some (some n) => n + 2
end Small.Fixtures.Models.Held
