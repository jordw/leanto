import Leanto

/-! A type of one name in two models (`Page`), one that is called as a function here is in Go (`Total`), and an enumeration whose values
are called as fields are. -/
namespace P1A

@[leanto] inductive Side where | left | right | size
  deriving Repr
@[leanto] structure Page where
  title : String
  side : Side
@[leanto] structure Total (α : Type) where
  of : α
  n : Nat

@[leanto] def sides (n : Nat) : Side := if n % 3 == 0 then .left else if n % 3 == 1 then .right else .size
@[leanto] def page (n : Nat) : Page := { title := s!"page {n}", side := sides n }
@[leanto] def width (p : Page) : Nat := p.title.length + (match p.side with | .left => 1 | .right => 2 | .size => 3)
@[leanto] def widths (t : Total Nat) : Nat := t.of + t.n
@[leanto] def report (n : Nat) : String := s!"{width (page n)} {widths ⟨n, 3⟩}"

end P1A
