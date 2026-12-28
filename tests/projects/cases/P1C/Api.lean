import P1B.Api

namespace P1C

@[leanto] structure Page (α : Type) where
  right : α
  first : P1A.Page
  rest : Array P1B.Page
@[leanto] def make (n : Nat) : Page P1A.Side := { right := P1A.sides n, first := P1A.page n, rest := (P1B.pages n).toArray }
@[leanto] def size (p : Page P1A.Side) : Nat :=
  P1A.width p.first + P1B.total ⟨p.rest.toList, 1⟩ + (match p.right with | .left => 10 | .right => 20 | .size => 30)
@[leanto] def report (n : Nat) : String := s!"{size (make n)}"

end P1C
