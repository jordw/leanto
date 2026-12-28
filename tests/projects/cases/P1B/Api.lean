import P1A.Api

namespace P1B

@[leanto] inductive Page where
  | cover (of : P1A.Page)
  | plain (right : Nat) (left : List P1A.Side)
@[leanto] def pages (n : Nat) : List Page :=
  (List.range (n % 4)).map fun i => if i % 2 == 0 then .cover (P1A.page (n + i)) else .plain i [P1A.sides i, .size]
@[leanto] def size (p : Page) : Nat := match p with
  | .cover q => P1A.width q
  | .plain r l => r + l.length
/-- `Total` in Go, and so is the type. -/
@[leanto] def total (t : P1A.Total (List Page)) : Nat := (t.of.map size).foldl (· + ·) t.n
@[leanto] def report (n : Nat) : String := s!"{total ⟨pages n, n⟩}"

end P1B
