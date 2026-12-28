import P3A.Api

namespace P3B

@[leanto] inductive Result_ where
  | none
  | cell (of : P3A.Cell Bool)
  | more (first : Result_) (rest : List Result_)
@[leanto] def result (n : Nat) : Result_ :=
  if n % 3 == 0 then .none else if n % 3 == 1 then .cell ⟨.ok (n % 2 == 0)⟩ else .more (.cell ⟨.error s!"e{n}"⟩) [.none, .cell ⟨.ok true⟩]
def cells (r : Result_) : Nat := match r with
  | .none => 0
  | .cell ⟨.ok b⟩ => if b then 2 else 1
  | .cell ⟨.error e⟩ => e.length
  | .more f r => cells f + r.length
@[leanto] def size (r : Result_) : Nat := cells r
@[leanto] def report (n : Nat) : String := s!"{size (result n)}"

end P3B
