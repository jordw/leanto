import P5A.Api

namespace P5B

@[leanto] def score (n : Nat) (e : P5A.Entry Char) : Option (List (Leanto.Map String (Option Int))) :=
  let k := n + (match e.kind with | .error m => m | .ok c => c.toNat) + e.of.toNat
  if k % 3 == 0 then none else some ((List.range (k % 3)).map fun i => (Leanto.Map.empty : Leanto.Map String (Option Int)).insert s!"k{i}" (if i == 0 then none else some (Int.ofNat i)))
@[leanto] def report (n : Nat) : String := s!"{((score n { kind := .ok 'x', of := 'y' }).getD []).length}"

end P5B
