import P5B.Api

namespace P5C

@[leanto] def put (y : Nat) : Option (Option (List (Leanto.Map String (Option Int)))) :=
  if y % 4 == 0 then none else some (P5B.score y { kind := if y % 2 == 0 then .error y else .ok 'x', of := 'z' })
@[leanto] def report (n : Nat) : String := s!"{(((put n).getD none).getD []).length}"

end P5C
