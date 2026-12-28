import P3B.Api

namespace P3C

@[leanto] structure Entry where
  found : Except P3B.Result_ (List Nat)
@[leanto] def entry (n : Nat) : Entry := ⟨if n % 2 == 0 then .error (P3B.result n) else .ok (List.range n)⟩
@[leanto] def size (e : Entry) : Nat := match e.found with | .error r => P3B.size r | .ok ns => ns.foldl (· + ·) 0
@[leanto] def report (n : Nat) : String := s!"{size (entry n)}"

end P3C
