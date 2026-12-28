import P2B.Api

namespace P2C

@[leanto] structure Row where
  key : P2A.Paged (P2A.Paged UInt32)
  found : Except (Array Bool) P2B.Item
@[leanto] def paged (c : UInt32) (n : Nat) : P2A.Paged UInt32 := { size := c, items := List.replicate (n % 3) 7, next := if n % 2 == 0 then some 9 else none }
@[leanto] def row (n : Nat) : Row := {
  key := { size := paged 1 n, items := [paged 2 n, paged 3 (n + 1)], next := none }
  found := if n % 2 == 0 then .error #[true, n % 3 == 0] else .ok (P2B.item n) }
@[leanto] def text (p : P2A.Paged UInt32) : String := s!"{p.size}{p.items}{(match p.next with | none => 0 | some c => c)}"
/-- Two parts that are the same, of which each is a statement in Go. -/
@[leanto] def twice (n : Nat) : Nat :=
  P2A.number (if n % 3 == 1 then .failed (.error "abc") else .known n) + P2A.number (if n % 3 == 1 then .failed (.error "abc") else .known n)
@[leanto] def report (n : Nat) : String :=
  let r := row n
  s!"{text r.key.size} {(r.key.items.map text)} {match r.found with | .ok i => i.name | .error bs => toString bs.size} {twice n}"

end P2C
