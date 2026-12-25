import Leanto
/-! A type that has the whole name, namespace and all, of one of another module (tests/genout/same-namespace.sh). -/
namespace Domain
structure State where
  count : Nat
  log : Array Nat
end Domain
@[leanto] def keepTwo (s : Domain.State) : Domain.State := s
@[leanto] def nextTwo (s : Domain.State) : Nat := s.count + 1
/-- The type inside of others, whose mark names it too. -/
@[leanto] def bothTwo (p : Domain.State × Array Domain.State) : Domain.State × Array Domain.State := p
@[leanto] def sumTwo (p : Domain.State × Array Domain.State) : Nat := p.1.count + 1
