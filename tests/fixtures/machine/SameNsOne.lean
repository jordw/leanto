import Leanto
/-! A type that has the whole name, namespace and all, of one of another module (tests/genout/same-namespace.sh). -/
namespace Domain
structure State where
  count : Int
  log : Array Nat
end Domain
@[leanto] def keepOne (s : Domain.State) : Domain.State := s
@[leanto] def nextOne (s : Domain.State) : Int := s.count + 1
/-- The type inside of others, whose mark names it too. -/
@[leanto] def bothOne (p : Domain.State × Array Domain.State) : Domain.State × Array Domain.State := p
@[leanto] def sumOne (p : Domain.State × Array Domain.State) : Int := p.1.count + 1
