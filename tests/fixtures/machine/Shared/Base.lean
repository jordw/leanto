import Leanto
/-! A type that another model takes from here: a value of it is known in both (tests/genout/same-namespace.sh). -/
namespace Domain
structure Entry where
  id : Nat
  log : Array Nat
end Domain
@[leanto] def entryId (e : Domain.Entry) : Nat := e.id
@[leanto] def keepEntry (e : Domain.Entry) : Domain.Entry := e
