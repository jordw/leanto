import Leanto
/-! The JSON of a number that can be negative (Go had no place for its text). -/
namespace Small.Fixtures.NegativeJson
structure Account where
  name : String
  balance : Int
@[leanto] def deposit (a : Account) (n : Int) : Account := { a with balance := a.balance + n }
@[leanto] def describe (a : Account) : String := s!"{a.name}: {a.balance}"
end Small.Fixtures.NegativeJson
