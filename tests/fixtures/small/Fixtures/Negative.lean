import Leanto
/-! A field that can be negative. -/
namespace Small.Fixtures.Negative
structure Account where
  name : String
  balance : Int
@[leanto] def deposit (a : Account) (n : Int) : Account := { a with balance := a.balance + n }
@[leanto] def describe (a : Account) : String := s!"{a.name}: {a.balance}"
end Small.Fixtures.Negative
