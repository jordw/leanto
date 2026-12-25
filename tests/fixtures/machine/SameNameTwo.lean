import Leanto
/-! A type in no namespace, of a name that a type of another model has too (tests/genout/own-names.sh). -/
structure State where
  count : Nat
  log : List Nat
@[leanto] def keepTwo (s : State) : State := s
@[leanto] def nextTwo (s : State) : Nat := s.count + 1
