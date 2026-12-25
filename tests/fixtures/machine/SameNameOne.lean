import Leanto
/-! A type in no namespace, of a name that a type of another model has too (tests/genout/own-names.sh). -/
structure State where
  count : Int
  log : List Nat
@[leanto] def keepOne (s : State) : State := s
@[leanto] def nextOne (s : State) : Int := s.count + 1
