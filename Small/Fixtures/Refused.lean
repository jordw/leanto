import Leanto
/-! Not foldr-shaped (the recursive call is on the tail's tail, under a
nested match): still refused, not in fixtures.sh's gen list. -/
namespace Small.Fixtures.Refused

@[leanto] def everySecond : List Nat → Nat
  | [] => 0
  | [_] => 1
  | _ :: _ :: xs => 1 + everySecond xs

/-- A function passed in as a parameter (a callback): refused until 0.9,
with a message saying so rather than a bare "no rule". -/
@[leanto] def credited (isCred : Nat → Bool) (x : Nat) : Bool := isCred x

end Small.Fixtures.Refused
