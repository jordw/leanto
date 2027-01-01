import Leanto
/-! Two matches written where values are used, each on what a call gives: the name that the first one's value got was the second's
too, and Rust, where both are in one scope, refused the function. -/
namespace Small.Fixtures.MatchBeside
inductive Side | left (a : Nat) | right (b : String) | none
def half (n : Nat) : Except String Nat := if n % 2 == 0 then .ok (n / 2) else .error "odd"
def small (n : Nat) : Option Nat := if n < 5 then some (n + 1) else none
def side (n : Nat) : Side := if n % 3 == 0 then .left n else if n % 3 == 1 then .right "r" else .none
@[leanto] def sum (n m : Nat) : Nat :=
  (match half n with | .error _ => 1 | .ok n => n) + (match half m with | .error _ => 2 | .ok n => n)
@[leanto] def said (n m : Nat) : String :=
  let say : Except String Nat → String | .error e => "no " ++ e | .ok n => toString n
  s!"{say (half n)} {say (half m)} {match small n with | none => "none" | some k => toString k}"
@[leanto] def sides (n : Nat) : String :=
  (match side n with | .left a => toString a | .right b => b | .none => "-") ++
  (match side (n + 1) with | .left a => toString a | .right b => b | .none => "-") ++
  (match side (n + 2) with | .left a => toString (a + (match half a with | .ok k => k | .error _ => 0)) | .right b => b | .none => "-")
@[leanto] def report (n : Nat) : String := s!"{sum n (n + 1)} {sum (n + 2) n} {said n (n + 3)} {said (n + 1) n} {sides n}"
end Small.Fixtures.MatchBeside
