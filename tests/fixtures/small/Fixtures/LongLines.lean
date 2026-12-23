import Leanto
/-!
# What doesn't fit on a line

The printers write some code in another form where it is too long for one line: a match arm that returns (Rust), a guard and a method
(Ruby), a function that is passed (Go), a case (Java). Each has to be read as what was proved in either form.
-/
namespace Small.Fixtures.LongLines

inductive State where
  | queued | starting | running (since : Nat) (attempts : Nat) | stopping (since : Nat) | finished
  deriving Repr, BEq, DecidableEq
inductive Phase where
  | running | stopped | closed
  deriving Repr, BEq, DecidableEq
structure View where
  state : State
  closeAsked : Bool
  assignedHost : Option String
  generation : Nat
  machine : Option Nat
  deriving Repr, BEq, DecidableEq
structure Desired where
  assignedHost : Option String
  generation : Nat
  phase : Phase
  deriving Repr, BEq, DecidableEq

/-- Returns early from the arm for all others, with a test inside the value. -/
@[leanto] def early (s : View) : Desired :=
  if s.state == .finished then ⟨none, s.generation, .closed⟩
  else if s.closeAsked then ⟨s.assignedHost, s.generation, .closed⟩
  else match s.state with
    | .queued => ⟨none, s.generation, .running⟩
    | _ => ⟨s.assignedHost, s.generation, if s.machine.isNone then .stopped else .running⟩
/-- The same in arms that have a name, with what the constructor holds and without. -/
@[leanto] def named (s : View) : Desired :=
  if s.closeAsked then ⟨s.assignedHost, s.generation, .closed⟩
  else match s.state with
    | .queued => ⟨s.assignedHost, s.generation + 1, if s.machine.isNone then .stopped else .running⟩
    | .running since attempts => ⟨s.assignedHost, s.generation + since * 1000 + attempts, if since < attempts then .stopped else .running⟩
    | .stopping since => ⟨s.assignedHost, s.generation + since * 1000, if since < s.generation then .stopped else .running⟩
    | _ => ⟨none, s.generation, .running⟩
/-- The value is the function's: nothing returns early. -/
@[leanto] def last (s : View) : Desired :=
  match s.state with
  | .queued => ⟨none, s.generation, .running⟩
  | .running since attempts => ⟨s.assignedHost, s.generation + since * 1000 + attempts, if since < attempts then .stopped else .running⟩
  | _ => ⟨s.assignedHost, s.generation, if s.machine.isNone then .stopped else .running⟩
/-- An `if` around the values, in both arms, and code that comes after the match. -/
@[leanto] def around (s : View) : Desired × Nat :=
  let d : Desired := match s.state with
    | .running since attempts =>
      if since < attempts then ⟨s.assignedHost, s.generation + since * 1000 + attempts * 1000000, .stopped⟩
      else ⟨s.assignedHost, s.generation + attempts * 1000 + since * 1000000, .running⟩
    | _ => if s.machine.isNone then ⟨s.assignedHost, s.generation + 1000000000, .stopped⟩ else ⟨none, s.generation, .running⟩
  (d, d.generation + 1)
/-- A match in an arm of a match. -/
@[leanto] def nested (s : View) (other : Option View) : Option Desired :=
  if s.closeAsked then none
  else match other with
    | some o => match o.state with
      | .running since attempts => some ⟨o.assignedHost, o.generation + since * 1000 + attempts * 1000000, if since < s.generation then .stopped else .running⟩
      | .finished => none
      | _ => some ⟨s.assignedHost, s.generation + o.generation * 1000000, if o.machine.isNone then .stopped else .running⟩
    | none => some ⟨s.assignedHost, s.generation + 1000000000000, if s.machine.isNone then .stopped else .running⟩
/-- A guard whose value and test are long. -/
@[leanto] def guards (firstNumber secondNumber thirdNumber : Nat) : Except String Nat :=
  if firstNumber * 1000 + secondNumber < thirdNumber * 1000000 + firstNumber then .error "the first number and the second are too small for the third number"
  else if firstNumber == secondNumber + thirdNumber && secondNumber != thirdNumber && firstNumber != 1000000 then .ok (firstNumber * secondNumber * thirdNumber + 1)
  else if thirdNumber == 0 then .error "none"
  else .ok (firstNumber * 1000000 + secondNumber * 1000 + thirdNumber * 1000000000 + firstNumber * secondNumber * thirdNumber)
/-- A whole function that is one long value. -/
@[leanto] def oneValue (firstNumber secondNumber : Nat) : Nat :=
  firstNumber * 1000000000 + secondNumber * 1000000 + firstNumber * secondNumber * 1000 + (firstNumber + secondNumber) * (firstNumber + 1)
/-- Returns early from a loop, with a long value. -/
@[leanto] def search (views : List View) (wanted : Nat) : Option Desired :=
  match views with
  | [] => none
  | v :: rest => match v.state with
    | .running since attempts =>
      if since + attempts * 1000 == wanted then some ⟨v.assignedHost, v.generation + since * 1000 + attempts * 1000000, if since < attempts then .stopped else .running⟩
      else search rest wanted
    | .finished => some ⟨v.assignedHost, v.generation + wanted * 1000000000, if v.machine.isNone then .stopped else .running⟩
    | _ => search rest wanted
/-- Long functions that are passed. -/
@[leanto] def passed (views : List View) (wanted : Nat) : List Nat :=
  (views.filter fun v => v.generation * 1000 + wanted * 1000000 < v.generation * v.generation + wanted * wanted * 1000).map fun v =>
    v.generation * 1000000000 + wanted * 1000000 + v.generation * wanted * 1000 + (v.generation + wanted) * (wanted + 1)
/-- Long text. -/
@[leanto] def text (s : View) : String :=
  match s.state with
  | .queued => "a machine that is waiting in the queue until a host has room for it, which can take a while: " ++ toString s.generation
  | .running since _ => if since == 0 then "it has just started" else "it has been running since the moment that this number says, on the host that it was given: " ++ toString since
  | _ => "something else than what the two cases above say, and a sentence that is too long for a line"

end Small.Fixtures.LongLines
