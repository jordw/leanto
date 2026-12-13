import Leanto

/-! Translation validation of the forms proofs-0.8 M2 transcribes beyond the first
set: field access and structure construction, `match` on a user inductive, a
lambda, a call of a helper that is not exported, and an application of a
function value. `tests/validate/run.sh` checks each one's label in all six
languages (proved), and `tests/validate/Mutant.lean` checks that a wrong
transcription of each is not proved. Not in the `Fixtures` root: a module of
its own, so the root's numbers do not move. -/

namespace Fixtures.ValidateForms

/-- A structure: field access (`p.x`). -/
structure Point where
  x : Nat
  y : Nat

/-- Field access: the transcription reads the fields as the IR does. -/
@[leanto] def Point.sum (p : Point) : Nat := p.x + p.y

/-- Structure construction, with its fields by name. -/
@[leanto] def mkPoint (a b : Nat) : Point := { x := a, y := b + 1 }

/-- Construction from the fields of another value. -/
@[leanto] def swapPoint (p : Point) : Point := { x := p.y, y := p.x }

/-- A user inductive. -/
inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  | dot

/-- `match` on a user inductive: each arm binds the fields it names. -/
@[leanto] def Shape.area : Shape → Nat
  | .circle r => 3 * r * r
  | .rect w h => w * h
  | .dot => 0

/-- A function that is not exported: a helper, transcribed and proved first. -/
def double (n : Nat) : Nat := n + n

/-- A call of a helper: its transcription calls the helper's transcription. -/
@[leanto] def quadruple (n : Nat) : Nat := double (double n)

/-- A function value: an application of a parameter, and a lambda. -/
@[leanto] def applyTwice (f : Nat → Nat) (n : Nat) : Nat := f (f n)

@[leanto] def addOne (n : Nat) : Nat := applyTwice (fun k => k + 1) n

end Fixtures.ValidateForms
