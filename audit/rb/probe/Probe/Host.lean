import Leanto
namespace Probe.Host

@[leanto] inductive Level | low | mid | high
  deriving BEq, Repr
@[leanto] def levelRank : Level → Nat | .low => 1 | .mid => 2 | .high => 3
@[leanto] def isHigh (l : Level) : Bool := l == .high
@[leanto] def bump : Level → Level | .low => .mid | .mid => .high | .high => .high

@[leanto] inductive Shape | circle (r : Nat) | square (s : Nat)
@[leanto] def area : Shape → Nat | .circle r => 3 * r * r | .square s => s * s

@[leanto] structure St where
  log : Array Nat
  names : List String
  label : String

def table : Array Nat := #[1, 2, 3]
@[leanto] def getTable (_ : Unit) : Array Nat := table
@[leanto] def greeting (_ : Unit) : String := "hello"
@[leanto] def greet (n : String) : String := "hello " ++ n
@[leanto] def label (s : St) : String := s.label
@[leanto] def step (s : St) (x : Nat) : St := { s with log := s.log.push x }
@[leanto] def run (s : St) (n : Nat) : St := Id.run do
  let mut s := s
  for i in [0:n] do s := step s i
  return s
@[leanto] def both (s : St) : St × St := (s, run s 2)
@[leanto] def pushIn (xs : Array Nat) (n : Nat) : Array Nat := Id.run do
  let mut xs := xs
  for i in [0:n] do xs := xs.push i
  return xs
@[leanto] def appendStr (s : String) (n : Nat) : String := Id.run do
  let mut s := s
  for _ in [0:n] do s := s.push 'x'
  return s
@[leanto] def sumSub (x y : Nat) : Nat := x - y

end Probe.Host
