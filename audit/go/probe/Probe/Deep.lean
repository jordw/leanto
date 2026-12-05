import Leanto
/-! Mutual recursion (not made a loop: docs/limitations.md) at depth n. -/
namespace Probe.Deep
mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end
@[leanto] def parity (n : Nat) : Bool := isEven n

-- tree recursion on a degenerate (list-shaped) tree
@[leanto] inductive T where
  | leaf
  | node (l : T) (r : T)
def T.size : T → Nat
  | .leaf => 1
  | .node l r => l.size + r.size + 1
def spine (n : Nat) : T := Id.run do
  let mut t := T.leaf
  for _ in [0:n] do
    t := .node t .leaf
  return t
@[leanto] def spineSize (n : Nat) : Nat := (spine n).size
end Probe.Deep
