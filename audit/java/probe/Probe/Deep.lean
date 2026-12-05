import Leanto

/-! Recursion depth: what Lean runs at a given depth, and the generated Java. -/
namespace Probe.Deep

@[leanto] inductive T where
  | leaf
  | node (l : T) (k : Nat) (r : T)
  deriving BEq, Inhabited

/-- Insert into an unbalanced search tree (keys in order make a spine). -/
@[leanto] def T.insert : T → Nat → T
  | .leaf, k => .node .leaf k .leaf
  | .node l x r, k => if k < x then .node (l.insert k) x r else .node l x (r.insert k)

@[leanto] def T.size : T → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

/-- A spine of `n` nodes built by a loop (no recursion), and its size. -/
@[leanto] def spine (n : Nat) : T := Id.run do
  let mut t := T.leaf
  for i in [0:n] do
    t := .node .leaf (n - i) t
  return t

@[leanto] def spineSize (n : Nat) : Nat := (spine n).size

/-- Two spines compared with the derived `==`. -/
@[leanto] def spineEq (n : Nat) : Bool := spine n == spine n

mutual
@[leanto] def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
@[leanto] def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

/-- A Peano-style chain. -/
@[leanto] inductive Chain where
  | stop
  | link (next : Chain)

@[leanto] def chain (n : Nat) : Chain := Id.run do
  let mut c := Chain.stop
  for _ in [0:n] do
    c := .link c
  return c

@[leanto] def Chain.len : Chain → Nat
  | .stop => 0
  | .link c => c.len + 1

/-- Recursion into a list's elements' children (a rose tree's depth). -/
@[leanto] inductive Rose where
  | node (kids : List Rose)

@[leanto] def roseChain (n : Nat) : Rose := Id.run do
  let mut r := Rose.node []
  for _ in [0:n] do
    r := .node [r]
  return r

@[leanto] def Rose.depth : Rose → Nat
  | .node kids => kids.attach.foldl (fun m ⟨k, _⟩ => max m (k.depth + 1)) 0

#eval spineSize 10000
#eval spineSize 100000
#eval spineEq 100000
#eval isEven 100000
#eval (chain 100000).len
#eval (roseChain 100000).depth

end Probe.Deep
