import Leanto
/-! Recursion that stays on the host stack (two calls on a path, mutual
recursion, recursion through a nested inductive, derived `BEq`/`Ord` on a
deep value), at depths Lean runs without trouble. -/
namespace Probe.Deep

@[leanto] inductive Tree where
  | leaf
  | node (l : Tree) (k : Nat) (r : Tree)
  deriving BEq, Repr

/-- BST insert: one recursive call per path. -/
@[leanto] def Tree.insert (t : Tree) (x : Nat) : Tree :=
  match t with
  | .leaf => .node .leaf x .leaf
  | .node l k r => if x < k then .node (l.insert x) k r else .node l k (r.insert x)

/-- Two recursive calls on a path: the host's stack. -/
@[leanto] def Tree.height : Tree → Nat
  | .leaf => 0
  | .node l _ r => max l.height r.height + 1

@[leanto] def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + r.size + 1

/-- Keys inserted in increasing order: a degenerate (list-like) tree. -/
@[leanto] def sortedTree (n : Nat) : Tree :=
  (List.range n).foldl Tree.insert .leaf

mutual
@[leanto] def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
@[leanto] def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

/-- A singly linked list as a user inductive, with derived equality. -/
@[leanto] inductive Chain where
  | nil
  | cons (h : Nat) (t : Chain)
  deriving BEq

@[leanto] def chain (n : Nat) : Chain := Id.run do
  let mut c := Chain.nil
  for i in [0:n] do
    c := .cons i c
  return c

@[leanto] def chainEq (a b : Nat) : Bool := chain a == chain b

/-- Recursion through a nested inductive (a rose tree). -/
@[leanto] inductive Rose where
  | mk (v : Nat) (kids : List Rose)

@[leanto] def Rose.total : Rose → Nat
  | .mk v kids => v + (kids.attach.map fun ⟨k, _⟩ => k.total).sum

@[leanto] def spine (n : Nat) : Rose := Id.run do
  let mut r := Rose.mk 0 []
  for i in [0:n] do
    r := .mk (i + 1) [r]
  return r

/-- Ackermann-like: non-linear recursion. -/
@[leanto] def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- Recursion inside a lambda. -/
@[leanto] def depthVia : Nat → Nat
  | 0 => 0
  | k + 1 => ([k].attach.map fun ⟨j, _⟩ => depthVia j).sum + 1
decreasing_by simp_all

@[leanto] def report : String := Id.run do
  let mut out := ""
  for n in [100, 900, 1200, 3000] do
    let t := sortedTree n
    out := out ++ s!"sortedTree {n}: size {t.size} height {t.height}\n"
  for n in [500, 999, 1500, 5000] do
    out := out ++ s!"isEven {n} = {isEven n}\n"
  for n in [500, 1500, 5000] do
    out := out ++ s!"chainEq {n} {n} = {chainEq n n}\n"
  for n in [500, 1500, 5000] do
    out := out ++ s!"rose spine {n} total = {(spine n).total}\n"
  out := out ++ s!"fib 20 = {fib 20}\n"
  for n in [500, 1500] do
    out := out ++ s!"depthVia {n} = {depthVia n}\n"
  return out

#eval IO.print report

end Probe.Deep
