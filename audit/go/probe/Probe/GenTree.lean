import Leanto
/-! Generic functions over a generic inductive (a sealed interface in Go). -/
namespace Probe.GenTree

@[leanto] inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (v : α) (r : Tree α)

def Tree.insert : Tree Nat → Nat → Tree Nat
  | .leaf, x => .node .leaf x .leaf
  | .node l v r, x => if x < v then .node (l.insert x) v r else if v < x then .node l v (r.insert x) else .node l v r
def Tree.toList {α : Type} : Tree α → List α
  | .leaf => []
  | .node l v r => l.toList ++ [v] ++ r.toList
@[leanto] def sortT (xs : List Nat) : List Nat := (xs.foldl Tree.insert .leaf).toList


#eval sortT [3, 1, 2]
end Probe.GenTree
