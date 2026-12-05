import Leanto
/-! A recursive type is a tree of `Box`es in Rust: cloning it copies every
node, where Lean shares it (a reference count). Code that uses a subtree
twice clones it. Each function below is linear in Lean. -/
namespace Probe.BoxClone

@[leanto] inductive Chain where
  | nil
  | link (n : Nat) (rest : Chain)

@[leanto] def build (n : Nat) (acc : Chain) : Chain :=
  match n with
  | 0 => acc
  | k + 1 => build k (.link k acc)

@[leanto] def isNil : Chain → Bool
  | .nil => true
  | _ => false

/-- Reads `r` twice per step: an O(1) test, then the recursion. -/
@[leanto] def countLinks : Chain → Nat
  | .nil => 0
  | .link _ r => (if isNil r then 0 else 1) + countLinks r

/-- Keeps the chain and walks it: `(c, walk c)`. -/
@[leanto] def keepAndCount (c : Chain) : Chain × Nat := (c, countLinks c)

@[leanto] def run1 (n : Nat) : Nat := countLinks (build n .nil)
@[leanto] def run2 (n : Nat) : Nat := (keepAndCount (build n .nil)).2

end Probe.BoxClone
