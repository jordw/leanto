import Leanto
/-! Deep data and deep recursion. -/
namespace Probe.Deep

@[leanto] inductive Chain where
  | nil
  | link (n : Nat) (rest : Chain)
  deriving BEq

/-- Built by a tail-recursive loop: no deep recursion in Lean. -/
@[leanto] def build (n : Nat) (acc : Chain) : Chain :=
  match n with
  | 0 => acc
  | k + 1 => build k (.link k acc)

/-- Tail-recursive walk. -/
@[leanto] def len (c : Chain) (acc : Nat) : Nat :=
  match c with
  | .nil => acc
  | .link _ r => len r (acc + 1)

@[leanto] def chainLen (n : Nat) : Nat := len (build n .nil) 0

/-- A tree recursion of depth n (two calls on a path). -/
@[leanto] inductive T where
  | leaf
  | node (l : T) (v : Nat) (r : T)

@[leanto] def leftSpine (n : Nat) (acc : T) : T :=
  match n with
  | 0 => acc
  | k + 1 => leftSpine k (.node acc k .leaf)

@[leanto] def size : T → Nat
  | .leaf => 0
  | .node l _ r => size l + 1 + size r

@[leanto] def spineSize (n : Nat) : Nat := size (leftSpine n .leaf)

/-- Non-tail recursion on Nat: one call per step (made a loop by Unrecurse). -/
@[leanto] def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

mutual
@[leanto] def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
@[leanto] def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

@[leanto] def chainCase : List String := [toString (chainLen 1000000)]
@[leanto] def sumCase : List String := [toString (sumTo 1000000)]
@[leanto] def spineCase : List String := [toString (spineSize 100000)]
@[leanto] def evenCase : List String := [toString (isEven 1000000)]
/-- Shallow enough for an 8 MiB main-thread stack? -/
@[leanto] def chainSmall : List String := [toString (chainLen 100000)]
@[leanto] def evenSmall : List String := [toString (isEven 100000)]

/-- Builds a long chain and drops it without walking it. -/
@[leanto] def chainFirst (n : Nat) : Nat :=
  match build n .nil with
  | .nil => 0
  | .link k _ => k
@[leanto] def dropCase : List String := [toString (chainFirst 1000000)]

@[leanto] def chainEq (n : Nat) : Bool := build n .nil == build n .nil
@[leanto] def eqCase : List String := [toString (chainEq 100000)]

end Probe.Deep
