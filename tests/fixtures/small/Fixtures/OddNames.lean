import Leanto
/-! Names that Lean allows in `«»`, of fields, functions and parameters, where there are lists, so that the types have twins for the
host. (Of a type's or a constructor's name more is asked: tests/genout/odd-names.sh.) -/
namespace Small.Fixtures.OddNames

structure Order where
  «class» : Nat
  «x y» : List Nat
  «1st» : List Nat
  «π two» : Nat
  ok? : Nat
  a' : List Nat
  set! : Nat
  «a b» : Nat
  a_b : Nat

inductive Act where
  | pay («the parts» : List Nat) («static» : Nat)
  | stop

@[leanto] def total (o : Order) : Nat :=
  o.«class» + o.«x y».foldl (· + ·) 0 + 2 * o.«1st».foldl (· + ·) 0 + o.«π two» + o.ok? + o.a'.length + o.set! +
    3 * o.«a b» + 5 * o.a_b

@[leanto] def bump (o : Order) : Order := { o with «class» := o.«class» + 1, «x y» := o.«class» :: o.«x y» }

@[leanto] def size : Act → Nat
  | .pay ps s => ps.foldl (· + ·) s
  | .stop => 0

@[leanto] def «sum up» («the list» : List Nat) : Nat := «the list».foldl (· + ·) 0

@[leanto] def report (n : Nat) : String :=
  let o : Order := ⟨n, [n, 2], [3], 4, 5, [n], 6, 7, n⟩
  s!"{total o} {total (bump o)} {size (.pay [n, 1] 2)} {size .stop} {«sum up» (bump o).«x y»}"

end Small.Fixtures.OddNames
