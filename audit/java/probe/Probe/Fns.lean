import Leanto

/-! Function values: arities past `Fn6`, partial application, curried results. -/
namespace Probe.Fns

@[leanto] def apply7 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Nat := f 1 2 3 4 5 6 7

/-- Partial application of a function value: `f 1 2` is a function of 5 arguments. -/
@[leanto] def partial7 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Nat :=
  let g := f 1 2
  g 3 4 5 6 7 + g 0 0 0 0 0

@[leanto] def add3 (a b c : Nat) : Nat := a + 10 * b + 100 * c

/-- A top-level function partially applied and passed to `map`. -/
@[leanto] def mapPartial (xs : List Nat) : List Nat := xs.map (add3 1 2)

/-- A function returning a function. -/
@[leanto] def adder (n : Nat) : Nat → Nat := fun m => n + m

@[leanto] def useAdder (xs : List Nat) : List Nat := xs.map (adder 5)

/-- A curried function value applied one argument at a time. -/
@[leanto] def curried (f : Nat → Nat → Nat) (xs : List Nat) : List Nat := xs.map (f 3)

/-- A function stored in a structure (no codec). -/
@[leanto] structure Op where
  name : String
  run : Nat → Nat → Nat

@[leanto] def runOp (o : Op) (a b : Nat) : Nat := o.run a b

@[leanto] def sum7 (a b c d e f g : Nat) : Nat := a + b + c + d + e + f + g

#eval apply7 sum7
#eval partial7 sum7
#eval mapPartial [1, 2]
#eval useAdder [1, 2]
#eval curried (· * 10 + ·) [1, 2]
#eval runOp ⟨"sub", (· - ·)⟩ 3 5

end Probe.Fns
