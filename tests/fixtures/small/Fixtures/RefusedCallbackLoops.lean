import Leanto
/-!
Calls of a function passed in that leanto refuses where Lean makes the function they are in: the body of a `for`, and a
function that makes a list by calling itself for the rest of it. CallbackLoopAdvice.lean has what the messages say to write.
-/
namespace Small.Fixtures.RefusedCallbackLoops

@[leanto] def forSum (f : Nat → Nat) (xs : List Nat) : Nat := Id.run do
  let mut t := 0
  for x in xs do t := t + f x
  return t

@[leanto] def mapped (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => let y := f x; y :: mapped f xs

end Small.Fixtures.RefusedCallbackLoops
