import Leanto
/-! A function that calls itself from inside a loop: refused, saying why. ForRecursion.lean's `thrice` is what to write. -/
namespace Small.Fixtures.RefusedLoopRecursion

@[leanto] def inFor : Nat → Nat
  | 0 => 1
  | n + 1 => Id.run do
    let mut t := 0
    for _ in [0:3] do t := t + inFor n
    return t

@[leanto] def inFold : Nat → Nat
  | 0 => 1
  | n + 1 => [1, 2, 3].foldl (fun t x => t + x * inFold n) 0

end Small.Fixtures.RefusedLoopRecursion
