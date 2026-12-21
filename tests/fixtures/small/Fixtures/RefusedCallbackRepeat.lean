import Leanto
/-! The same host call twice on one path: Lean's compiler merges equal calls into one, so the host would be called
once by Lean and twice by the generated code. Refused, with the advice to bind the result with `let`.
Equal calls in different branches of one `if` are fine (`branches` is accepted). -/
namespace Small.Fixtures.RefusedCallbackRepeat

@[leanto] def nested (f : Nat → Nat) (h : Nat → Nat → Nat) (a b : Nat) : Nat := h (h (f a) (f b)) (f a)

@[leanto] def sumTwice (f : Nat → Nat) (a : Nat) : Nat := f a + f a

@[leanto] def branches (p : Nat → Bool) (f : Nat → Nat) (a : Nat) : Nat := if p a then f a + 1 else f a + 2

end Small.Fixtures.RefusedCallbackRepeat
