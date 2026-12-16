import Leanto

/-! Translation validation of a library function whose proof parameters the
IR erases: `==` on arrays is `Array.isEqv`, which calls `Array.isEqvAux xs ys
hsz p i h`. The transcription binds `hsz` and `h` by name and gives them at
each call by `(by first | assumption | omega)`. `tests/validate/Mutant.lean`
checks that it is proved, and that a wrong transcription of `Array.isEqvAux`
is not. Not in the `Fixtures` root: a module of its own. -/

namespace Fixtures.ValidateErased

/-- Two arrays equal element by element. -/
@[leanto] def same (a b : Array Nat) : Bool := a == b

end Fixtures.ValidateErased
