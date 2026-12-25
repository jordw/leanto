import Leanto
/-! A type with the name that leanto has for `α × β`, whose fields are the other way round (tests/genout/own-names.sh). In a namespace it
is a type like any other (Fixtures.OwnPair.Pair). -/
structure Pair (α β : Type) where
  snd : β
  fst : α
@[leanto] def both (p : Pair Nat Nat) (q : Nat × Nat) : Nat := 100 * p.fst + q.1
@[leanto] def alone (p : Pair Nat Nat) : Nat := p.fst

namespace Fixtures.OwnPair
structure Pair (α β : Type) where
  snd : β
  fst : α
@[leanto] def inside (p : Pair Nat Nat) (q : Nat × Nat) : Nat := 100 * p.fst + q.1
@[leanto] def make (a b : Nat) : (Nat × Nat) × Pair Nat Nat := ((a, b), { fst := a, snd := b })
end Fixtures.OwnPair
