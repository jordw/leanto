import Leanto

/-! A shape the translation validation does not prove yet: a `foldl` whose
lambda destructures its pair argument and matches on two values at once
(Examples.Paxos.pickValue before trial-paxos-simpler moved that match into a
function of its own, `higher`). Lowering compiles the match into two nested
ones, and rewriting does not reach inside the lambda to relate them. Kept so
the gap stays measured: `leanto validate --verbose Fixtures.ShapeFoldMatch`.
Not in the `Fixtures` root: a module of its own. -/

namespace Fixtures.ShapeFoldMatch

@[leanto] structure Ballot where
  round : Nat
  node : Nat
  deriving BEq, Repr, Inhabited

def Ballot.lt (a b : Ballot) : Bool :=
  a.round < b.round || (a.round == b.round && a.node < b.node)

/-- Examples.Paxos.pickValue's old shape, verbatim. -/
@[leanto] def pickValue (own : String) (promises : List (Nat × Option (Ballot × String))) : String :=
  let best := promises.foldl (init := none) fun best (_, acc) =>
    match best, acc with
    | none, a => a
    | some b, some a => if b.1.lt a.1 then some a else some b
    | some b, none => some b
  match best with
  | some (_, v) => v
  | none => own

end Fixtures.ShapeFoldMatch
