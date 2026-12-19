import Leanto
/-! Beta, internal: helpers its public operations use but do not publish. -/
namespace App.Beta

/-- The sum of a list of votes, from a starting value. -/
def sumVotesFrom (start : Nat) (votes : List Nat) : Nat :=
  votes.foldl (fun acc v => acc + v) start

/-- The sum of a list of votes. -/
def sumVotes (votes : List Nat) : Nat :=
  sumVotesFrom 0 votes

end App.Beta
