import Beta.Api
/-! Alpha's public API: uses Beta's. -/
namespace App.Alpha

/-- Beta's total, plus the number of votes again. -/
@[leanto] def score (b : App.Beta.Ballot) : Nat :=
  App.Beta.total b + b.votes.length

/-- A ballot for a choice, with these votes. -/
@[leanto] def tally (choice : String) (votes : List Nat) : App.Beta.Ballot :=
  ⟨choice, votes⟩

end App.Alpha
