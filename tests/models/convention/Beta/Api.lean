import Beta.Types
import Beta.Internal
/-! Beta's public API. -/
namespace App.Beta

/-- The total of a ballot's votes. -/
@[leanto] def total (b : Ballot) : Nat :=
  sumVotes b.votes

/-- The same ballot, for the same choice. -/
@[leanto] def bumped (b : Ballot) : Ballot :=
  { b with choice := b.choice }

/-- The constant every Beta ballot is filed under. -/
@[leanto] def answer : Nat := 42

end App.Beta
