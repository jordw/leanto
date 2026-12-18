import Beta.Api
/-! Beta's specs. -/
namespace App.Beta.Spec

/-- A ballot's total covers each of its votes. -/
def total_ge : Prop :=
  ∀ (b : App.Beta.Ballot) (n : Nat), n ∈ b.votes → n ≤ App.Beta.total b

/-- `bumped` keeps the votes. -/
def bumped_votes : Prop :=
  ∀ b : App.Beta.Ballot, (App.Beta.bumped b).votes = b.votes

end App.Beta.Spec
