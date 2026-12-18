import Alpha.Api
import Beta.Spec
/-! Alpha's specs, including one about Beta's `total` (proved in
Beta.Proof, with Beta's own) and one using Beta.Spec's statement. -/
namespace App.Alpha.Spec

/-- Alpha's score is at least Beta's total (Beta.Spec.total_ge applies). -/
def score_ge : Prop :=
  ∀ b : App.Beta.Ballot, App.Beta.total b ≤ App.Alpha.score b

/-- A tallied ballot's total is the sum of its votes. -/
def tally_total : Prop :=
  ∀ (choice : String) (votes : List Nat),
    App.Beta.total (App.Alpha.tally choice votes) =
      votes.foldl (fun acc v => acc + v) 0

/-- Beta's total covers each vote (jointly proved in Beta.Proof). -/
def beta_total_ge : Prop :=
  ∀ (b : App.Beta.Ballot) (n : Nat), n ∈ b.votes → n ≤ App.Beta.total b

end App.Alpha.Spec
