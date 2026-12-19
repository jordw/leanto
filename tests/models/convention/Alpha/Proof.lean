import Alpha.Spec
import Beta.Proof
/-! Alpha's proofs; importing Beta.Proof brings Beta's proof of the joint
spec in Alpha.Spec. -/
namespace App.Alpha

theorem score_ge : Spec.score_ge := by
  intro b
  simp only [score]
  omega

theorem tally_total : Spec.tally_total := by
  intro choice votes
  have h : App.Beta.total (tally choice votes) = App.Beta.sumVotes votes := rfl
  rw [h]
  rfl

end App.Alpha
