import Beta.Spec
import Alpha.Spec
/-! Beta's proofs, and one joint proof: `beta_total_ge` in Alpha.Spec is
about Beta's `total`, and is proved here. -/
namespace App.Beta

theorem sumVotesFrom_ge_start (start : Nat) (votes : List Nat) :
    start ≤ sumVotesFrom start votes := by
  induction votes generalizing start with
  | nil => simp [sumVotesFrom]
  | cons v rest ih =>
    simp only [sumVotesFrom, List.foldl_cons]
    have h := ih (start := start + v)
    simp only [sumVotesFrom] at h
    omega

theorem mem_le_sumVotesFrom (start n : Nat) (votes : List Nat) (hn : n ∈ votes) :
    start + n ≤ sumVotesFrom start votes := by
  induction votes generalizing start with
  | nil => simp at hn
  | cons v rest ih =>
    simp only [List.mem_cons] at hn
    simp only [sumVotesFrom, List.foldl_cons]
    rcases hn with rfl | hn
    · have h := sumVotesFrom_ge_start (start + n) rest
      simp only [sumVotesFrom] at h
      omega
    · have h := ih hn (start := start + v)
      simp only [sumVotesFrom] at h
      omega

theorem total_ge : Spec.total_ge := by
  intro b n hn
  have h := mem_le_sumVotesFrom 0 n b.votes hn
  simp only [total, sumVotes] at *
  omega

theorem bumped_votes : Spec.bumped_votes := by
  intro b
  simp [bumped]

theorem beta_total_ge : Alpha.Spec.beta_total_ge := by
  intro b n hn
  have h := mem_le_sumVotesFrom 0 n b.votes hn
  simp only [total, sumVotes] at *
  omega

end App.Beta
