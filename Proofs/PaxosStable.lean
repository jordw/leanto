import Proofs.Paxos
import proposals.PaxosStable

/-!
# Proof: Paxos agreement is stable (proposals/PaxosStable.lean)

`stableAgreement : Spec.stableAgreement`, from the agreement proof's
invariant `Proof.Inv` (Proofs/Paxos.lean). A chosen value is `Decided`: a
quorum's votes and the proposal are packets in `sent`. `sent` only grows, so
the value stays `Decided` in every later state, and `decided_agree` makes any
two decided values equal there, in particular the later chosen one.
-/

namespace Examples.Paxos.Proof
open Examples.Paxos Examples.Paxos.Spec

/-- One transition only appends to `sent`. -/
theorem sent_step {s s' : System} (hs : Step s s') : ∃ out, s'.sent = s.sent ++ out := by
  cases hs <;> exact ⟨_, rfl⟩

/-- `Decided` survives new packets. -/
theorem Decided_mono {P : List NodeId} {l : List Packet} {v : Value} (out : List Packet)
    (h : Decided P l v) : Decided P (l ++ out) v := by
  obtain ⟨b, Q, hQ, hp, hv⟩ := h
  exact ⟨b, Q, hQ, Has_mono hp, fun a ha => Has_mono (hv a ha)⟩

/-- Along any execution, the invariant (with the same peers `P`) holds and
every value decided at the start stays decided. -/
theorem steps_keep {P s s'} (hs : Steps s s') (h : Inv P s) {v : Value}
    (hv : Decided P s.sent v) : Inv P s' ∧ Decided P s'.sent v := by
  induction hs with
  | refl => exact ⟨h, hv⟩
  | step hst _ ih =>
    obtain ⟨out, he⟩ := sent_step hst
    exact ih (inv_step h hst) (he ▸ Decided_mono out hv)

end Examples.Paxos.Proof

open Examples.Paxos.Proof in
theorem Examples.Paxos.stableAgreement : Examples.Paxos.Spec.stableAgreement := by
  intro s hs s' hss i j v w hv hw
  obtain ⟨P, h⟩ := inv_reachable hs
  obtain ⟨h', hv'⟩ := steps_keep hss h (h.chosen i v hv)
  exact decided_agree h' hv' (h'.chosen j w hw)
