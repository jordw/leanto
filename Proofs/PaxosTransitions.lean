import Proofs.Paxos
import proposals.PaxosTransitions

/-! # Proofs: the proposed Paxos transition specs (`proposals/PaxosTransitions.lean`)

Ballot order facts and `pickValue_max` come from `Proofs/Paxos.lean`. -/

namespace Examples.Paxos.ProofTrans
open Examples.Paxos Examples.Paxos.Spec Examples.Paxos.Proof

/-- What every handler's result relates to its input: promise only up, accepted within promise,
fresh ballots. -/
def PM (n m : Node) : Prop := ∀ p, n.promised = some p → ∃ p', m.promised = some p' ∧ BLe p p'
def AW (n m : Node) : Prop := AcceptedWithinPromise n → AcceptedWithinPromise m
def BF (n m : Node) : Prop := n.ballot.node = n.id →
  m.id = n.id ∧ m.ballot.node = n.id ∧ n.ballot.round ≤ m.ballot.round ∧
  (m.ballot ≠ n.ballot → n.ballot.round < m.ballot.round)

def All3 (n m : Node) : Prop := PM n m ∧ AW n m ∧ BF n m

theorem all3_same {n m : Node} (h1 : m.promised = n.promised) (h2 : m.accepted = n.accepted)
    (h3 : m.ballot = n.ballot) (h4 : m.id = n.id) : All3 n m := by
  refine ⟨fun p hp => ⟨p, by rw [h1]; exact hp, Or.inl rfl⟩, fun hw b v hb => ?_, fun hn => ?_⟩
  · rw [h2] at hb
    obtain ⟨p, hp, hle⟩ := hw b v hb
    exact ⟨p, by rw [h1]; exact hp, hle⟩
  · refine ⟨h4, by rw [h3]; exact hn, by rw [h3]; exact Nat.le_refl _, fun h => absurd h3 h⟩

theorem all3_refl (n : Node) : All3 n n := all3_same rfl rfl rfl rfl

theorem startRound_cases (n : Node) :
    startRound n = (n, []) ∨
    ∃ r, (startRound n).1 = { n with ballot := ⟨r, n.id⟩, phase := .preparing, promises := [], acks := [], maxRound := r } ∧
      r = max n.ballot.round n.maxRound + 1 ∧ (startRound n).2 = broadcast n (.prepare ⟨r, n.id⟩) := by
  unfold startRound
  split
  · right; exact ⟨_, rfl, rfl, rfl⟩
  · left; rfl

theorem all3_startRound (n : Node) : All3 n (startRound n).1 := by
  rcases startRound_cases n with h | ⟨r, h, hr, -⟩
  · rw [h]; exact all3_refl n
  · rw [h]
    refine ⟨fun p hp => ⟨p, hp, Or.inl rfl⟩, fun hw b v hb => hw b v hb, fun hn => ?_⟩
    refine ⟨rfl, rfl, ?_, fun _ => ?_⟩ <;> show _ ≤ r <;> omega

theorem chosen_startRound (n : Node) : (startRound n).1.chosen = n.chosen := by
  rcases startRound_cases n with h | ⟨r, h, hr, -⟩ <;> rw [h]

theorem onPrepare_cases (n : Node) (src : NodeId) (b : Ballot) :
    (onPrepare n src b = ({ n with promised := some b }, reply n src (.promise b n.accepted)) ∧
      (n.promised = none ∨ ∃ p, n.promised = some p ∧ BLt p b)) ∨
    (∃ p, onPrepare n src b = (n, reply n src (.nack b p))) := by
  unfold onPrepare
  rcases hv : n.promised with _ | p
  · simp only [hv]; first | (left; exact ⟨rfl, Or.inl rfl⟩) | (left; exact ⟨trivial, Or.inl trivial⟩) | simp
  · simp only [hv]
    split
    · rename_i hl; left; exact ⟨rfl, Or.inr ⟨p, rfl, (lt_iff).1 hl⟩⟩
    · right; exact ⟨p, rfl⟩

theorem all3_onPrepare (n : Node) (src : NodeId) (b : Ballot) : All3 n (onPrepare n src b).1 := by
  rcases onPrepare_cases n src b with ⟨h, hc⟩ | ⟨p, h⟩ <;> rw [h]
  · refine ⟨fun p' hp' => ⟨b, rfl, ?_⟩, fun hw a v ha => ⟨b, rfl, ?_⟩, fun hn => ⟨rfl, hn, Nat.le_refl _, fun h => absurd rfl h⟩⟩
    · rcases hc with hc | ⟨p, hp, hl⟩
      · rw [hc] at hp'; cases hp'
      · rw [hp] at hp'; cases hp'; exact Or.inr hl
    · obtain ⟨p'', hp'', hle⟩ := hw a v ha
      rcases hc with hc | ⟨p, hp, hl⟩
      · rw [hc] at hp''; cases hp''
      · rw [hp] at hp''; cases hp''
        rcases hle with rfl | h
        · exact Or.inr hl
        · exact Or.inr (show BLt _ _ by have h' : BLt _ _ := h; bo)
  · exact all3_refl n

theorem onAccept_cases (n : Node) (src : NodeId) (b : Ballot) (v : Value) :
    (onAccept n src b v = ({ n with promised := some b, accepted := some (b, v) }, reply n src (.accepted b)) ∧
      (n.promised = none ∨ ∃ p, n.promised = some p ∧ BLe p b)) ∨
    (onAccept n src b v).1 = n := by
  unfold onAccept
  dsimp only
  rcases hv : n.promised with _ | p
  · simp only [hv]; first | (left; exact ⟨rfl, Or.inl rfl⟩) | (left; exact ⟨trivial, Or.inl trivial⟩) | simp
  · simp only [hv]
    split
    · rename_i hl; left; exact ⟨rfl, Or.inr ⟨p, rfl, (le_iff).1 hl⟩⟩
    · right; rfl

theorem all3_onAccept (n : Node) (src : NodeId) (b : Ballot) (v : Value) : All3 n (onAccept n src b v).1 := by
  rcases onAccept_cases n src b v with ⟨h, hc⟩ | h
  · rw [h]
    refine ⟨fun p hp => ⟨b, rfl, ?_⟩, fun hw a w ha => ⟨b, rfl, ?_⟩, fun hn => ⟨rfl, hn, Nat.le_refl _, fun h => absurd rfl h⟩⟩
    · rcases hc with hc | ⟨p', hp', hl⟩
      · rw [hc] at hp; cases hp
      · rw [hp'] at hp; cases hp; exact hl
    · have : (b, v) = (a, w) := Option.some.inj ha
      cases this; exact Or.inl rfl
  · rw [h]; exact all3_refl n

theorem all3_onPromise (n : Node) (src : NodeId) (b : Ballot) (acc : Option (Ballot × Value)) :
    All3 n (onPromise n src b acc).1 := by
  unfold onPromise
  split
  · exact all3_refl n
  · dsimp only
    split <;> exact all3_same rfl rfl rfl rfl

theorem all3_onAccepted (n : Node) (src : NodeId) (b : Ballot) : All3 n (onAccepted n src b).1 := by
  unfold onAccepted
  split
  · split
    · exact all3_refl n
    · dsimp only
      split <;> exact all3_same rfl rfl rfl rfl
  · exact all3_refl n

theorem all3_step (n : Node) (e : Event) : All3 n (step n e).1 := by
  cases e with
  | propose v =>
    simp only [step]
    split
    · exact all3_refl n
    · have := all3_startRound { n with proposal := some v }
      exact ⟨fun p hp => this.1 p hp, this.2.1, this.2.2⟩
  | timeout =>
    simp only [step]
    split
    · exact all3_startRound n
    · exact all3_startRound n
    · exact all3_refl n
  | recv p =>
    obtain ⟨src, dst, msg⟩ := p
    simp only [step]
    cases msg with
    | prepare b => exact all3_onPrepare n src b
    | promise b acc => exact all3_onPromise n src b acc
    | nack b q => exact all3_same (by simp [onNack]; split <;> rfl) (by simp [onNack]; split <;> rfl) (by simp [onNack]; split <;> rfl) (by simp [onNack]; split <;> rfl)
    | accept b v => exact all3_onAccept n src b v
    | accepted b => exact all3_onAccepted n src b
    | decided v => exact all3_same rfl rfl rfl rfl

/-- No packet of `r` is a promise. -/
def NoPromise (r : Node × List Packet) : Prop := ∀ q ∈ r.2, ∀ b acc, q.msg ≠ .promise b acc

theorem np_startRound (n : Node) : NoPromise (startRound n) := by
  rcases startRound_cases n with h | ⟨r, -, -, h⟩
  · rw [h]; intro q hq; simp at hq
  · intro q hq b acc; rw [h, mem_broadcast] at hq; rw [hq.2.2]; simp

theorem np_onPromise (n : Node) (src : NodeId) (b : Ballot) (acc : Option (Ballot × Value)) :
    NoPromise (onPromise n src b acc) := by
  unfold onPromise
  split
  · intro q hq; simp at hq
  · dsimp only
    split
    · intro q hq; simp at hq
    · intro q hq b' acc'; rw [mem_broadcast] at hq; rw [hq.2.2]; simp

theorem np_onAccept (n : Node) (src : NodeId) (b : Ballot) (v : Value) : NoPromise (onAccept n src b v) := by
  unfold onAccept
  dsimp only
  split <;> (try split) <;> (try split) <;>
  · intro q hq b' acc'
    simp [reply] at hq
    first | (subst hq; simp) | skip

theorem np_onAccepted (n : Node) (src : NodeId) (b : Ballot) : NoPromise (onAccepted n src b) := by
  unfold onAccepted
  split
  · split
    · intro q hq; simp at hq
    · dsimp only
      split
      · intro q hq; simp at hq
      · intro q hq b' acc'; rw [mem_broadcast] at hq; rw [hq.2.2]; simp
  · intro q hq; simp at hq

theorem _root_.Examples.Paxos.promiseMonotone : Spec.promiseMonotone := fun n e p hp => (all3_step n e).1 p hp

theorem _root_.Examples.Paxos.acceptRespectsPromise : Spec.acceptRespectsPromise :=
  ⟨fun id peers b v h => by simp [Node.init] at h, fun n e => (all3_step n e).2.1⟩

theorem _root_.Examples.Paxos.ballotsFresh : Spec.ballotsFresh := fun n e => (all3_step n e).2.2

theorem _root_.Examples.Paxos.promiseBinds : Spec.promiseBinds := by
  intro n e q b acc hq hm
  cases e with
  | propose v =>
    simp only [step] at hq ⊢
    split at hq
    · simp at hq
    · exact absurd hm (np_startRound _ q hq b acc)
  | timeout =>
    simp only [step] at hq ⊢
    split at hq
    · exact absurd hm (np_startRound _ q hq b acc)
    · exact absurd hm (np_startRound _ q hq b acc)
    · simp at hq
  | recv p =>
    obtain ⟨src, dst, msg⟩ := p
    cases msg with
    | prepare b' =>
      simp only [step] at hq ⊢
      rcases onPrepare_cases n src b' with ⟨h, -⟩ | ⟨p', h⟩
      · rw [h] at hq ⊢
        rw [mem_reply] at hq; subst hq
        simp at hm; obtain ⟨rfl, rfl⟩ := hm; exact ⟨rfl, rfl⟩
      · rw [h] at hq; rw [mem_reply] at hq; subst hq; simp at hm
    | promise b' acc' => simp only [step] at hq; exact absurd hm (np_onPromise n src b' acc' q hq b acc)
    | nack b' p' => simp [step] at hq
    | accept b' v => simp only [step] at hq; exact absurd hm (np_onAccept n src b' v q hq b acc)
    | accepted b' => simp only [step] at hq; exact absurd hm (np_onAccepted n src b' q hq b acc)
    | decided v => simp [step] at hq

theorem _root_.Examples.Paxos.pickValueHighest : Spec.pickValueHighest := by
  intro own ps v h
  by_cases hex : ∃ y ∈ ps, ∃ c, y.2 = some c
  · obtain ⟨y, hy, c, hc⟩ := hex
    obtain ⟨x, hx, bx, hx2, hmax⟩ := pickValue_max (own := own) hy hc
    right
    rw [h] at hx2
    exact ⟨x, hx, bx, hx2, fun q hq b' w hqw => hmax q hq (b', w) hqw⟩
  · left
    have hnone : ∀ p ∈ ps, p.2 = none := by
      intro p hp
      cases hp2 : p.2 with
      | none => rfl
      | some c => exact absurd ⟨p, hp, c, hp2⟩ hex
    refine ⟨?_, hnone⟩
    rw [← h, pickValue_eq]
    obtain ⟨h1, h2⟩ := fold_spec ps none
    cases hf : ps.foldl pickF none with
    | none => rfl
    | some r =>
      obtain ⟨h3, -, -⟩ := h2 r hf
      rcases h3 with h3 | ⟨y, hy, hy2⟩
      · cases h3
      · rw [hnone y hy] at hy2; cases hy2

theorem chosen_onPrepare (n : Node) (src : NodeId) (b : Ballot) : (onPrepare n src b).1.chosen = n.chosen := by
  rcases onPrepare_cases n src b with ⟨h, -⟩ | ⟨p, h⟩ <;> rw [h]

theorem chosen_onAccept (n : Node) (src : NodeId) (b : Ballot) (v : Value) :
    (onAccept n src b v).1.chosen = n.chosen := by
  rcases onAccept_cases n src b v with ⟨h, -⟩ | h
  · rw [h]
  · rw [h]

theorem chosen_onPromise (n : Node) (src : NodeId) (b : Ballot) (acc : Option (Ballot × Value)) :
    (onPromise n src b acc).1.chosen = n.chosen := by
  unfold onPromise
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem _root_.Examples.Paxos.chosenFromQuorum : Spec.chosenFromQuorum := by
  intro n e v hn hc
  cases e with
  | propose v' =>
    exfalso
    simp only [step] at hc
    split at hc
    · rw [hn] at hc; cases hc
    · rw [chosen_startRound] at hc; simp [hn] at hc
  | timeout =>
    exfalso
    simp only [step] at hc
    split at hc
    · rw [chosen_startRound, hn] at hc; cases hc
    · rw [chosen_startRound, hn] at hc; cases hc
    · rw [hn] at hc; cases hc
  | recv p =>
    obtain ⟨src, dst, msg⟩ := p
    cases msg with
    | prepare b' =>
      exfalso; simp only [step] at hc; rw [chosen_onPrepare, hn] at hc; cases hc
    | promise b' acc' =>
      exfalso; simp only [step] at hc; rw [chosen_onPromise, hn] at hc; cases hc
    | nack b' p' =>
      exfalso; simp only [step, onNack] at hc; split at hc <;> (rw [hn] at hc; cases hc)
    | accept b' w =>
      exfalso; simp only [step] at hc; rw [chosen_onAccept, hn] at hc; cases hc
    | accepted b' =>
      simp only [step] at hc ⊢
      unfold onAccepted at hc ⊢
      split at hc
      · rename_i w hph
        split at hc
        · rw [hn] at hc; cases hc
        · rename_i hnc
          dsimp only at hc
          split at hc
          · rw [hn] at hc; cases hc
          · rename_i hq
            right
            have hv : w = v := by simp at hc; exact hc
            subst hv
            refine ⟨hph, ?_⟩
            rw [if_neg hnc]
            dsimp only
            rw [if_neg hq]
            exact Nat.le_of_not_lt hq
      · rw [hn] at hc; cases hc
    | decided v' =>
      left
      simp [step] at hc
      exact ⟨⟨src, dst, .decided v⟩, by simp [hc], rfl⟩

end Examples.Paxos.ProofTrans
