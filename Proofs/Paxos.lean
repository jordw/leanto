import Specs.Paxos

/-!
# Proof: Paxos agreement

`agreement : Spec.agreement`, by an inductive invariant `Inv` over the model in
`Specs/Paxos.lean`. The packets sent so far are the history: a vote is an
`accepted` packet, a proposal an `accept` packet. The safety core is the one
from Ivy's Paxos proof: if `(b', v')` is proposed, then for any lower ballot
`b` and other value `v`, every quorum has a member that has promised past `b`
without voting `v` at `b`, so `(b, v)` can never gather a quorum.
-/

namespace Examples.Paxos.Proof
open Examples.Paxos Examples.Paxos.Spec

/-! ## Ballots -/

def BLt (a b : Ballot) : Prop := a.round < b.round ∨ (a.round = b.round ∧ a.node < b.node)
def BLe (a b : Ballot) : Prop := a = b ∨ BLt a b

theorem ballot_ext {a b : Ballot} : a = b ↔ a.round = b.round ∧ a.node = b.node := by
  cases a; cases b; simp

theorem beq_iff {a b : Ballot} : (a == b) = true ↔ a = b := by
  cases a; cases b; simp [BEq.beq, instBEqBallot.beq]

theorem lt_iff {a b : Ballot} : a.lt b = true ↔ BLt a b := by
  simp [Ballot.lt, BLt]

theorem le_iff {a b : Ballot} : a.le b = true ↔ BLe a b := by
  simp [Ballot.le, BLe, beq_iff, lt_iff]

/-- Ballot order is linear arithmetic once unfolded (`NodeId` hides `Nat` from omega). -/
macro "bo" : tactic =>
  `(tactic| ((try simp only [BLt, BLe, ballot_ext, true_and, and_true] at *); (try dsimp only [NodeId] at *); omega))

/-! ## Facts about the packets sent so far -/

def Has (l : List Packet) (q : Packet → Prop) : Prop := ∃ p ∈ l, q p

theorem Has_append {l m : List Packet} {q} : Has (l ++ m) q ↔ Has l q ∨ Has m q := by
  simp [Has, or_and_right, exists_or]
theorem Has_mono {l m : List Packet} {q} (h : Has l q) : Has (l ++ m) q :=
  Has_append.2 (.inl h)
theorem Has_of_mem {l : List Packet} {q} {p} (h : p ∈ l) (hq : q p) : Has l q := ⟨p, h, hq⟩
theorem Has_broadcast {n : Node} {m q} : Has (broadcast n m) q ↔ ∃ d ∈ n.peers, q ⟨n.id, d, m⟩ := by
  simp only [Has, broadcast, List.mem_map]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, hq⟩; exact ⟨d, hd, hq⟩
  · rintro ⟨d, hd, hq⟩; exact ⟨_, ⟨d, hd, rfl⟩, hq⟩
theorem Has_reply {n : Node} {d m q} : Has (reply n d m) q ↔ q ⟨n.id, d, m⟩ := by
  simp [Has, reply]
theorem Has_append_none {l m : List Packet} {q} (h : ∀ p ∈ m, ¬ q p) :
    Has (l ++ m) q = Has l q := by
  apply propext; rw [Has_append]; constructor
  · rintro (h' | ⟨p, hp, hq⟩)
    · exact h'
    · exact absurd hq (h p hp)
  · exact .inl

/-- `(b, v)` was proposed: an `accept b v` packet was sent. -/
def Proposed (l : List Packet) (b : Ballot) (v : Value) : Prop := Has l fun p => p.msg = .accept b v
/-- `a` voted at `b`: it sent `accepted b`. -/
def Voted (l : List Packet) (a : NodeId) (b : Ballot) : Prop :=
  Has l fun p => p.src = a ∧ p.msg = .accepted b
def PromiseSent (l : List Packet) (a : NodeId) (b : Ballot) (acc : Option (Ballot × Value)) : Prop :=
  Has l fun p => p.src = a ∧ p.msg = .promise b acc
def DecidedSent (l : List Packet) (v : Value) : Prop := Has l fun p => p.msg = .decided v

def Quorum (P Q : List NodeId) : Prop := Q.Nodup ∧ (∀ a ∈ Q, a ∈ P) ∧ P.length / 2 + 1 ≤ Q.length

/-- A quorum voted at `b`, and `b` proposed `v`. -/
def Decided (P : List NodeId) (l : List Packet) (v : Value) : Prop :=
  ∃ b Q, Quorum P Q ∧ Proposed l b v ∧ ∀ a ∈ Q, Voted l a b

/-! ## Quorums intersect -/

theorem length_le_of_subset : ∀ {l m : List NodeId}, l.Nodup → (∀ a ∈ l, a ∈ m) → l.length ≤ m.length
  | [], _, _, _ => by simp
  | a :: l, m, hn, hs => by
    have ha : a ∈ m := hs a (by simp)
    have hn' := List.nodup_cons.1 hn
    have : l.length ≤ (m.erase a).length := by
      apply length_le_of_subset hn'.2
      intro x hx
      have hxa : x ≠ a := fun e => hn'.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).2 (hs x (by simp [hx]))
    rw [List.length_erase_of_mem ha] at this
    have : 0 < m.length := List.length_pos_of_mem ha
    simp; omega

theorem quorum_inter {P Q₁ Q₂ : List NodeId} (h₁ : Quorum P Q₁) (h₂ : Quorum P Q₂) :
    ∃ a ∈ Q₁, a ∈ Q₂ := by
  apply Classical.byContradiction
  intro hne
  have hd : (Q₁ ++ Q₂).Nodup := by
    rw [List.nodup_append]
    refine ⟨h₁.1, h₂.1, ?_⟩
    intro a ha b hb e
    exact hne ⟨a, ha, e ▸ hb⟩
  have := length_le_of_subset hd (by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact h₁.2.1 a ha
    · exact h₂.2.1 a ha)
  have := h₁.2.2; have := h₂.2.2
  simp at *; omega


/-! ## The invariant -/

/-- Each node's promise. -/
def pr (s : System) (a : NodeId) : Option Ballot := (s.nodes a).promised

/-- `a` has promised a ballot above `b`, so it can never vote at `b`. -/
def Left (pr : NodeId → Option Ballot) (a : NodeId) (b : Ballot) : Prop :=
  ∃ p, pr a = some p ∧ BLt b p

/-- No lower ballot can choose a value other than a proposed one. -/
def Safe (P : List NodeId) (pr : NodeId → Option Ballot) (l : List Packet) : Prop :=
  ∀ b' v', Proposed l b' v' → ∀ b v, BLt b b' → v ≠ v' → ∀ Q, Quorum P Q →
    ∃ a ∈ Q, Left pr a b ∧ ¬ (Voted l a b ∧ Proposed l b v)

/-- A promise reflects the acceptor's votes when it was sent. -/
def PromOk (P : List NodeId) (pr : NodeId → Option Ballot) (l : List Packet) (a : NodeId)
    (b' : Ballot) : Option (Ballot × Value) → Prop
  | none => a ∈ P ∧ (∃ p, pr a = some p ∧ BLe b' p) ∧ ∀ b, BLt b b' → ¬ Voted l a b
  | some (bm, vm) => a ∈ P ∧ (∃ p, pr a = some p ∧ BLe b' p) ∧
      BLt bm b' ∧ Voted l a bm ∧ Proposed l bm vm ∧ ∀ b, BLt bm b → BLt b b' → ¬ Voted l a b

/-- An acceptor's `accepted` is its highest vote, at or below its promise. -/
def AccOk (pr : NodeId → Option Ballot) (l : List Packet) (a : NodeId) :
    Option (Ballot × Value) → Prop
  | none => ∀ b, ¬ Voted l a b
  | some (bm, vm) => (∃ p, pr a = some p ∧ BLe bm p) ∧ Voted l a bm ∧ Proposed l bm vm ∧
      ∀ b, Voted l a b → BLe b bm

/-- A proposal at `b` is from `b.node`, and at its current ballot `b.node` has
moved past phase 1 with value `v`. -/
def PropOk (n : Node) (b : Ballot) (v : Value) : Prop :=
  b.round ≤ n.ballot.round ∧
    (b = n.ballot → n.phase ≠ .preparing ∧ ∀ w, n.phase = .accepting w → w = v)

structure Inv (P : List NodeId) (s : System) : Prop where
  node : ∀ i, (s.nodes i).id = i ∧ (s.nodes i).peers = P ∧ (s.nodes i).ballot.node = i
  dst : ∀ p ∈ s.sent, (∀ b, p.msg = .prepare b → p.dst ∈ P) ∧ (∀ b v, p.msg = .accept b v → p.dst ∈ P)
  voted : ∀ a b, Voted s.sent a b → a ∈ P ∧ ∃ v, Proposed s.sent b v
  uniq : ∀ b v w, Proposed s.sent b v → Proposed s.sent b w → v = w
  prop : ∀ b v, Proposed s.sent b v → PropOk (s.nodes b.node) b v
  acc : ∀ a, AccOk (pr s) s.sent a (s.nodes a).accepted
  prom : ∀ a b acc, PromiseSent s.sent a b acc → PromOk P (pr s) s.sent a b acc
  promises : ∀ i, ((s.nodes i).promises.map (·.1)).Nodup ∧
    ∀ x ∈ (s.nodes i).promises, PromiseSent s.sent x.1 (s.nodes i).ballot x.2
  acks : ∀ i, (s.nodes i).acks.Nodup ∧ ∀ a ∈ (s.nodes i).acks, Voted s.sent a (s.nodes i).ballot
  decided : ∀ v, DecidedSent s.sent v → Decided P s.sent v
  chosen : ∀ i v, (s.nodes i).chosen = some v → Decided P s.sent v
  safe : Safe P (pr s) s.sent

theorem AccOk_congr {pr l m a acc} (eV : Voted l = Voted m) (eP : Proposed l = Proposed m) :
    AccOk pr l a acc = AccOk pr m a acc := by
  rcases acc with _ | ⟨bm, vm⟩ <;> simp only [AccOk, eV, eP]

theorem PromOk_congr {P pr l m a b acc} (eV : Voted l = Voted m) (eP : Proposed l = Proposed m) :
    PromOk P pr l a b acc = PromOk P pr m a b acc := by
  rcases acc with _ | ⟨bm, vm⟩ <;> simp only [PromOk, eV, eP]

theorem Safe_congr {P pr l m} (eV : Voted l = Voted m) (eP : Proposed l = Proposed m) :
    Safe P pr l = Safe P pr m := by
  simp only [Safe, eV, eP]

/-! ## One step at one node -/

def upd (s : System) (i : NodeId) (n : Node) (out : List Packet) : System :=
  { nodes := fun j => if j = i then n else s.nodes j, sent := s.sent ++ out }

theorem apply_eq (s : System) (i : NodeId) (e : Event) :
    s.apply i e = upd s i (step (s.nodes i) e).1 (step (s.nodes i) e).2 := rfl

@[simp] theorem upd_sent {s i n out} : (upd s i n out).sent = s.sent ++ out := rfl
@[simp] theorem upd_nodes {s i n out j} :
    (upd s i n out).nodes j = if j = i then n else s.nodes j := rfl

theorem pr_upd {s : System} {i n out} (h : n.promised = (s.nodes i).promised) :
    pr (upd s i n out) = pr s := by
  funext j; simp only [pr, upd_nodes]; split <;> simp_all

/-- Steps that send only `prepare` and `nack` packets and leave the acceptor alone. -/
theorem frame {P s} (h : Inv P s) {i : NodeId} {n' : Node} {out : List Packet}
    (hout : ∀ p ∈ out, (∃ b, p.msg = .prepare b ∧ p.dst ∈ P) ∨ ∃ b q, p.msg = .nack b q)
    (hid : n'.id = i) (hpeers : n'.peers = P) (hbn : n'.ballot.node = i)
    (hpr : n'.promised = (s.nodes i).promised) (hac : n'.accepted = (s.nodes i).accepted)
    (hprop : ∀ b v, Proposed s.sent b v → b.node = i → PropOk n' b v)
    (hps : (n'.promises.map (·.1)).Nodup ∧ ∀ x ∈ n'.promises, PromiseSent s.sent x.1 n'.ballot x.2)
    (hacks : n'.acks.Nodup ∧ ∀ a ∈ n'.acks, Voted s.sent a n'.ballot)
    (hch : ∀ v, n'.chosen = some v → Decided P s.sent v) :
    Inv P (upd s i n' out) := by
  have none_of : ∀ (q : Packet → Prop), (∀ p, q p → (∀ b, p.msg ≠ .prepare b) ∧ ∀ b c, p.msg ≠ .nack b c) →
      ∀ p ∈ out, ¬ q p := by
    intro q hq p hp hqp
    rcases hout p hp with ⟨b, hb, _⟩ | ⟨b, c, hb⟩
    · exact (hq p hqp).1 b hb
    · exact (hq p hqp).2 b c hb
  have eP : Proposed (s.sent ++ out) = Proposed s.sent := by
    funext b v; exact Has_append_none (none_of _ (by intro p hp; simp [hp]))
  have eV : Voted (s.sent ++ out) = Voted s.sent := by
    funext a b; exact Has_append_none (none_of _ (by intro p hp; simp [hp.2]))
  have eS : PromiseSent (s.sent ++ out) = PromiseSent s.sent := by
    funext a b c; exact Has_append_none (none_of _ (by intro p hp; simp [hp.2]))
  have eDS : DecidedSent (s.sent ++ out) = DecidedSent s.sent := by
    funext v; exact Has_append_none (none_of _ (by intro p hp; simp [hp]))
  have eD : Decided P (s.sent ++ out) = Decided P s.sent := by
    funext v; simp only [Decided, eP, eV]
  have hP := pr_upd (out := out) hpr
  have eA := fun a acc => AccOk_congr (pr := pr s) (a := a) (acc := acc) eV eP
  have eO := fun a b acc => PromOk_congr (P := P) (pr := pr s) (a := a) (b := b) (acc := acc) eV eP
  have eF := Safe_congr (P := P) (pr := pr s) eV eP
  constructor <;> (try simp only [upd_sent, eP, eV, eS, eDS, eD, hP, eA, eO, eF])
  · intro j; by_cases hj : j = i
    · simp [hj, hid, hpeers, hbn]
    · simpa [hj] using h.node j
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h.dst p hp
    · rcases hout p hp with ⟨b, hb, hd⟩ | ⟨b, c, hb⟩
      · simp [hb, hd]
      · simp [hb]
  · exact h.voted
  · exact h.uniq
  · intro b v hb
    by_cases hj : b.node = i
    · simpa [hj] using hprop b v hb hj
    · simpa [hj] using h.prop b v hb
  · intro a; by_cases hj : a = i
    · simpa [hj, hac] using h.acc i
    · simpa [hj] using h.acc a
  · exact h.prom
  · intro j; by_cases hj : j = i
    · simpa [hj] using hps
    · simpa [hj] using h.promises j
  · intro j; by_cases hj : j = i
    · simpa [hj] using hacks
    · simpa [hj] using h.acks j
  · exact h.decided
  · intro j v; by_cases hj : j = i
    · simpa [hj] using hch v
    · simpa [hj] using h.chosen j v
  · exact h.safe


/-! ## `pickValue` picks the highest accepted ballot -/

def pickF (best : Option (Ballot × Value)) (x : NodeId × Option (Ballot × Value)) :
    Option (Ballot × Value) :=
  match best, x.2 with
  | none, a => a
  | some b, some a => if b.1.lt a.1 then some a else some b
  | some b, none => some b

theorem pickValue_eq (own : Value) (L) :
    pickValue own L = (match L.foldl pickF none with | some (_, v) => v | none => own) := by
  unfold pickValue; rfl

theorem pickF_none {best x} : pickF best x = none → best = none ∧ x.2 = none := by
  unfold pickF; rcases best with _ | b <;> rcases x with ⟨_, _ | a⟩ <;> simp
  split <;> simp

theorem pickF_some {best x d} (hd : pickF best x = some d) :
    (best = some d ∨ x.2 = some d) ∧ (∀ c, best = some c → BLe c.1 d.1) ∧
      ∀ c, x.2 = some c → BLe c.1 d.1 := by
  unfold pickF at hd
  rcases best with _ | b <;> rcases x with ⟨_, _ | a⟩ <;> simp at hd ⊢
  · subst hd; simp [BLe]
  · subst hd; simp [BLe]
  · split at hd <;> rename_i hl <;> simp at hd <;> subst hd
    · rw [lt_iff] at hl; simp [BLe, hl]
    · rw [lt_iff] at hl; simp only [BLe, true_or]
      bo

theorem fold_spec : ∀ (L : List (NodeId × Option (Ballot × Value))) (init),
    (L.foldl pickF init = none → init = none ∧ ∀ y ∈ L, y.2 = none) ∧
    ∀ x, L.foldl pickF init = some x → (init = some x ∨ ∃ y ∈ L, y.2 = some x) ∧
      (∀ c, init = some c → BLe c.1 x.1) ∧ ∀ y ∈ L, ∀ c, y.2 = some c → BLe c.1 x.1
  | [], init => by
    refine ⟨fun h => by simp_all, fun x hx => ?_⟩
    simp only [List.foldl_nil] at hx; subst hx; simp [BLe]
  | y :: L, init => by
    obtain ⟨ih1, ih2⟩ := fold_spec L (pickF init y)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    constructor
    · intro hn
      obtain ⟨h1, h2⟩ := ih1 hn
      exact ⟨(pickF_none h1).1, (pickF_none h1).2, h2⟩
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := ih2 x hx
      have tr : ∀ a b c : Ballot, BLe a b → BLe b c → BLe a c := by intro a b c h1 h2; bo
      refine ⟨?_, ?_, ?_, h3⟩
      · rcases h1 with h1 | h1
        · rcases (pickF_some h1).1 with h | h
          · exact .inl h
          · exact .inr (.inl h)
        · exact .inr (.inr h1)
      · intro c hc
        cases hp : pickF init y with
        | none => simp [(pickF_none hp).1] at hc
        | some d => exact tr _ _ _ ((pickF_some hp).2.1 c hc) (h2 d hp)
      · intro c hc
        cases hp : pickF init y with
        | none => simp [(pickF_none hp).2] at hc
        | some d => exact tr _ _ _ ((pickF_some hp).2.2 c hc) (h2 d hp)

theorem pickValue_max {own : Value} {L : List (NodeId × Option (Ballot × Value))} {y c}
    (hy : y ∈ L) (hc : y.2 = some c) :
    ∃ x ∈ L, ∃ bx, x.2 = some (bx, pickValue own L) ∧
      ∀ y ∈ L, ∀ c, y.2 = some c → BLe c.1 bx := by
  obtain ⟨h1, h2⟩ := fold_spec L none
  rw [pickValue_eq]
  cases hf : L.foldl pickF none with
  | none => simp [(h1 hf).2 y hy] at hc
  | some r =>
    obtain ⟨h3, -, h4⟩ := h2 r hf
    rcases h3 with h3 | ⟨x, hx, hx2⟩
    · simp at h3
    · refine ⟨x, hx, r.1, ?_, h4⟩
      rw [hx2]


/-! ## Steps that change nothing an acceptor or another proposer sees -/

theorem mem_broadcast {n : Node} {m p} : p ∈ broadcast n m ↔ p.src = n.id ∧ p.dst ∈ n.peers ∧ p.msg = m := by
  simp only [broadcast, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨rfl, hd, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨p.dst, h2, by cases p; simp_all⟩

theorem mem_reply {n : Node} {d m p} : p ∈ reply n d m ↔ p = ⟨n.id, d, m⟩ := by
  simp [reply]

theorem phase_beq {a b : Phase} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqPhase.beq]

theorem prop_same {P s} (h : Inv P s) {i} {n' : Node} (hb : n'.ballot = (s.nodes i).ballot)
    (hph : n'.phase = (s.nodes i).phase) : ∀ b v, Proposed s.sent b v → b.node = i → PropOk n' b v := by
  intro b v hp hj
  have := h.prop b v hp
  rw [hj] at this
  simpa [PropOk, hb, hph] using this

/-- A step that only touches proposer bookkeeping invisible to the invariant. -/
theorem inv_keep {P s} (h : Inv P s) {i : NodeId} {n' : Node} {out : List Packet}
    (hout : ∀ p ∈ out, ∃ b q, p.msg = .nack b q)
    (hid : n'.id = (s.nodes i).id) (hpe : n'.peers = (s.nodes i).peers)
    (hb : n'.ballot = (s.nodes i).ballot) (hpr : n'.promised = (s.nodes i).promised)
    (hac : n'.accepted = (s.nodes i).accepted) (hph : n'.phase = (s.nodes i).phase)
    (hps : n'.promises = (s.nodes i).promises) (hak : n'.acks = (s.nodes i).acks)
    (hch : n'.chosen = (s.nodes i).chosen) : Inv P (upd s i n' out) := by
  obtain ⟨hid', hpe', hbn'⟩ := h.node i
  refine frame h (fun p hp => .inr (hout p hp)) (hid.trans hid') (hpe.trans hpe') (hb ▸ hbn') hpr hac
    (prop_same h hb hph) ?_ ?_ ?_
  · rw [hps, hb]; exact h.promises i
  · rw [hak, hb]; exact h.acks i
  · rw [hch]; exact h.chosen i

theorem inv_noop {P s} (h : Inv P s) (i : NodeId) : Inv P (upd s i (s.nodes i) []) :=
  inv_keep h (by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem inv_startRound {P s} (h : Inv P s) (i : NodeId) (x : Option Value) :
    Inv P (upd s i (startRound { s.nodes i with proposal := x }).1
      (startRound { s.nodes i with proposal := x }).2) := by
  obtain ⟨hid, hpe, hbn⟩ := h.node i
  unfold startRound
  split
  · refine frame h ?_ (by simpa using hid) (by simpa using hpe) (by simp [hid]) rfl rfl ?_
      (by simp) (by simp) (fun v hv => h.chosen i v hv)
    · intro p hp
      rw [mem_broadcast] at hp
      exact .inl ⟨_, hp.2.2, by simpa [hpe] using hp.2.1⟩
    · intro b v hp hj
      have := h.prop b v hp
      rw [hj] at this
      simp only [PropOk] at this ⊢
      refine ⟨by omega, fun e => ?_⟩
      have := congrArg Ballot.round e
      simp at this; omega
  · exact inv_keep h (by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Examples.Paxos.Proof
