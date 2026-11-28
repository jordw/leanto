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

/-- Steps that send only `prepare`, `nack` and justified `decided` packets, and leave
the acceptor alone. -/
theorem frame {P s} (h : Inv P s) {i : NodeId} {n' : Node} {out : List Packet}
    (hout : ∀ p ∈ out, (∃ b, p.msg = .prepare b ∧ p.dst ∈ P) ∨ (∃ b q, p.msg = .nack b q) ∨
      ∃ v, p.msg = .decided v ∧ Decided P s.sent v)
    (hid : n'.id = i) (hpeers : n'.peers = P) (hbn : n'.ballot.node = i)
    (hpr : n'.promised = (s.nodes i).promised) (hac : n'.accepted = (s.nodes i).accepted)
    (hprop : ∀ b v, Proposed s.sent b v → b.node = i → PropOk n' b v)
    (hps : (n'.promises.map (·.1)).Nodup ∧ ∀ x ∈ n'.promises, PromiseSent s.sent x.1 n'.ballot x.2)
    (hacks : n'.acks.Nodup ∧ ∀ a ∈ n'.acks, Voted s.sent a n'.ballot)
    (hch : ∀ v, n'.chosen = some v → Decided P s.sent v) :
    Inv P (upd s i n' out) := by
  have none_of : ∀ (q : Packet → Prop), (∀ p, q p → (∀ b, p.msg ≠ .prepare b) ∧
      (∀ b c, p.msg ≠ .nack b c) ∧ ∀ v, p.msg ≠ .decided v) → ∀ p ∈ out, ¬ q p := by
    intro q hq p hp hqp
    rcases hout p hp with ⟨b, hb, _⟩ | ⟨b, c, hb⟩ | ⟨v, hb, _⟩
    · exact (hq p hqp).1 b hb
    · exact (hq p hqp).2.1 b c hb
    · exact (hq p hqp).2.2 v hb
  have eP : Proposed (s.sent ++ out) = Proposed s.sent := by
    funext b v; exact Has_append_none (none_of _ (by intro p hp; simp [hp]))
  have eV : Voted (s.sent ++ out) = Voted s.sent := by
    funext a b; exact Has_append_none (none_of _ (by intro p hp; simp [hp.2]))
  have eS : PromiseSent (s.sent ++ out) = PromiseSent s.sent := by
    funext a b c; exact Has_append_none (none_of _ (by intro p hp; simp [hp.2]))
  have eD : Decided P (s.sent ++ out) = Decided P s.sent := by
    funext v; simp only [Decided, eP, eV]
  have hP := pr_upd (out := out) hpr
  have eA := fun a acc => AccOk_congr (pr := pr s) (a := a) (acc := acc) eV eP
  have eO := fun a b acc => PromOk_congr (P := P) (pr := pr s) (a := a) (b := b) (acc := acc) eV eP
  have eF := Safe_congr (P := P) (pr := pr s) eV eP
  constructor <;> (try simp only [upd_sent, eP, eV, eS, eD, hP, eA, eO, eF])
  · intro j; by_cases hj : j = i
    · simp [hj, hid, hpeers, hbn]
    · simpa [hj] using h.node j
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h.dst p hp
    · rcases hout p hp with ⟨b, hb, hd⟩ | ⟨b, c, hb⟩ | ⟨v, hb, _⟩
      · simp [hb, hd]
      · simp [hb]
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
  · intro v hv
    rcases Has_append.1 hv with hv | ⟨p, hp, hpv⟩
    · exact h.decided v hv
    · rcases hout p hp with ⟨b, hb, _⟩ | ⟨b, c, hb⟩ | ⟨w, hb, hw⟩
      · simp [hb] at hpv
      · simp [hb] at hpv
      · rw [hb] at hpv; cases hpv; exact hw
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
  refine frame h (fun p hp => .inr (.inl (hout p hp))) (hid.trans hid') (hpe.trans hpe') (hb ▸ hbn') hpr hac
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


/-! ## Promises only grow -/

def PrMono (pr pr' : NodeId → Option Ballot) : Prop :=
  ∀ a q, pr a = some q → ∃ q', pr' a = some q' ∧ BLe q q'

theorem BLe_trans {a b c : Ballot} (h₁ : BLe a b) (h₂ : BLe b c) : BLe a c := by bo
theorem BLt_of_lt_le {a b c : Ballot} (h₁ : BLt a b) (h₂ : BLe b c) : BLt a c := by bo
theorem BLe_refl (a : Ballot) : BLe a a := .inl rfl

theorem Left_mono {pr pr'} (hm : PrMono pr pr') {a b} : Left pr a b → Left pr' a b := by
  rintro ⟨q, hq, hl⟩
  obtain ⟨q', hq', hle⟩ := hm a q hq
  exact ⟨q', hq', BLt_of_lt_le hl hle⟩

theorem PromOk_mono {P pr pr' l a b acc} (hm : PrMono pr pr') :
    PromOk P pr l a b acc → PromOk P pr' l a b acc := by
  have key : (∃ p, pr a = some p ∧ BLe b p) → ∃ p, pr' a = some p ∧ BLe b p := by
    rintro ⟨q, hq, hle⟩
    obtain ⟨q', hq', hle'⟩ := hm a q hq
    exact ⟨q', hq', BLe_trans hle hle'⟩
  rcases acc with _ | ⟨bm, vm⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, key h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, key h2, h3⟩

theorem AccOk_mono {pr pr' l a acc} (hm : PrMono pr pr') : AccOk pr l a acc → AccOk pr' l a acc := by
  rcases acc with _ | ⟨bm, vm⟩
  · exact id
  · rintro ⟨⟨q, hq, hle⟩, h2⟩
    obtain ⟨q', hq', hle'⟩ := hm a q hq
    exact ⟨⟨q', hq', BLe_trans hle hle'⟩, h2⟩

theorem Safe_mono {P pr pr' l} (hm : PrMono pr pr') : Safe P pr l → Safe P pr' l := by
  intro h b' v' hp b v hlt hne Q hQ
  obtain ⟨a, ha, hl, hn⟩ := h b' v' hp b v hlt hne Q hQ
  exact ⟨a, ha, Left_mono hm hl, hn⟩

theorem AccOk_monoP {pr l m a acc} (eV : Voted l = Voted m)
    (hP : ∀ c w, Proposed l c w → Proposed m c w) : AccOk pr l a acc → AccOk pr m a acc := by
  rcases acc with _ | ⟨bm, vm⟩ <;> simp only [AccOk, eV]
  · exact id
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, hP _ _ h3, h4⟩

theorem PromOk_monoP {P pr l m a b acc} (eV : Voted l = Voted m)
    (hP : ∀ c w, Proposed l c w → Proposed m c w) : PromOk P pr l a b acc → PromOk P pr m a b acc := by
  rcases acc with _ | ⟨bm, vm⟩ <;> simp only [PromOk, eV]
  · exact id
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, hP _ _ h5, h6⟩

theorem PromOk.mem {P pr l a b acc} (h : PromOk P pr l a b acc) : a ∈ P := by
  rcases acc with _ | ⟨bm, vm⟩ <;> exact h.1

theorem PromOk.prom {P pr l a b acc} (h : PromOk P pr l a b acc) : ∃ p, pr a = some p ∧ BLe b p := by
  rcases acc with _ | ⟨bm, vm⟩ <;> exact h.2.1

/-! ## The four steps that matter -/

/-- An acceptor promises `b`, reporting its last vote. -/
theorem inv_promise {P s} (h : Inv P s) {src dst : NodeId} {b : Ballot}
    (hp : (⟨src, dst, .prepare b⟩ : Packet) ∈ s.sent)
    (hok : ∀ q, (s.nodes dst).promised = some q → BLt q b) :
    Inv P (upd s dst { s.nodes dst with promised := some b }
      (reply (s.nodes dst) src (.promise b (s.nodes dst).accepted))) := by
  obtain ⟨hid, hpe, hbn⟩ := h.node dst
  have hdP : dst ∈ P := (h.dst _ hp).1 b rfl
  have hout : ∀ p ∈ reply (s.nodes dst) src (.promise b (s.nodes dst).accepted),
      p.src = dst ∧ p.msg = .promise b (s.nodes dst).accepted := by
    intro p hp; rw [mem_reply] at hp; subst hp; exact ⟨hid, rfl⟩
  have none_of : ∀ (q : Packet → Prop), (∀ p, q p → ∀ b c, p.msg ≠ .promise b c) →
      ∀ p ∈ reply (s.nodes dst) src (.promise b (s.nodes dst).accepted), ¬ q p :=
    fun q hq p hp hqp => hq p hqp _ _ (hout p hp).2
  have eP : Proposed (s.sent ++ reply (s.nodes dst) src (.promise b (s.nodes dst).accepted)) =
      Proposed s.sent := by
    funext b v; exact Has_append_none (none_of _ (by intro p hp; simp [hp]))
  have eV : Voted (s.sent ++ reply (s.nodes dst) src (.promise b (s.nodes dst).accepted)) =
      Voted s.sent := by
    funext a b; exact Has_append_none (none_of _ (by intro p hp; simp [hp.2]))
  have eDS : DecidedSent (s.sent ++ reply (s.nodes dst) src (.promise b (s.nodes dst).accepted)) =
      DecidedSent s.sent := by
    funext v; exact Has_append_none (none_of _ (by intro p hp; simp [hp]))
  have eD : Decided P (s.sent ++ reply (s.nodes dst) src (.promise b (s.nodes dst).accepted)) =
      Decided P s.sent := by
    funext v; simp only [Decided, eP, eV]
  have hm : PrMono (pr s) (pr (upd s dst { s.nodes dst with promised := some b }
      (reply (s.nodes dst) src (.promise b (s.nodes dst).accepted)))) := by
    intro a q hq
    by_cases ha : a = dst
    · subst ha; exact ⟨b, by simp [pr], .inr (hok q hq)⟩
    · exact ⟨q, by simpa [pr, ha] using hq, BLe_refl q⟩
  have eA := fun pr a acc => AccOk_congr (pr := pr) (a := a) (acc := acc) eV eP
  have eO := fun pr a b acc => PromOk_congr (P := P) (pr := pr) (a := a) (b := b) (acc := acc) eV eP
  have eF := fun pr => Safe_congr (P := P) (pr := pr) eV eP
  constructor <;> (try simp only [upd_sent, eP, eV, eDS, eD, eA, eO, eF])
  · intro j; by_cases hj : j = dst
    · subst hj; simpa using h.node j
    · simpa [hj] using h.node j
  · intro p hp'
    rcases List.mem_append.1 hp' with hp' | hp'
    · exact h.dst p hp'
    · simp [(hout p hp').2]
  · exact h.voted
  · exact h.uniq
  · intro c v hc
    by_cases hj : c.node = dst
    · simpa [hj] using prop_same h (n' := { s.nodes dst with promised := some b }) rfl rfl c v hc hj
    · simpa [hj] using h.prop c v hc
  · intro a; apply AccOk_mono hm
    by_cases hj : a = dst
    · subst hj; simpa using h.acc a
    · simpa [hj] using h.acc a
  · intro a b' acc hs
    rcases Has_append.1 hs with hs | ⟨p, hp', hpq⟩
    · exact PromOk_mono hm (h.prom a b' acc hs)
    · obtain ⟨h1, h2⟩ := hout p hp'
      rw [hpq.1] at h1; rw [hpq.2] at h2
      simp only [Msg.promise.injEq] at h2
      rw [h2.1, h2.2]; subst h1
      have hacc := h.acc a
      cases hc : (s.nodes a).accepted with
      | none =>
        rw [hc] at hacc
        exact ⟨hdP, ⟨b, by simp [pr], BLe_refl _⟩, fun c _ => hacc c⟩
      | some x =>
        rcases x with ⟨bm, vm⟩
        rw [hc] at hacc
        obtain ⟨⟨q, hq, hle⟩, hv, hpv, hall⟩ := hacc
        have hlt : BLt bm b := by
          have := hok q hq; bo
        refine ⟨hdP, ⟨b, by simp [pr], BLe_refl _⟩, hlt, hv, hpv, fun c hc₁ _ hc₃ => ?_⟩
        have := hall c hc₃; bo
  · intro j; by_cases hj : j = dst
    · subst hj
      rw [show (upd s j _ _).nodes j = _ from ite_eq_left rfl]
      exact ⟨(h.promises j).1, fun x hx => Has_mono ((h.promises j).2 x hx)⟩
    · rw [show (upd s dst _ _).nodes j = s.nodes j from ite_eq_right hj]
      exact ⟨(h.promises j).1, fun x hx => Has_mono ((h.promises j).2 x hx)⟩
  · intro j; by_cases hj : j = dst
    · subst hj; simpa using h.acks j
    · simpa [hj] using h.acks j
  · exact h.decided
  · intro j v; by_cases hj : j = dst
    · subst hj; simpa using h.chosen j v
    · simpa [hj] using h.chosen j v
  · exact Safe_mono hm h.safe

/-- An acceptor votes for `(b, v)`. -/
theorem inv_vote {P s} (h : Inv P s) {src dst : NodeId} {b : Ballot} {v : Value}
    (hp : (⟨src, dst, .accept b v⟩ : Packet) ∈ s.sent)
    (hok : ∀ q, (s.nodes dst).promised = some q → BLe q b) :
    Inv P (upd s dst { s.nodes dst with promised := some b, accepted := some (b, v) }
      (reply (s.nodes dst) src (.accepted b))) := by
  obtain ⟨hid, hpe, hbn⟩ := h.node dst
  have hdP : dst ∈ P := (h.dst _ hp).2 b v rfl
  have hpv : Proposed s.sent b v := Has_of_mem hp rfl
  -- names for the new state
  generalize hout : reply (s.nodes dst) src (.accepted b) = out
  have hmem : ∀ p ∈ out, p = ⟨dst, src, .accepted b⟩ := by
    intro p hp; rw [← hout, mem_reply] at hp; rw [hp, hid]
  have none_of : ∀ (q : Packet → Prop), (∀ p, q p → ∀ c, p.msg ≠ .accepted c) → ∀ p ∈ out, ¬ q p :=
    fun q hq p hp hqp => hq p hqp b (by rw [hmem p hp])
  have eP : Proposed (s.sent ++ out) = Proposed s.sent := by
    funext b v; exact Has_append_none (none_of _ (by intro p hp; simp [hp]))
  have eS : PromiseSent (s.sent ++ out) = PromiseSent s.sent := by
    funext a b c; exact Has_append_none (none_of _ (by intro p hp; simp [hp.2]))
  have eDS : DecidedSent (s.sent ++ out) = DecidedSent s.sent := by
    funext v; exact Has_append_none (none_of _ (by intro p hp; simp [hp]))
  have hV : ∀ a c, Voted (s.sent ++ out) a c ↔ Voted s.sent a c ∨ (a = dst ∧ c = b) := by
    intro a c
    simp only [Voted, Has_append]
    constructor
    · rintro (h' | ⟨p, hp, h1, h2⟩)
      · exact .inl h'
      · rw [hmem p hp] at h1 h2; simp at h2; exact .inr ⟨h1.symm, h2.symm⟩
    · rintro (h' | ⟨h1, h2⟩)
      · exact .inl h'
      · rw [h1, h2]; exact .inr ⟨⟨dst, src, .accepted b⟩, by rw [← hout, mem_reply, hid], rfl, rfl⟩
  have hVa : ∀ a, a ≠ dst → Voted (s.sent ++ out) a = Voted s.sent a := by
    intro a ha; funext c; apply propext; rw [hV]; simp [ha]
  have hVm : ∀ a c, Voted s.sent a c → Voted (s.sent ++ out) a c := fun a c h' => (hV a c).2 (.inl h')
  have hDm : ∀ w, Decided P s.sent w → Decided P (s.sent ++ out) w := by
    rintro w ⟨c, Q, hQ, hp, hvs⟩; exact ⟨c, Q, hQ, eP ▸ hp, fun a ha => hVm a c (hvs a ha)⟩
  -- the voter's promise only grows, to `b`
  have hm : PrMono (pr s) (pr (upd s dst { s.nodes dst with promised := some b, accepted := some (b, v) }
      out)) := by
    intro a q hq
    by_cases ha : a = dst
    · subst ha; exact ⟨b, by simp [pr], hok q hq⟩
    · exact ⟨q, by simpa [pr, ha] using hq, BLe_refl q⟩
  have hpr' : pr (upd s dst { s.nodes dst with promised := some b, accepted := some (b, v) } out) dst =
      some b := by simp [pr]
  -- every promise `dst` made is at or below `b`
  have hbelow : ∀ c q, (pr s dst = some q ∧ BLe c q) → ¬ BLt b c := by
    rintro c q ⟨hq, hle⟩ hlt; have := hok q hq; bo
  constructor <;> (try simp only [upd_sent, eP, eS, eDS])
  · intro j; by_cases hj : j = dst
    · subst hj; simpa using h.node j
    · simpa [hj] using h.node j
  · intro p hp'
    rcases List.mem_append.1 hp' with hp' | hp'
    · exact h.dst p hp'
    · simp [hmem p hp']
  · intro a c hv
    rcases (hV a c).1 hv with hv | ⟨rfl, rfl⟩
    · exact h.voted a c hv
    · exact ⟨hdP, v, by first | exact hpv | (rw [eP]; exact hpv)⟩
  · exact h.uniq
  · intro c w hc
    by_cases hj : c.node = dst
    · simpa [hj] using prop_same h (n' := { s.nodes dst with promised := some b, accepted := some (b, v) })
        rfl rfl c w hc hj
    · simpa [hj] using h.prop c w hc
  · intro a
    by_cases hj : a = dst
    · subst hj
      simp only [upd_nodes, ite_eq_left, AccOk]
      refine ⟨⟨b, hpr', BLe_refl b⟩, (hV a b).2 (.inr ⟨rfl, rfl⟩),
        by first | exact hpv | (rw [eP]; exact hpv), fun c hc => ?_⟩
      rcases (hV a c).1 hc with hc | ⟨-, rfl⟩
      · have hacc := h.acc a
        cases hx : (s.nodes a).accepted with
        | none => rw [hx] at hacc; exact absurd hc (hacc c)
        | some x =>
          rcases x with ⟨bm, vm⟩
          rw [hx] at hacc
          obtain ⟨⟨q, hq, hle⟩, -, -, hall⟩ := hacc
          have := hok q hq; have := hall c hc; bo
      · exact BLe_refl _
    · have := h.acc a
      rw [show (upd s dst _ out).nodes a = s.nodes a from ite_eq_right hj]
      apply AccOk_mono hm
      rcases hacc : (s.nodes a).accepted with _ | ⟨bm, vm⟩ <;> rw [hacc] at this <;>
        simp only [AccOk, hVa a hj, eP] at this ⊢ <;> exact this
  · intro a c acc hs
    have hpo := PromOk_mono hm (h.prom a c acc hs)
    by_cases hj : a = dst
    · subst hj
      have hpo0 := h.prom a c acc hs
      have hnot : ¬ BLt b c := by
        rcases acc with _ | ⟨bm, vm⟩ <;> exact hbelow c _ hpo0.2.1.choose_spec
      rcases acc with _ | ⟨bm, vm⟩
      · refine ⟨hpo.1, hpo.2.1, fun x hx hv => ?_⟩
        rcases (hV a x).1 hv with hv | ⟨-, rfl⟩
        · exact hpo.2.2 x hx hv
        · exact hnot hx
      · refine ⟨hpo.1, hpo.2.1, hpo.2.2.1, hVm _ _ hpo.2.2.2.1, by first | exact hpo.2.2.2.2.1 | (rw [eP]; exact hpo.2.2.2.2.1),
          fun x h1 h2 hv => ?_⟩
        rcases (hV a x).1 hv with hv | ⟨-, rfl⟩
        · exact hpo.2.2.2.2.2 x h1 h2 hv
        · exact hnot h2
    · rcases acc with _ | ⟨bm, vm⟩ <;> simp only [PromOk, hVa a hj, eP] at hpo ⊢ <;> exact hpo
  · intro j; by_cases hj : j = dst
    · subst hj
      rw [show (upd s j _ _).nodes j = _ from ite_eq_left rfl]
      exact ⟨(h.promises j).1, fun x hx => by
        first | exact (h.promises j).2 x hx | (rw [eS]; exact (h.promises j).2 x hx)⟩
    · rw [show (upd s dst _ _).nodes j = s.nodes j from ite_eq_right hj]
      exact ⟨(h.promises j).1, fun x hx => by
        first | exact (h.promises j).2 x hx | (rw [eS]; exact (h.promises j).2 x hx)⟩
  · intro j; by_cases hj : j = dst
    · subst hj
      rw [show (upd s j _ _).nodes j = _ from ite_eq_left rfl]
      exact ⟨(h.acks j).1, fun a ha => hVm _ _ ((h.acks j).2 a ha)⟩
    · rw [show (upd s dst _ _).nodes j = s.nodes j from ite_eq_right hj]
      exact ⟨(h.acks j).1, fun a ha => hVm _ _ ((h.acks j).2 a ha)⟩
  · exact fun w hw => hDm w (h.decided w hw)
  · intro j w hw; by_cases hj : j = dst
    · subst hj; exact hDm w (h.chosen j w (by simpa using hw))
    · exact hDm w (h.chosen j w (by simpa [hj] using hw))
  · intro b' v' hp' c w hlt hne Q hQ
    rw [eP] at hp' ⊢
    obtain ⟨a, ha, hl, hn⟩ := h.safe b' v' hp' c w hlt hne Q hQ
    refine ⟨a, ha, Left_mono hm hl, fun ⟨hv, hpc⟩ => ?_⟩
    rcases (hV a c).1 hv with hv | ⟨rfl, rfl⟩
    · exact hn ⟨hv, hpc⟩
    · obtain ⟨q, hq, hlq⟩ := hl
      have := hok q hq; bo

/-- A proposer with a quorum of promises proposes. -/
theorem inv_propose {P s} (h : Inv P s) {i : NodeId} {own : Value}
    {L : List (NodeId × Option (Ballot × Value))}
    (hph : (s.nodes i).phase = .preparing) (hL : (L.map (·.1)).Nodup)
    (hLs : ∀ x ∈ L, PromiseSent s.sent x.1 (s.nodes i).ballot x.2)
    (hlen : quorum (s.nodes i) ≤ L.length) :
    Inv P (upd s i { s.nodes i with promises := L, phase := .accepting (pickValue own L) }
      (broadcast (s.nodes i) (.accept (s.nodes i).ballot (pickValue own L)))) := by
  obtain ⟨hid, hpe, hbn⟩ := h.node i
  -- nothing was proposed or voted at the ballot being proposed now
  have hnoB : ∀ w, ¬ Proposed s.sent (s.nodes i).ballot w := by
    intro w hw; have := h.prop _ w hw; rw [hbn] at this; exact (this.2 rfl).1 hph
  have hnoV : ∀ a, ¬ Voted s.sent a (s.nodes i).ballot := fun a hv =>
    let ⟨_, w, hw⟩ := h.voted a _ hv; hnoB w hw
  generalize hout : broadcast (s.nodes i) (.accept (s.nodes i).ballot (pickValue own L)) = out
  have hmem : ∀ p ∈ out, p.dst ∈ P ∧ p.msg = .accept (s.nodes i).ballot (pickValue own L) := by
    intro p hp; rw [← hout, mem_broadcast] at hp; exact ⟨hpe ▸ hp.2.1, hp.2.2⟩
  have none_of : ∀ (q : Packet → Prop), (∀ p, q p → ∀ c w, p.msg ≠ .accept c w) → ∀ p ∈ out, ¬ q p :=
    fun q hq p hp hqp => hq p hqp _ _ (hmem p hp).2
  have eV : Voted (s.sent ++ out) = Voted s.sent := by
    funext a b; exact Has_append_none (none_of _ (by intro p hp; simp [hp.2]))
  have eS : PromiseSent (s.sent ++ out) = PromiseSent s.sent := by
    funext a b c; exact Has_append_none (none_of _ (by intro p hp; simp [hp.2]))
  have eDS : DecidedSent (s.sent ++ out) = DecidedSent s.sent := by
    funext v; exact Has_append_none (none_of _ (by intro p hp; simp [hp]))
  have hP' : ∀ c w, Proposed (s.sent ++ out) c w →
      Proposed s.sent c w ∨ (c = (s.nodes i).ballot ∧ w = pickValue own L) := by
    intro c w hc
    rcases Has_append.1 hc with hc | ⟨p, hp, hpc⟩
    · exact .inl hc
    · rw [(hmem p hp).2] at hpc; simp at hpc; exact .inr ⟨hpc.1.symm, hpc.2.symm⟩
  have hPm : ∀ c w, Proposed s.sent c w → Proposed (s.sent ++ out) c w := fun _ _ => Has_mono
  have hDm : ∀ w, Decided P s.sent w → Decided P (s.sent ++ out) w := by
    rintro w ⟨c, Q, hQ, hp, hvs⟩; exact ⟨c, Q, hQ, hPm _ _ hp, fun a ha => eV ▸ hvs a ha⟩
  have hpr := pr_upd (s := s) (i := i) (out := out)
    (n := { s.nodes i with promises := L, phase := .accepting (pickValue own L) }) rfl
  constructor <;> (try simp only [upd_sent, eV, eS, eDS, hpr])
  · intro j; by_cases hj : j = i
    · subst hj; simpa using h.node j
    · simpa [hj] using h.node j
  · intro p hp'
    rcases List.mem_append.1 hp' with hp' | hp'
    · exact h.dst p hp'
    · simp [(hmem p hp').2, (hmem p hp').1]
  · intro a c hv
    obtain ⟨ha, w, hw⟩ := h.voted a c hv
    exact ⟨ha, w, hPm _ _ hw⟩
  · intro c w₁ w₂ h₁ h₂
    rcases hP' c w₁ h₁ with h₁ | ⟨hc, rfl⟩ <;> rcases hP' c w₂ h₂ with h₂ | ⟨hc', rfl⟩
    · exact h.uniq _ _ _ h₁ h₂
    · exact absurd (hc' ▸ h₁) (hnoB _)
    · exact absurd (hc ▸ h₂) (hnoB _)
    · rfl
  · intro c w hc
    rcases hP' c w hc with hc | ⟨rfl, rfl⟩
    · by_cases hj : c.node = i
      · have := h.prop c w hc
        rw [hj] at this ⊢
        simp only [upd_nodes, ite_eq_left, PropOk] at this ⊢
        refine ⟨this.1, fun e => absurd (e ▸ hc) (hnoB w)⟩
      · simpa [hj] using h.prop c w hc
    · rw [hbn]
      simp only [upd_nodes, ite_eq_left, PropOk]
      exact ⟨Nat.le_refl _, fun _ => ⟨by simp, fun w hw => by simp at hw; exact hw.symm⟩⟩
  · intro a
    apply AccOk_monoP eV.symm hPm
    by_cases hj : a = i
    · subst hj; simpa using h.acc a
    · simpa [hj] using h.acc a
  · intro a c acc hs
    exact PromOk_monoP eV.symm hPm (h.prom a c acc hs)
  · intro j; by_cases hj : j = i
    · subst hj
      rw [show (upd s j _ _).nodes j = _ from ite_eq_left rfl]
      exact ⟨hL, hLs⟩
    · rw [show (upd s i _ _).nodes j = s.nodes j from ite_eq_right hj]
      exact h.promises j
  · intro j; by_cases hj : j = i
    · subst hj
      rw [show (upd s j _ _).nodes j = _ from ite_eq_left rfl]
      exact h.acks j
    · rw [show (upd s i _ _).nodes j = s.nodes j from ite_eq_right hj]
      exact h.acks j
  · exact fun w hw => hDm w (h.decided w hw)
  · intro j w hw; by_cases hj : j = i
    · subst hj; exact hDm w (h.chosen j w (by simpa using hw))
    · exact hDm w (h.chosen j w (by simpa [hj] using hw))
  · intro b' w' hp' c w hlt hne Q hQ
    suffices ∃ a ∈ Q, Left (pr s) a c ∧ ¬ (Voted s.sent a c ∧ Proposed s.sent c w) by
      obtain ⟨a, ha, hl, hn⟩ := this
      refine ⟨a, ha, hl, fun ⟨hv, hpc⟩ => ?_⟩
      rw [eV] at hv
      rcases hP' c w hpc with hpc | ⟨rfl, -⟩
      · exact hn ⟨hv, hpc⟩
      · exact hnoV a hv
    rcases hP' b' w' hp' with hp' | ⟨rfl, rfl⟩
    · exact h.safe b' w' hp' c w hlt hne Q hQ
    · -- the core: the promise quorum meets `Q`
      have hQL : Quorum P (L.map (·.1)) := by
        refine ⟨hL, fun a ha => ?_, ?_⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
          exact (h.prom _ _ _ (hLs x hx)).mem
        · unfold quorum at hlen; rw [hpe] at hlen; simpa using hlen
      obtain ⟨a, haQ, haL⟩ := quorum_inter hQ hQL
      obtain ⟨x, hxL, rfl⟩ := List.mem_map.1 haL
      have hpo := h.prom _ _ _ (hLs x hxL)
      have hleft : Left (pr s) x.1 c :=
        let ⟨q, hq, hle⟩ := hpo.prom; ⟨q, hq, BLt_of_lt_le hlt hle⟩
      by_cases hvx : Voted s.sent x.1 c ∧ Proposed s.sent c w
      · rcases hx2 : x.2 with _ | ⟨bm, vm⟩
        · rw [hx2] at hpo; exact absurd hvx.1 (hpo.2.2 c hlt)
        · rw [hx2] at hpo
          obtain ⟨-, -, -, -, -, hgap⟩ := hpo
          have hcbm : BLe c bm := by
            apply Classical.byContradiction; intro hn
            exact hgap c (by bo) hlt hvx.1
          obtain ⟨y, hyL, bx, hy2, hmax⟩ := pickValue_max (own := own) hxL hx2
          have hpy := h.prom _ _ _ (hLs y hyL)
          rw [hy2] at hpy
          obtain ⟨-, -, -, -, hpbx, -⟩ := hpy
          have hcbx := BLe_trans hcbm (hmax x hxL _ hx2)
          rcases (show c = bx ∨ BLt c bx by bo) with rfl | hcbx
          · exact absurd (h.uniq _ _ _ hvx.2 hpbx) hne
          · exact h.safe bx _ hpbx c w hcbx hne Q hQ
      · exact ⟨x.1, haQ, hleft, hvx⟩

/-- A proposer with a quorum of votes decides. -/
theorem inv_decide {P s} (h : Inv P s) {i : NodeId} {v : Value} {A : List NodeId}
    (hph : (s.nodes i).phase = .accepting v) (hA : A.Nodup)
    (hAs : ∀ a ∈ A, Voted s.sent a (s.nodes i).ballot) (hlen : quorum (s.nodes i) ≤ A.length) :
    Inv P (upd s i { s.nodes i with acks := A, phase := .done, chosen := some v }
      (broadcast (s.nodes i) (.decided v))) := by
  obtain ⟨hid, hpe, hbn⟩ := h.node i
  have hD : Decided P s.sent v := by
    have hq : 0 < A.length := by unfold quorum at hlen; omega
    obtain ⟨a, ha⟩ : ∃ a, a ∈ A := by
      cases A with
      | nil => simp at hq
      | cons a _ => exact ⟨a, by simp⟩
    obtain ⟨-, w, hw⟩ := h.voted a _ (hAs a ha)
    have hpw := h.prop _ w hw
    rw [hbn] at hpw
    have := (hpw.2 rfl).2 v hph
    subst this
    refine ⟨_, A, ⟨hA, fun a ha => (h.voted a _ (hAs a ha)).1, ?_⟩, hw, hAs⟩
    unfold quorum at hlen; rw [hpe] at hlen; exact hlen
  refine frame h ?_ hid hpe hbn rfl rfl ?_ (h.promises i) ⟨hA, hAs⟩ (fun w hw => by
    simp at hw; subst hw; exact hD)
  · intro p hp
    rw [mem_broadcast] at hp
    exact .inr (.inr ⟨v, hp.2.2, hD⟩)
  · intro b w hb hj
    have := h.prop b w hb
    rw [hj] at this
    exact ⟨this.1, fun _ => ⟨by simp, by simp⟩⟩

/-! ## Every step preserves the invariant -/

theorem inv_recv {P s} (h : Inv P s) {p : Packet} (hp : p ∈ s.sent) :
    Inv P (s.apply p.dst (.recv p)) := by
  rcases p with ⟨src, dst, msg⟩
  obtain ⟨hid, hpe, hbn⟩ := h.node dst
  rw [apply_eq]
  cases msg with
  | prepare b =>
    simp only [step]; unfold onPrepare
    split
    · rename_i q hq
      split
      · rename_i hl
        exact inv_promise h hp (fun q' hq' => by rw [hq] at hq'; cases hq'; exact lt_iff.1 hl)
      · exact inv_keep h (by simp [mem_reply]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rename_i hq
      exact inv_promise h hp (fun q' hq' => by simp [hq] at hq')
  | promise b acc =>
    simp only [step]; unfold onPromise
    split
    · exact inv_noop h dst
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, List.any_eq_false,
        beq_iff_eq] at hc
      obtain ⟨⟨hph, hb⟩, hnot⟩ := hc
      have hb' : b = (s.nodes dst).ballot := by
        simpa [beq_iff] using hb
      have hL : (((src, acc) :: (s.nodes dst).promises).map (·.1)).Nodup := by
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, (h.promises dst).1⟩
        rintro ⟨x, hx, rfl⟩; exact hnot x hx rfl
      have hLs : ∀ x ∈ (src, acc) :: (s.nodes dst).promises,
          PromiseSent s.sent x.1 (s.nodes dst).ballot x.2 := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Has_of_mem hp ⟨rfl, by simp [hb']⟩
        · exact (h.promises dst).2 x hx
      have hph' : (s.nodes dst).phase = .preparing := by
        cases hq : (s.nodes dst).phase <;> simp_all [bne, phase_beq]
      subst hb'
      dsimp only
      split
      · refine frame h (by simp) hid hpe hbn rfl rfl (prop_same h rfl rfl) ⟨hL, hLs⟩
          (h.acks dst) (h.chosen dst)
      · rename_i hq
        exact inv_propose h hph' hL hLs (by omega)
  | nack b q =>
    simp only [step]; unfold onNack
    split
    · exact inv_keep h (by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · exact inv_noop h dst
  | accept b v =>
    simp only [step]; unfold onAccept
    cases hq : (s.nodes dst).promised with
    | none =>
      simp only [ite_true]
      exact inv_vote h hp (by simp [hq])
    | some q =>
      simp only
      split
      · rename_i hok
        exact inv_vote h hp (fun q' hq' => by rw [hq] at hq'; cases hq'; exact le_iff.1 hok)
      · exact inv_keep h (by simp [mem_reply]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | accepted b =>
    simp only [step]; unfold onAccepted
    split
    · rename_i v hph
      split
      · exact inv_noop h dst
      · rename_i hc
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
          List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at hc
        obtain ⟨hb, hnot⟩ := hc
        have hb' : b = (s.nodes dst).ballot := by simpa [beq_iff] using hb
        have hA : (src :: (s.nodes dst).acks).Nodup :=
          List.nodup_cons.2 ⟨fun hm => hnot src hm rfl, (h.acks dst).1⟩
        have hAs : ∀ a ∈ src :: (s.nodes dst).acks, Voted s.sent a (s.nodes dst).ballot := by
          intro a ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact Has_of_mem hp ⟨rfl, by simp [hb']⟩
          · exact (h.acks dst).2 a ha
        dsimp only
        split
        · exact frame h (by simp) hid hpe hbn rfl rfl (prop_same h rfl rfl) (h.promises dst)
            ⟨hA, hAs⟩ (h.chosen dst)
        · exact inv_decide h hph hA hAs (by omega)
    · exact inv_noop h dst
  | decided v =>
    simp only [step]
    refine frame h (by simp) hid hpe hbn rfl rfl ?_ (h.promises dst) (h.acks dst) ?_
    · intro b w hb hj
      have := h.prop b w hb
      rw [hj] at this
      exact ⟨this.1, fun _ => ⟨by simp, by simp⟩⟩
    · intro w hw
      simp at hw; subst hw
      exact h.decided _ (Has_of_mem hp rfl)

theorem inv_step {P s s'} (h : Inv P s) (hs : Step s s') : Inv P s' := by
  cases hs with
  | propose i v =>
    rw [apply_eq]; simp only [step]
    split
    · exact inv_noop h i
    · exact inv_startRound h i (some v)
  | timeout i =>
    rw [apply_eq]; simp only [step]
    split
    · exact inv_startRound h i (s.nodes i).proposal
    · exact inv_startRound h i (s.nodes i).proposal
    · exact inv_noop h i
  | deliver p hp => exact inv_recv h hp


theorem inv_init (P : List NodeId) : Inv P (System.init P) := by
  constructor <;> simp [System.init, Node.init, Voted, Proposed, PromiseSent, DecidedSent, Has, AccOk,
    Safe]

theorem inv_reachable {s} (hs : Reachable s) : ∃ P, Inv P s := by
  induction hs with
  | init P => exact ⟨P, inv_init P⟩
  | step _ hst ih => obtain ⟨P, h⟩ := ih; exact ⟨P, inv_step h hst⟩

theorem decided_agree {P s} (h : Inv P s) {v w} (hv : Decided P s.sent v)
    (hw : Decided P s.sent w) : v = w := by
  have one : ∀ {b₁ b₂ v w Q₁}, BLt b₁ b₂ → Quorum P Q₁ → Proposed s.sent b₁ v →
      (∀ a ∈ Q₁, Voted s.sent a b₁) → Proposed s.sent b₂ w → v = w := by
    intro b₁ b₂ v w Q₁ hlt hQ hp hvs hp₂
    apply Classical.byContradiction; intro hne
    obtain ⟨a, ha, -, hna⟩ := h.safe b₂ w hp₂ b₁ v hlt hne Q₁ hQ
    exact hna ⟨hvs a ha, hp⟩
  obtain ⟨b₁, Q₁, hQ₁, hp₁, hv₁⟩ := hv
  obtain ⟨b₂, Q₂, hQ₂, hp₂, hv₂⟩ := hw
  have : b₁ = b₂ ∨ BLt b₁ b₂ ∨ BLt b₂ b₁ := by bo
  rcases this with rfl | hlt | hlt
  · exact h.uniq _ _ _ hp₁ hp₂
  · exact one hlt hQ₁ hp₁ hv₁ hp₂
  · exact (one hlt hQ₂ hp₂ hv₂ hp₁).symm

end Examples.Paxos.Proof

open Examples.Paxos.Proof in
theorem Examples.Paxos.agreement : Examples.Paxos.Spec.agreement := by
  intro s hs i j v w hv hw
  obtain ⟨P, h⟩ := inv_reachable hs
  exact decided_agree h (h.chosen i v hv) (h.chosen j w hw)
