import Leanto
import Examples.PaxosMachine
import Examples.PaxosMachineFaithful
import Examples.Explore.PaxosMutant

/-!
# Paxos under `leanto check`: symmetry reduction and two proposers

`Examples/PaxosMachine.lean`'s machine, generalised over the bounds and the
protocol step, with the symmetry reduction of `Leanto.Machine` (`canon`).

**Which symmetries Paxos has.** A permutation of node ids commutes with the
protocol step only if it fixes every proposer: ballots are ordered by
`(round, node id)`, so swapping two proposers swaps who wins a tie, and each
proposer proposes its own value `v<i>`. The nodes that never propose (ids
`proposers … nodes-1`, acceptors only) are interchangeable: every
permutation of them is a symmetry. `canon` picks, among the images of a state
under those permutations, the one with the least `key`; `symAudit` lists all
of them, and `leanto check` verifies on every visited state that each
commutes with the step. With 3 nodes and 2 proposers there is one such node,
so the group is trivial: symmetry reduces nothing there, and 3 nodes with 2
proposers exceeds 5 million states (explorer, `--max-states`) either way.

Machines (all bounded models, every result about those bounds only):

* `paxosSym31`: 3 nodes, 1 proposer, reduced by swapping the two acceptors.
* `paxosSym41`: 4 nodes, 1 proposer, reduced by the 6 permutations of the
  three acceptors. Tagged: the compiled `leanto check` explores its
  59051 reduced states (the explorer's complete run has 354010 states)
  in a few minutes, so it fits the `paxos` lane.
* `paxosTwoProposers`: 2 nodes, 2 proposers, no timeouts; every invariant of
  `PaxosMachine`, `agreement` among them, with both proposers live. 49696
  states; not tagged, as `leanto check` takes minutes on it: tag it to run it.
* `paxosTwoProposersOwnValue` (tagged): the same bounds with the "own value" mutant
  (`Examples.Explore.PaxosMutant.stepOwnValue`: the proposer ignores the
  highest accepted value in the promises) and only `agreement` as invariant:
  it must fail, which is what makes the passing run above mean something.
-/

namespace Examples.PaxosSymmetric
open Leanto
open Examples.Paxos
open Examples.Explore.Paxos
open Examples.PaxosMachine

abbrev Cfg := Examples.Explore.Paxos.Config

/-! ## Permutations of node ids -/

/-- Every ordering of a list. -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun k => p.take k ++ x :: p.drop k

/-- The image of node `i` under `π` (index ↦ image; beyond the list: itself). -/
def img (π : List Nat) (i : Nat) : Nat := π.getD i i

def mapBallot (π : List Nat) (b : Ballot) : Ballot := { b with node := img π b.node }

def mapAcc (π : List Nat) : Option (Ballot × Value) → Option (Ballot × Value)
  | none => none
  | some (b, v) => some (mapBallot π b, v)

def mapMsg (π : List Nat) : Msg → Msg
  | .prepare b => .prepare (mapBallot π b)
  | .promise b acc => .promise (mapBallot π b) (mapAcc π acc)
  | .nack b p => .nack (mapBallot π b) (mapBallot π p)
  | .accept b v => .accept (mapBallot π b) v
  | .accepted b => .accepted (mapBallot π b)
  | .decided v => .decided v

def mapPacket (π : List Nat) (p : Packet) : Packet :=
  { src := img π p.src, dst := img π p.dst, msg := mapMsg π p.msg }

/-- The node, renamed. `peers` is every id, so it is unchanged. -/
def mapNode (π : List Nat) (n : Node) : Node :=
  { n with
    id := img π n.id,
    promised := n.promised.map (mapBallot π),
    accepted := mapAcc π n.accepted,
    ballot := mapBallot π n.ballot,
    promises := n.promises.map fun (src, acc) => (img π src, mapAcc π acc),
    acks := n.acks.map (img π) }

/-- The nodes and the network, renamed (node `k` becomes node `π k`), back in
`PaxosMachine`'s canonical form (`mkSt`, `canonPackets`). -/
def mapSt (π : List Nat) (s : St) : St :=
  mkSt ((List.range s.nodes.length).map fun j => mapNode π (s.nodes.getD (π.idxOf j) (Node.init 0 [])))
    (canonPackets (s.sent.map (mapPacket π))) s.timeouts s.lapses

/-- Proposals stay at their proposer (whose id `π` fixes). -/
def mapEv (π : List Nat) : Ev → Ev
  | .propose i => .propose i
  | .timeout i => .timeout (img π i)
  | .deliver p => .deliver (mapPacket π p)

/-! ## A self-delimiting encoding of states, for `canonOf`'s tie-break

`before` needs a total order on canonical states: its string `key` was not
provably injective. The encoding below is injective on the nose: every
component encoding is prefix-free (`Pref`), so a concatenation of fields
decodes uniquely. -/

def Pref {α : Type} (e : α → List Nat) : Prop :=
  ∀ (a b : α) (r s : List Nat), e a ++ r = e b ++ s → a = b ∧ r = s

def eNat (n : Nat) : List Nat := [n]

theorem prefNat : Pref eNat := by
  intro a b r s h
  simp [eNat] at h
  exact h

/-- Equal-length prefixes of equal concatenations are equal. -/
theorem append_inj_of_length_eq {α : Type} : ∀ (l₁ l₂ r s : List α),
    l₁.length = l₂.length → l₁ ++ r = l₂ ++ s → l₁ = l₂ ∧ r = s
  | [], [], r, s, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, r, s, hlen, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨hxs, hrs⟩ := append_inj_of_length_eq xs ys r s hlen h.2
    exact ⟨by rw [h.1, hxs], hrs⟩

theorem prefStr : Pref strKey := by
  intro a b r s h
  have h' : a.toList.length :: (a.toList.map Char.toNat ++ r) =
      b.toList.length :: (b.toList.map Char.toNat ++ s) := h
  rw [List.cons.injEq] at h'
  obtain ⟨hlen, htail⟩ := h'
  have hlen' : a.toList.length = b.toList.length := hlen
  have hlenmap : (a.toList.map Char.toNat).length = (b.toList.map Char.toNat).length := by
    simp [hlen']
  obtain ⟨htake, hdrop⟩ := append_inj_of_length_eq _ _ _ _ hlenmap htail
  refine ⟨?_, hdrop⟩
  exact String.toList_inj.1 (Examples.PaxosMachine.map_toNat_inj _ _ htake)

def eList {α : Type} (e : α → List Nat) (l : List α) : List Nat :=
  l.length :: (l.map e).flatten

theorem prefList {α : Type} {e : α → List Nat} (he : Pref e) : Pref (eList e) := by
  intro a b r s h
  induction a generalizing b r s with
  | nil =>
    cases b with
    | nil =>
      exact ⟨rfl, by simpa [eList] using h⟩
    | cons y ys =>
      simp [eList] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [eList] at h
    | cons y ys =>
      simp only [eList, List.length_cons, List.map_cons, List.flatten_cons, List.cons_append,
        List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨hlen, htail⟩ := h
      obtain ⟨hxy, hrest⟩ := he x y _ _ htail
      have hlen' : xs.length = ys.length := by omega
      have h' : eList e xs ++ r = eList e ys ++ s := by
        simp only [eList, hlen', List.cons_append]
        exact congrArg _ hrest
      obtain ⟨hxs, hrs⟩ := ih ys r s h'
      exact ⟨by rw [hxy, hxs], hrs⟩

def ePair {α β : Type} (ea : α → List Nat) (eb : β → List Nat) (p : α × β) : List Nat :=
  ea p.1 ++ eb p.2

theorem prefPair {α β : Type} {ea : α → List Nat} {eb : β → List Nat}
    (ha : Pref ea) (hb : Pref eb) : Pref (ePair ea eb) := by
  intro p q r s h
  simp only [ePair, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := ha p.1 q.1 _ _ h
  obtain ⟨h2', h3⟩ := hb p.2 q.2 _ _ h2
  exact ⟨Prod.ext h1 h2', h3⟩

def eOpt {α : Type} (e : α → List Nat) : Option α → List Nat
  | none => [0]
  | some a => 1 :: e a

theorem prefOpt {α : Type} {e : α → List Nat} (he : Pref e) : Pref (eOpt e) := by
  intro a b r s h
  cases a with
  | none =>
    cases b with
    | none =>
      exact ⟨rfl, by simpa [eOpt] using h⟩
    | some y => simp [eOpt] at h
  | some x =>
    cases b with
    | none => simp [eOpt] at h
    | some y =>
      simp only [eOpt, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := he x y r s h
      exact ⟨by rw [h1], h2⟩

/-- Ballots: round, then node (the explorer's `ballotKey`). -/
def eBallot (b : Ballot) : List Nat := [b.round, b.node]

theorem prefBallot : Pref eBallot := by
  intro a b r s h
  cases a; cases b
  simp only [eBallot, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by simp [h1, h2], h3⟩

/-- An accepted report: tag, then ballot, then value. -/
def eAcc : Option (Ballot × Value) → List Nat := eOpt (ePair eBallot strKey)

theorem prefAcc : Pref eAcc := prefOpt (prefPair prefBallot prefStr)

def ePhase : Phase → List Nat
  | .idle => [0]
  | .preparing => [1]
  | .accepting v => 2 :: strKey v
  | .done => [3]

theorem prefPhase : Pref ePhase := by
  intro a b r s h
  cases a <;> cases b <;> simp only [ePhase, List.cons_append, List.nil_append,
    List.cons.injEq, List.singleton_append, true_and] at h
  all_goals
    first
      | exact ⟨rfl, h⟩
      | (obtain ⟨h1, h2⟩ := prefStr _ _ _ _ h; exact ⟨by rw [h1], h2⟩)
      | simp at h

def eMsg : Msg → List Nat
  | .prepare b => 0 :: eBallot b
  | .promise b acc => 1 :: (eBallot b ++ eAcc acc)
  | .nack b p => 2 :: (eBallot b ++ eBallot p)
  | .accept b v => 3 :: (eBallot b ++ strKey v)
  | .accepted b => 4 :: eBallot b
  | .decided v => 5 :: strKey v

theorem prefMsg : Pref eMsg := by
  intro a b r s h
  cases a with
  | prepare b1 =>
    cases b with
    | prepare b2 =>
      simp only [eMsg, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := prefBallot b1 b2 r s h
      exact ⟨by rw [h1], h2⟩
    | _ => simp [eMsg] at h
  | promise b1 acc1 =>
    cases b with
    | promise b2 acc2 =>
      simp only [eMsg, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := prefBallot b1 b2 _ _ h
      obtain ⟨h3, h4⟩ := prefAcc acc1 acc2 r s h2
      exact ⟨by rw [h1, h3], h4⟩
    | _ => simp [eMsg] at h
  | nack b1 p1 =>
    cases b with
    | nack b2 p2 =>
      simp only [eMsg, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := prefBallot b1 b2 _ _ h
      obtain ⟨h3, h4⟩ := prefBallot p1 p2 r s h2
      exact ⟨by rw [h1, h3], h4⟩
    | _ => simp [eMsg] at h
  | accept b1 v1 =>
    cases b with
    | accept b2 v2 =>
      simp only [eMsg, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := prefBallot b1 b2 _ _ h
      obtain ⟨h3, h4⟩ := prefStr v1 v2 r s h2
      exact ⟨by rw [h1, h3], h4⟩
    | _ => simp [eMsg] at h
  | accepted b1 =>
    cases b with
    | accepted b2 =>
      simp only [eMsg, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := prefBallot b1 b2 r s h
      exact ⟨by rw [h1], h2⟩
    | _ => simp [eMsg] at h
  | decided v1 =>
    cases b with
    | decided v2 =>
      simp only [eMsg, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := prefStr v1 v2 r s h
      exact ⟨by rw [h1], h2⟩
    | _ => simp [eMsg] at h

/-- A packet's encoding is the explorer's `packetKey`. -/
def ePacket (p : Packet) : List Nat := [p.src, p.dst] ++ eMsg p.msg

theorem prefPacket : Pref ePacket := by
  intro a b r s h
  simp only [ePacket, List.append_assoc, List.singleton_append] at h
  obtain ⟨hsrc, h1⟩ := prefNat a.src b.src _ _ h
  obtain ⟨hdst, h2⟩ := prefNat a.dst b.dst _ _ h1
  obtain ⟨hmsg, hr⟩ := prefMsg a.msg b.msg r s h2
  cases a; cases b
  simp_all

theorem ePacket_eq_packetKey (p : Packet) : ePacket p = packetKey p := by
  cases p with | mk src dst msg =>
    cases msg with
    | prepare b => rfl
    | promise b acc =>
      cases acc with
      | none => rfl
      | some a => cases a; rfl
    | nack b q => rfl
    | accept b v => rfl
    | accepted b => rfl
    | decided v => rfl

/-- A node's encoding: every field, in order. -/
def eNode (n : Node) : List Nat :=
  eNat n.id ++ eList eNat n.peers ++ eOpt eBallot n.promised ++ eAcc n.accepted ++
  eBallot n.ballot ++ eOpt strKey n.proposal ++ ePhase n.phase ++
  eList (ePair eNat eAcc) n.promises ++ eList eNat n.acks ++ eNat n.maxRound ++
  eOpt strKey n.chosen

theorem prefNode : Pref eNode := by
  intro a b r s h
  obtain ⟨id1, peers1, promised1, accepted1, ballot1, proposal1, phase1, promises1, acks1,
    maxRound1, chosen1⟩ := a
  obtain ⟨id2, peers2, promised2, accepted2, ballot2, proposal2, phase2, promises2, acks2,
    maxRound2, chosen2⟩ := b
  simp only [eNode, List.append_assoc] at h
  obtain ⟨h1, h⟩ := prefNat id1 id2 _ _ h
  obtain ⟨h2, h⟩ := prefList prefNat peers1 peers2 _ _ h
  obtain ⟨h3, h⟩ := prefOpt prefBallot promised1 promised2 _ _ h
  obtain ⟨h4, h⟩ := prefAcc accepted1 accepted2 _ _ h
  obtain ⟨h5, h⟩ := prefBallot ballot1 ballot2 _ _ h
  obtain ⟨h6, h⟩ := prefOpt prefStr proposal1 proposal2 _ _ h
  obtain ⟨h7, h⟩ := prefPhase phase1 phase2 _ _ h
  obtain ⟨h8, h⟩ := prefList (prefPair prefNat prefAcc) promises1 promises2 _ _ h
  obtain ⟨h9, h⟩ := prefList prefNat acks1 acks2 _ _ h
  obtain ⟨h10, h⟩ := prefNat maxRound1 maxRound2 _ _ h
  obtain ⟨h11, h12⟩ := prefOpt prefStr chosen1 chosen2 r s h
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- A state's encoding (hash fingerprints omitted: they are recomputed). -/
def eSt (s : St) : List Nat :=
  eList eNode s.nodes ++ eList ePacket s.sent ++ eNat s.timeouts ++ eList strKey s.lapses

/-- A canonical state: its fingerprints are the recomputed ones. -/
def CanonSt (s : St) : Prop := s = mkSt s.nodes s.sent s.timeouts s.lapses

theorem canonSt_mkSt (n : List Node) (ps : List Packet) (t : Nat) (l : List String) :
    CanonSt (mkSt n ps t l) := rfl

theorem eq_of_canonSt_of_components {a b : St} (ha : CanonSt a) (hb : CanonSt b)
    (hn : a.nodes = b.nodes) (hs : a.sent = b.sent) (ht : a.timeouts = b.timeouts)
    (hl : a.lapses = b.lapses) : a = b := by
  rw [ha, hb, hn, hs, ht, hl]

/-- The encoding is injective on canonical states. -/
theorem eSt_inj {a b : St} (ha : CanonSt a) (hb : CanonSt b) (h : eSt a = eSt b) : a = b := by
  have h' : eSt a ++ [] = eSt b ++ [] := by simp [h]
  simp only [eSt, List.append_assoc] at h'
  obtain ⟨h1, h⟩ := prefList prefNode a.nodes b.nodes _ _ h'
  obtain ⟨h2, h⟩ := prefList prefPacket a.sent b.sent _ _ h
  obtain ⟨h3, h⟩ := prefNat a.timeouts b.timeouts _ _ h
  obtain ⟨h4, -⟩ := prefList prefStr a.lapses b.lapses [] [] h
  exact eq_of_canonSt_of_components ha hb h1 h2 h3 h4

/-! ## The tie-break order on states -/

/-- Lexicographic order on lists of naturals. -/
def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLt as bs

theorem lexLt_trichotomy {l m : List Nat} (h : l ≠ m) :
    lexLt l m = true ∨ lexLt m l = true := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact absurd rfl h
    | cons b bs => exact Or.inl rfl
  | cons a as ih =>
    cases m with
    | nil => exact Or.inr rfl
    | cons b bs =>
      by_cases hab : a < b
      · exact Or.inl (by simp [lexLt, hab])
      by_cases hba : b < a
      · exact Or.inr (by simp [lexLt, hba])
      have heq : a = b := by omega
      have hne : as ≠ bs := fun hh => h (by simp [heq, hh])
      obtain hor := ih hne
      simp only [lexLt, hab, hba, reduceIte]
      cases hor with
      | inl hh => simp [hh]
      | inr hh => simp [hh]

theorem lexLt_trans {l m n : List Nat} (h1 : lexLt l m = true) (h2 : lexLt m n = true) :
    lexLt l n = true := by
  induction l generalizing m n with
  | nil =>
    cases m with
    | nil => simp [lexLt] at h1
    | cons b bs =>
      cases n with
      | nil => simp [lexLt] at h2
      | cons c cs => rfl
  | cons a as ih =>
    cases m with
    | nil => simp [lexLt] at h1
    | cons b bs =>
      cases n with
      | nil => simp [lexLt] at h2
      | cons c cs =>
        simp only [lexLt] at h1 h2 ⊢
        by_cases hab : a < b
        · by_cases hbc : b < c
          · have hac : a < c := Nat.lt_trans hab hbc
            simp [hac]
          · by_cases hcb : c < b
            · simp [hbc, hcb] at h2
            · have hac : a < c := by omega
              simp [hac]
        · by_cases hba : b < a
          · simp [hab, hba] at h1
          · have has : lexLt as bs = true := by simpa [hab, hba] using h1
            by_cases hbc : b < c
            · have hac : a < c := by omega
              simp [hac]
            · by_cases hcb : c < b
              · simp [hbc, hcb] at h2
              · have hbs : lexLt bs cs = true := by simpa [hbc, hcb] using h2
                have hac : ¬a < c := by omega
                have hca : ¬c < a := by omega
                simp only [hac, hca, reduceIte]
                exact ih has hbs

theorem lexLt_irrefl (l : List Nat) : lexLt l l = false := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [lexLt, ih]

/-- The order `canonOf` minimises: hash first, then the encoding. -/
def before (a b : St) : Bool :=
  if hash a != hash b then hash a < hash b else lexLt (eSt a) (eSt b)

theorem before_irrefl (a : St) : before a a = false := by
  simp [before, lexLt_irrefl]

theorem before_of_hash_lt {a b : St} (h : hash a < hash b) : before a b = true := by
  have hne : hash a ≠ hash b := by
    intro hh
    rw [hh] at h
    simp at h
  simp [before, hne, h]

theorem hash_lt_of_before {a b : St} (hne : hash a ≠ hash b) (h : before a b = true) :
    hash a < hash b := by
  simp [before, hne] at h
  exact h

theorem before_of_hash_eq {a b : St} (heq : hash a = hash b) :
    before a b = lexLt (eSt a) (eSt b) := by
  simp [before, heq]

theorem hash_lt_trichotomy (a b : St) :
    hash a < hash b ∨ hash a = hash b ∨ hash b < hash a := by
  rcases Nat.lt_trichotomy (hash a).toNat (hash b).toNat with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
  · exact Or.inr (Or.inr h)

theorem before_trichotomy {a b : St} (ha : CanonSt a) (hb : CanonSt b) (h : a ≠ b) :
    before a b = true ∨ before b a = true := by
  by_cases heq : hash a = hash b
  · have henc : eSt a ≠ eSt b := fun hh => h (eSt_inj ha hb hh)
    obtain hor := lexLt_trichotomy henc
    rw [before_of_hash_eq heq, before_of_hash_eq heq.symm]
    exact hor
  · rcases hash_lt_trichotomy a b with hlt | heq2 | hgt
    · exact Or.inl (before_of_hash_lt hlt)
    · exact absurd heq2 heq
    · exact Or.inr (before_of_hash_lt hgt)

theorem before_trans {a b c : St} (ha : CanonSt a) (hb : CanonSt b) (hc : CanonSt c)
    (h1 : before a b = true) (h2 : before b c = true) : before a c = true := by
  by_cases hab : hash a = hash b
  · by_cases hbc : hash b = hash c
    · rw [before_of_hash_eq hab] at h1
      rw [before_of_hash_eq hbc] at h2
      rw [before_of_hash_eq (hab.trans hbc)]
      exact lexLt_trans h1 h2
    · have hlt : hash b < hash c := hash_lt_of_before hbc h2
      exact before_of_hash_lt (hab ▸ hlt)
  · have hlt : hash a < hash b := hash_lt_of_before hab h1
    by_cases hbc : hash b = hash c
    · exact before_of_hash_lt (hbc ▸ hlt)
    · have hlt2 : hash b < hash c := hash_lt_of_before hbc h2
      exact before_of_hash_lt (Nat.lt_trans hlt hlt2)

/-- The permutations of the acceptor-only nodes, as full maps (proposers fixed). -/
def group (c : Cfg) : List (List Nat) :=
  (perms ((List.range c.nodes).drop c.proposers)).map fun p => List.range c.proposers ++ p

/-- `canonOf` with `before` (the definition `PaxosSymmetric.canonOf` will
take once merged: same fold, provable tie-break). -/
def canonOf (gs : List (List Nat)) (s : St) : St :=
  match gs.map (mapSt · s) with
  | [] => s
  | c :: rest => rest.foldl (fun b x => if before x b then x else b) c

theorem canonSt_mapSt (π : List Nat) (s : St) : CanonSt (mapSt π s) := by
  unfold mapSt
  exact canonSt_mkSt _ _ _ _

/-- The fold in `canonOf` returns a canonical member of the list, minimal
in `before` among the initial element and the list. -/
theorem foldl_before_spec {init : St} (hinit : CanonSt init) {l : List St}
    (hl : ∀ x ∈ l, CanonSt x) :
    CanonSt (l.foldl (fun b x => if before x b then x else b) init) ∧
    (l.foldl (fun b x => if before x b then x else b) init = init ∨
      l.foldl (fun b x => if before x b then x else b) init ∈ l) ∧
    (∀ y ∈ init :: l,
      before y (l.foldl (fun b x => if before x b then x else b) init) = false) := by
  induction l generalizing init with
  | nil =>
    refine ⟨hinit, Or.inl rfl, ?_⟩
    intro y hy
    simp only [List.mem_singleton] at hy
    rw [hy]
    exact before_irrefl init
  | cons x xs ih =>
    have hx : CanonSt x := hl x (List.mem_cons_self)
    have hxs : ∀ y ∈ xs, CanonSt y := fun y hy => hl y (List.mem_cons_of_mem x hy)
    simp only [List.foldl_cons]
    by_cases hch : before x init = true
    · -- the new initial element is `x`
      have hsel : (if before x init then x else init) = x := by simp [hch]
      rw [hsel]
      obtain ⟨hcan, hmem, hmin⟩ := ih hx hxs
      refine ⟨hcan, ?_, ?_⟩
      · cases hmem with
        | inl hh => exact Or.inr (by rw [hh]; exact List.mem_cons_self)
        | inr hh => exact Or.inr (List.mem_cons_of_mem x hh)
      · intro y hy
        cases List.mem_cons.1 hy with
        | inl hyi =>
          rw [hyi]
          cases hbv : before init (xs.foldl (fun b x => if before x b then x else b) x) with
          | false => rfl
          | true =>
            have hxres := hmin x (List.mem_cons_self)
            have htrans := before_trans hx hinit hcan hch hbv
            rw [hxres] at htrans
            simp at htrans
        | inr hyx => exact hmin y hyx
    · -- the new initial element stays `init`
      have hchf : before x init = false := by
        cases hbv : before x init with
        | false => rfl
        | true => exact absurd hbv hch
      have hsel : (if before x init then x else init) = init := by simp [hchf]
      rw [hsel]
      obtain ⟨hcan, hmem, hmin⟩ := ih hinit hxs
      refine ⟨hcan, ?_, ?_⟩
      · cases hmem with
        | inl hh => exact Or.inl hh
        | inr hh => exact Or.inr (List.mem_cons_of_mem x hh)
      · intro y hy
        cases List.mem_cons.1 hy with
        | inl hyi =>
          rw [hyi]
          exact hmin init (List.mem_cons_self)
        | inr hyx =>
          cases List.mem_cons.1 hyx with
          | inl hyi =>
            rw [hyi]
            cases hbv : before x (xs.foldl (fun b x => if before x b then x else b) init) with
            | false => rfl
            | true =>
              by_cases heq : init = x
              · have h1 := hmin init (List.mem_cons_self)
                rw [← heq] at hbv
                rw [h1] at hbv
                simp at hbv
              · obtain hor := before_trichotomy hinit hx heq
                cases hor with
                | inl hh =>
                  have htrans := before_trans hinit hx hcan hh hbv
                  have h1 := hmin init (List.mem_cons_self)
                  rw [h1] at htrans
                  simp at htrans
                | inr hh =>
                  rw [hchf] at hh
                  simp at hh
          | inr hyxs => exact hmin y (List.mem_cons_of_mem init hyxs)

theorem canonOf_spec {gs : List (List Nat)} {s : St} (hl : gs.map (mapSt · s) ≠ []) :
    canonOf gs s ∈ gs.map (mapSt · s) ∧ CanonSt (canonOf gs s) ∧
    (∀ y ∈ gs.map (mapSt · s), before y (canonOf gs s) = false) := by
  obtain ⟨c, rest, hlist⟩ := List.exists_cons_of_ne_nil hl
  have hcan : ∀ x ∈ rest, CanonSt x := by
    intro x hx
    have hxmem : x ∈ gs.map (mapSt · s) := by
      rw [hlist]
      exact List.mem_cons_of_mem c hx
    simp only [List.mem_map] at hxmem
    obtain ⟨π, -, rfl⟩ := hxmem
    exact canonSt_mapSt π s
  have hc0 : c ∈ gs.map (mapSt · s) := by rw [hlist]; exact List.mem_cons_self
  simp only [List.mem_map] at hc0
  obtain ⟨π0, -, hπ0⟩ := hc0
  have hcan0 : CanonSt c := hπ0 ▸ canonSt_mapSt π0 s
  have hfold := foldl_before_spec hcan0 hcan
  unfold canonOf
  rw [hlist]
  obtain ⟨hcanR, hmemR, hminR⟩ := hfold
  refine ⟨?_, hcanR, ?_⟩
  · change (rest.foldl (fun b x => if before x b then x else b) c) ∈ c :: rest
    cases hmemR with
    | inl hh => exact hh.symm ▸ List.mem_cons_self
    | inr hh => exact List.mem_cons_of_mem c hh
  · intro y hy
    exact hminR y hy

theorem canonOf_eq_of_mem_eq {gs : List (List Nat)} {s t : St} (hgs : gs ≠ [])
    (hmem : ∀ x, x ∈ gs.map (mapSt · s) ↔ x ∈ gs.map (mapSt · t)) :
    canonOf gs s = canonOf gs t := by
  have hne1 : gs.map (mapSt · s) ≠ [] := by
    simp [List.map_eq_nil_iff, hgs]
  have hne2 : gs.map (mapSt · t) ≠ [] := by
    simp [List.map_eq_nil_iff, hgs]
  obtain ⟨hmem1, hcan1, hmin1⟩ := canonOf_spec hne1
  obtain ⟨hmem2, hcan2, hmin2⟩ := canonOf_spec hne2
  by_cases heq : canonOf gs s = canonOf gs t
  · exact heq
  exfalso
  obtain hor := before_trichotomy hcan1 hcan2 heq
  cases hor with
  | inl hh =>
    have h1 := hmin2 _ ((hmem _).mp hmem1)
    rw [hh] at h1
    simp at h1
  | inr hh =>
    have h2 := hmin1 _ ((hmem _).mpr hmem2)
    rw [hh] at h2
    simp at h2

theorem canonOf_orbit {gs : List (List Nat)} {s : St} :
    canonOf gs s = s ∨ ∃ π ∈ gs, mapSt π s = canonOf gs s := by
  cases h : gs.map (mapSt · s) with
  | nil =>
    have hs : canonOf gs s = s := by
      unfold canonOf
      rw [h]
    exact Or.inl hs
  | cons c rest =>
    have hspec := canonOf_spec (gs := gs) (s := s) (by rw [h]; simp)
    have hmem : canonOf gs s ∈ gs.map (mapSt · s) := hspec.1
    simp only [List.mem_map] at hmem
    obtain ⟨π, hπ, hπeq⟩ := hmem
    exact Or.inr ⟨π, hπ, hπeq⟩

theorem canonOf_canonSt {gs : List (List Nat)} {s : St} (h : ∃ π, π ∈ gs) :
    CanonSt (canonOf gs s) := by
  obtain ⟨π, hπ⟩ := h
  have hl : gs.map (mapSt · s) ≠ [] := by
    have : mapSt π s ∈ gs.map (mapSt · s) := List.mem_map.2 ⟨π, hπ, rfl⟩
    cases h2 : gs.map (mapSt · s) with
    | nil => rw [h2] at this; simp at this
    | cons c rest => simp
  exact (canonOf_spec hl).2.1

/-! ## The machines -/

/-- Paxos with the protocol step `stepFn` in the bounds `c`, reduced by the
acceptor-only nodes' permutations when `reduce`. -/
def machineOf (c : Cfg) (stepFn : Node → Event → Node × List Packet)
    (invs : List (MachineInvariant St)) (reduce : Bool) : Machine St Ev :=
  let gs := group c
  { init := ofExplore (State.init c)
    step := stepSt c stepFn
    inputs := inputs c
    invariants := invs
    settled := fun s => s.timeouts == c.timeouts
    canon := if reduce then some (canonOf gs) else none
    symAudit := if reduce then gs.map fun π => ⟨mapSt π, mapEv π⟩ else [] }

def cfg31 : Cfg := { nodes := 3, proposers := 1, timeouts := 0 }
def cfg41 : Cfg := { nodes := 4, proposers := 1, timeouts := 0 }
def cfg22 : Cfg := { nodes := 2, proposers := 2, timeouts := 0 }
def cfg32 : Cfg := { nodes := 3, proposers := 2, timeouts := 0 }

/-- 3 nodes, 1 proposer, no timeouts, the two acceptors interchangeable. -/
@[leanto_machine] def paxosSym31 : Machine St Ev :=
  { machineOf cfg31 Examples.Paxos.step (invariantsOf cfg31) true with
    provedSymmetry := some "Examples.PaxosSymmetric.paxosSym31_symmetry" }

/-- `paxosSym31` without the reduction (the machine of `PaxosMachine.lean`). -/
def paxosPlain31 : Machine St Ev := machineOf cfg31 Examples.Paxos.step (invariantsOf cfg31) false

/-- 4 nodes, 1 proposer, no timeouts, the three acceptors interchangeable. -/
@[leanto_machine] def paxosSym41 : Machine St Ev :=
  { machineOf cfg41 Examples.Paxos.step (invariantsOf cfg41) true with
    provedSymmetry := some "Examples.PaxosSymmetric.paxosSym41_symmetry" }

def paxosPlain41 : Machine St Ev := machineOf cfg41 Examples.Paxos.step (invariantsOf cfg41) false

/-- 2 nodes, 2 proposers, no timeouts: every invariant, agreement included. -/
def paxosTwoProposers : Machine St Ev :=
  machineOf cfg22 Examples.Paxos.step (invariantsOf cfg22) false

/-- The same bounds with the proposer ignoring the highest accepted value
(`stepOwnValue`): `agreement` must fail. -/
@[leanto_machine] def paxosTwoProposersOwnValue : Machine St Ev :=
  machineOf cfg22 Examples.Explore.PaxosMutant.stepOwnValue [⟨"agreement", agreementInv⟩] false

/-- 3 nodes, 2 proposers, no timeouts (not tagged: its state space is far
beyond a lane; see the module doc): only the one acceptor-only node, so no
reduction. -/
def paxosThreeTwo : Machine St Ev :=
  machineOf cfg32 Examples.Paxos.step (invariantsOf cfg32) true

/-! ## The symmetry, proved for `paxosSym31` on reachable states

The permutations of the acceptor-only nodes (here: swapping nodes 1 and 2,
proposer 0 fixed) commute with `paxosSym31`'s step, preserve its invariants
and `settled` (timeouts, which `mapSt` does not touch), and `canonOf` picks
the same representative throughout each orbit. That is
`Machine.IsSymmetryOn` with `Good := Reachable`, proved below.

The obligations are discharged over the plain machine's visited set
(`paxosPlain31.bfs.visitedList`, 6226 states): `sym31Checks` is one decidable
check of every obligation at every visited state, discharged once by
`native_decide` (compiler-trusted, like the machine certificates). Every
reachable state is in that list (`checkCertificate_sound` applied to
`paxosPlain31_checkCert`), so the
checks cover every `Good` state; nothing is assumed from the runtime audit.
(This enumeration is the cross-check; the analytic proof that replaces
it is at the end of this file.)

The unrestricted `Machine.IsSymmetry (canonOf (group cfg31))` is false, and
`paxosSym31_not_isSymmetry` proves it: the ill-formed state `bad31` (an
acceptor that accepted ballot `1.1` under promise `1.2`) satisfies every
invariant, but its canonical form `mapSt [0,2,1] bad31` breaks
`acceptedWithinPromise` (the swap reverses the two ballots), so `inv_iff`
cannot hold for the pair `canon` itself relates. Ballots naming acceptors
never occur in reachable states, which is exactly the restriction.

The end-to-end statement is then `paxosSym31_invariants`: the quotient
certificate (`paxosSym31_certifiedBy`, by `native_decide`) plus this symmetry
proof give every invariant on every reachable state of the bounded model,
with no `symAudit` assumption. This enumeration proves only
`paxosSym31`; the analytic proof below covers every bound, `paxosSym41`
included.

This enumeration is kept only as a cross-check. The proof used for
`paxosSym31_invariants` below is the analytic one at the end of this
file (`paxosSym_symmetry`, for general bounds on the well-formedness
predicate `WF`), which also covers `paxosSym41`. -/

-- Decidable equality for events (their fields have it), giving the lawful
-- `BEq` the list-membership lemmas need.
deriving instance DecidableEq for Ev

/-- The finite checks behind `paxosSym31`'s symmetry: at every state of the
plain machine's visited set and for every acceptor permutation, the
permuted step matches, invariants and canonical form are unchanged, the
canonical form is in the orbit, the identity permutation and the swap's
involution hold; plus the initial state and the input list are fixed. -/
def sym31Checks : Bool :=
  ((group cfg31).all fun π => (mapSt π paxosPlain31.init == paxosPlain31.init) &&
    ((inputs cfg31).all fun i => (inputs cfg31).any fun j => decide (j = mapEv π i))) &&
  (paxosPlain31.bfs.visitedList.all fun s =>
    (((group cfg31).map fun π => mapSt π s).contains (canonOf (group cfg31) s)) &&
    (mapSt [0, 2, 1] (mapSt [0, 2, 1] s) == s) &&
    (mapSt [0, 1, 2] s == s) &&
    ((group cfg31).all fun π =>
      (paxosSym31.invariantsHold (mapSt π s) == paxosSym31.invariantsHold s) &&
      (canonOf (group cfg31) (mapSt π s) == canonOf (group cfg31) s) &&
      ((inputs cfg31).all fun i =>
        stepSt cfg31 Examples.Paxos.step (mapSt π s) (mapEv π i) ==
          (stepSt cfg31 Examples.Paxos.step s i).map (mapSt π))))

/-- `sym31Checks`, discharged by `native_decide` (compiler-trusted). -/
theorem sym31Checks_true : sym31Checks = true := by native_decide

/-- The components of `sym31Checks` at one visited state and permutation:
the invariant check, the canonical-form check and the step check. -/
theorem sym31_component {s : St} (hs : s ∈ paxosPlain31.bfs.visitedList)
    {π : List Nat} (hπ : π ∈ group cfg31) :
    (paxosSym31.invariantsHold (mapSt π s) == paxosSym31.invariantsHold s) = true ∧
    (canonOf (group cfg31) (mapSt π s) == canonOf (group cfg31) s) = true ∧
    (inputs cfg31).all (fun i =>
      stepSt cfg31 Examples.Paxos.step (mapSt π s) (mapEv π i) ==
        (stepSt cfg31 Examples.Paxos.step s i).map (mapSt π)) = true := by
  have h := sym31Checks_true
  simp only [sym31Checks, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨-, hstates⟩ := h
  have hπ' := (hstates s hs).2 π hπ
  exact ⟨hπ'.1.1, hπ'.1.2, List.all_eq_true.mpr hπ'.2⟩

/-- The step commutes with `mapSt π` at every visited state (hence every
reachable state), on every input. -/
theorem sym31_step_comm {s : St} (hs : s ∈ paxosPlain31.bfs.visitedList)
    {π : List Nat} (hπ : π ∈ group cfg31) {i : Ev} (hi : i ∈ inputs cfg31) :
    stepSt cfg31 Examples.Paxos.step (mapSt π s) (mapEv π i) =
      (stepSt cfg31 Examples.Paxos.step s i).map (mapSt π) :=
  eq_of_beq (List.all_eq_true.mp (sym31_component hs hπ).2.2 i hi)

/-- The invariants do not tell `s` and `mapSt π s` apart, at visited `s`. -/
theorem sym31_inv_hold {s : St} (hs : s ∈ paxosPlain31.bfs.visitedList)
    {π : List Nat} (hπ : π ∈ group cfg31) :
    paxosSym31.invariantsHold (mapSt π s) = paxosSym31.invariantsHold s :=
  beq_iff_eq.mp (sym31_component hs hπ).1

/-- `canonOf` is unchanged by `mapSt π`, at visited `s`. -/
theorem sym31_canon_inv {s : St} (hs : s ∈ paxosPlain31.bfs.visitedList)
    {π : List Nat} (hπ : π ∈ group cfg31) :
    canonOf (group cfg31) (mapSt π s) = canonOf (group cfg31) s :=
  eq_of_beq (sym31_component hs hπ).2.1

/-- `canonOf s` is in the orbit of `s`, at visited `s`. -/
theorem sym31_canon_orbit {s : St} (hs : s ∈ paxosPlain31.bfs.visitedList) :
    ∃ π ∈ group cfg31, mapSt π s = canonOf (group cfg31) s := by
  have h := sym31Checks_true
  simp only [sym31Checks, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨-, hstates⟩ := h
  obtain ⟨⟨⟨horbit, -⟩, -⟩, -⟩ := hstates s hs
  have hmem := List.contains_iff_mem.mp horbit
  simp only [List.mem_map] at hmem
  obtain ⟨π, hπ, hπeq⟩ := hmem
  exact ⟨π, hπ, hπeq⟩

/-- The swap is an involution and the identity permutation is the identity,
at visited states. -/
theorem sym31_map_invol {s : St} (hs : s ∈ paxosPlain31.bfs.visitedList) :
    mapSt [0, 2, 1] (mapSt [0, 2, 1] s) = s ∧ mapSt [0, 1, 2] s = s := by
  have h := sym31Checks_true
  simp only [sym31Checks, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨-, hstates⟩ := h
  obtain ⟨⟨⟨-, hinv⟩, hid⟩, -⟩ := hstates s hs
  exact ⟨eq_of_beq hinv, eq_of_beq hid⟩

/-- Every acceptor permutation fixes the initial state and closes the
input list. -/
theorem sym31_init_map {π : List Nat} (hπ : π ∈ group cfg31) :
    mapSt π paxosPlain31.init = paxosPlain31.init ∧
    ∀ i ∈ inputs cfg31, mapEv π i ∈ inputs cfg31 := by
  have h := sym31Checks_true
  simp only [sym31Checks, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hgs, -⟩ := h
  have hπ' := hgs π hπ
  refine ⟨eq_of_beq hπ'.1, fun i hi => ?_⟩
  obtain ⟨j, hj, hjeq⟩ := List.any_eq_true.mp (hπ'.2 i hi)
  exact of_decide_eq_true hjeq ▸ hj

/-- The only acceptor permutations of `cfg31` are the identity and the swap. -/
theorem group_cfg31_cases {π : List Nat} (hπ : π ∈ group cfg31) :
    π = [0, 1, 2] ∨ π = [0, 2, 1] := by
  have h : ∀ π ∈ group cfg31, π = [0, 1, 2] ∨ π = [0, 2, 1] := by native_decide
  exact h π hπ

/-- `paxosSym31` and `paxosPlain31` differ only in `canon`/`symAudit`, which
`Reachable` does not read. -/
theorem reachable_sym31 {s : St} :
    paxosSym31.Reachable s ↔ paxosPlain31.Reachable s := by
  constructor <;> intro hr <;> induction hr with
  | init => exact Machine.Reachable.init
  | step _ hi hstep ih => exact Machine.Reachable.step ih hi hstep

/-- The plain machine's visited list passes the certificate check
(`native_decide`, compiler-trusted like every machine certificate here).
Stated directly as `checkCertificate` (`certified` now uses the hash-set
variant, whose equality with this check needs the hash instances). -/
theorem paxosPlain31_checkCert :
    paxosPlain31.checkCertificate paxosPlain31.bfs.visitedList = true := by
  native_decide

/-- Every reachable state is in the plain machine's visited list. -/
theorem mem_visited_of_reachable {s : St} (hs : paxosPlain31.Reachable s) :
    s ∈ paxosPlain31.bfs.visitedList :=
  (paxosPlain31.checkCertificate_sound paxosPlain31_checkCert hs).1

/-- Permuting a reachable state by an acceptor permutation stays reachable
(induction on reachability, using the checked commutation). -/
theorem reachable_mapSt31 {π : List Nat} (hπ : π ∈ group cfg31) {s : St}
    (hs : paxosPlain31.Reachable s) : paxosPlain31.Reachable (mapSt π s) := by
  induction hs with
  | init =>
    rw [(sym31_init_map hπ).1]
    exact Machine.Reachable.init
  | @step s s' i hs hi hstep ih =>
    have hstep' : stepSt cfg31 Examples.Paxos.step s i = some s' := hstep
    have heq : stepSt cfg31 Examples.Paxos.step (mapSt π s) (mapEv π i) =
        some (mapSt π s') := by
      rw [sym31_step_comm (mem_visited_of_reachable hs) hπ hi, hstep']
      rfl
    exact Machine.Reachable.step ih ((sym31_init_map hπ).2 i hi) heq

/-- Related states for `paxosSym31`'s symmetry on reachable states. -/
def sym31Rel (s t : St) : Prop :=
  ∃ π ∈ group cfg31, t = mapSt π s ∧
    paxosSym31.Reachable s ∧ paxosSym31.Reachable t

/-- `canonOf (group cfg31)` is a symmetry of `paxosSym31` on reachable
states. -/
def paxosSym31_symmetry_enum :
    paxosSym31.IsSymmetryOn paxosSym31.Reachable (canonOf (group cfg31)) where
  rel := sym31Rel
  good_rel := by
    rintro s t ⟨π, -, -, hs, ht⟩
    exact ⟨hs, ht⟩
  rel_symm := by
    rintro s t ⟨π, hπ, rfl, hs, ht⟩
    have hmem := mem_visited_of_reachable (reachable_sym31.mp hs)
    obtain ⟨hinv, hid⟩ := sym31_map_invol hmem
    refine ⟨π, hπ, ?_, ht, hs⟩
    cases group_cfg31_cases hπ with
    | inl h => subst h; rw [hid]; exact hid.symm
    | inr h => subst h; exact hinv.symm
  canon_rel := by
    intro s hs
    obtain ⟨π, hπ, hπeq⟩ :=
      sym31_canon_orbit (mem_visited_of_reachable (reachable_sym31.mp hs))
    refine ⟨π, hπ, hπeq.symm, hs, ?_⟩
    rw [← hπeq]
    exact reachable_sym31.mpr (reachable_mapSt31 hπ (reachable_sym31.mp hs))
  canon_eq := by
    rintro s t ⟨π, hπ, rfl, hs, -⟩
    exact (sym31_canon_inv (mem_visited_of_reachable (reachable_sym31.mp hs)) hπ).symm
  inv_iff := by
    rintro s t ⟨π, hπ, rfl, hs, -⟩
    have hhold := sym31_inv_hold (mem_visited_of_reachable (reachable_sym31.mp hs)) hπ
    rw [← paxosSym31.invariantsHold_eq_true, ← paxosSym31.invariantsHold_eq_true, hhold]
  settled_eq := by
    rintro s t ⟨π, -, rfl, -, -⟩
    rfl
  sim := by
    rintro s t s' i ⟨π, hπ, rfl, hs, -⟩ hi hstep
    have hstep' : stepSt cfg31 Examples.Paxos.step s i = some s' := hstep
    have heq : stepSt cfg31 Examples.Paxos.step (mapSt π s) (mapEv π i) =
        some (mapSt π s') := by
      rw [sym31_step_comm (mem_visited_of_reachable (reachable_sym31.mp hs)) hπ hi, hstep']
      rfl
    refine ⟨mapEv π i, (sym31_init_map hπ).2 i hi, mapSt π s', heq, π, hπ, rfl, ?_, ?_⟩
    · exact Machine.Reachable.step hs hi hstep
    · exact reachable_sym31.mpr
        (reachable_mapSt31 hπ (reachable_sym31.mp (Machine.Reachable.step hs hi hstep)))
  good_init := Machine.Reachable.init
  good_step := fun hs hi hstep => Machine.Reachable.step hs hi hstep

/-- An ill-formed state: node 2 accepted ballot `1.1` while promising `1.2`.
Every invariant holds of it, but swapping nodes 1 and 2 breaks
`acceptedWithinPromise`. -/
def bad31 : St :=
  mkSt [Node.init 0 [0, 1, 2], Node.init 1 [0, 1, 2],
    { Node.init 2 [0, 1, 2] with promised := some ⟨1, 2⟩, accepted := some (⟨1, 1⟩, "v0") }]
    [] 0 []

/-- The unrestricted statement is false: `canonOf` relates `bad31` to
`mapSt [0,2,1] bad31`, and `acceptedWithinPromise` differs between them, so
`inv_iff` cannot hold. This is the lemma that blocks
`Machine.IsSymmetry` itself for this machine. -/
theorem paxosSym31_not_isSymmetry :
    paxosSym31.IsSymmetry (canonOf (group cfg31)) → False := by
  intro S
  have hcanon : canonOf (group cfg31) bad31 = mapSt [0, 2, 1] bad31 := by native_decide
  have hall_bad : paxosSym31.AllInvariants bad31 :=
    paxosSym31.invariantsHold_eq_true.mp (by native_decide)
  have hall_map : ¬ paxosSym31.AllInvariants (mapSt [0, 2, 1] bad31) := by
    intro hbad
    have hb : paxosSym31.invariantsHold (mapSt [0, 2, 1] bad31) = true :=
      paxosSym31.invariantsHold_eq_true.mpr hbad
    have hfalse : paxosSym31.invariantsHold (mapSt [0, 2, 1] bad31) = false := by
      native_decide
    rw [hfalse] at hb
    exact Bool.false_ne_true hb
  have h := S.inv_iff (S.canon_rel bad31)
  rw [hcanon] at h
  exact hall_map (h.mp hall_bad)

/-- The quotient machine's certificate, discharged by `native_decide`
(compiler-trusted, like every machine certificate here). -/
theorem paxosSym31_certifiedBy :
    paxosSym31.certifiedBy (canonOf (group cfg31)) = true := by native_decide

/-- Every invariant holds on every reachable state of `paxosSym31`'s bounded
model (3 nodes, 1 proposer, 0 timeouts; inputs from `paxosSym31.inputs`
only): the quotient certificate plus the proved symmetry, with no runtime
audit. -/
theorem paxosSym31_invariants_enum {s : St} (hr : paxosSym31.Reachable s) :
    paxosSym31.AllInvariants s :=
  paxosSym31.invariant_of_certifiedBy_on paxosSym31_symmetry_enum paxosSym31_certifiedBy hr

/-! ## Permutations of node ids -/

/-- `π` permutes `range cfg.nodes` and fixes every proposer id. -/
def IsPerm (cfg : Cfg) (π : List Nat) : Prop :=
  π.Perm (List.range cfg.nodes) ∧ ∀ i < cfg.proposers, img π i = i

theorem img_eq_getElem {π : List Nat} {i : Nat} (h : i < π.length) :
    img π i = π[i]'h := by
  simp [img, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem IsPerm.length_eq {cfg : Cfg} {π : List Nat} (h : IsPerm cfg π) :
    π.length = cfg.nodes := by
  have := h.1.length_eq
  simpa using this

theorem IsPerm.nodup {cfg : Cfg} {π : List Nat} (h : IsPerm cfg π) : π.Nodup :=
  (List.nodup_range).perm h.1.symm

/-- A map that is injective on a nodup list is nodup. -/
theorem nodup_map_on' {α β : Type} (f : α → β) (l : List α) (hl : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hne, hxs⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      simp only [List.mem_map] at hmem
      obtain ⟨y, hy, hxy⟩ := hmem
      have : x = y := hinj x (List.mem_cons_self) y (List.mem_cons_of_mem x hy) hxy.symm
      exact hne (this ▸ hy)
    · exact ih hxs (fun a ha b hb hab =>
        hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab)

theorem IsPerm.mem_iff {cfg : Cfg} {π : List Nat} (h : IsPerm cfg π) {x : Nat} :
    x ∈ π ↔ x < cfg.nodes := by
  rw [h.1.mem_iff]
  exact List.mem_range

theorem IsPerm.img_lt {cfg : Cfg} {π : List Nat} (h : IsPerm cfg π) {i : Nat}
    (hi : i < cfg.nodes) : img π i < cfg.nodes := by
  have hlen : i < π.length := h.length_eq.symm ▸ hi
  rw [img_eq_getElem hlen]
  exact (h.mem_iff).1 (List.getElem_mem hlen)

theorem img_injective {cfg : Cfg} {π : List Nat} (h : IsPerm cfg π) :
    Function.Injective (img π) := by
  intro a b hab
  have hlen := h.length_eq
  by_cases ha : a < cfg.nodes
  · by_cases hb : b < cfg.nodes
    · rw [img_eq_getElem (hlen.symm ▸ ha), img_eq_getElem (hlen.symm ▸ hb)] at hab
      exact h.nodup.getElem_inj.1 hab
    · have h1 : img π a < cfg.nodes := h.img_lt ha
      have h2 : img π b = b := by
        simp [img, List.getD_eq_getElem?_getD,
          show π[b]? = none from List.getElem?_eq_none (by omega)]
      omega
  · by_cases hb : b < cfg.nodes
    · have h1 : img π b < cfg.nodes := h.img_lt hb
      have h2 : img π a = a := by
        simp [img, List.getD_eq_getElem?_getD,
          show π[a]? = none from List.getElem?_eq_none (by omega)]
      omega
    · have h1 : img π a = a := by
        simp [img, List.getD_eq_getElem?_getD,
          show π[a]? = none from List.getElem?_eq_none (by omega)]
      have h2 : img π b = b := by
        simp [img, List.getD_eq_getElem?_getD,
          show π[b]? = none from List.getElem?_eq_none (by omega)]
      omega

theorem IsPerm.img_idxOf {cfg : Cfg} {π : List Nat} (h : IsPerm cfg π) {j : Nat}
    (hj : j < cfg.nodes) : img π (π.idxOf j) = j := by
  have hlen := h.length_eq
  have hmem : j ∈ π := (h.mem_iff).2 hj
  have hlt : π.idxOf j < π.length := List.idxOf_lt_length_of_mem hmem
  rw [img_eq_getElem hlt]
  exact List.getElem_idxOf hlt

theorem IsPerm.idxOf_img {cfg : Cfg} {π : List Nat} (h : IsPerm cfg π) {i : Nat}
    (hi : i < cfg.nodes) : π.idxOf (img π i) = i := by
  have hlen : i < π.length := h.length_eq.symm ▸ hi
  rw [img_eq_getElem hlen]
  exact h.nodup.idxOf_getElem i hlen

theorem IsPerm.idxOf_lt {cfg : Cfg} {π : List Nat} (h : IsPerm cfg π) {j : Nat}
    (hj : j < cfg.nodes) : π.idxOf j < cfg.nodes := by
  have hmem : j ∈ π := (h.mem_iff).2 hj
  have hlt := List.idxOf_lt_length_of_mem hmem
  have hlen := h.length_eq
  omega

theorem IsPerm.idxOf_eq_of_getElem {cfg : Cfg} {π : List Nat} (h : IsPerm cfg π)
    {k j : Nat} (hk : k < cfg.nodes) (hjk : π[k]'(h.length_eq.symm ▸ hk) = j) :
    π.idxOf j = k := by
  rw [← hjk]
  exact h.nodup.idxOf_getElem k _

/-- Composition of permutations as lists: `compList cfg σ π` sends `i` to
`img σ (img π i)`. -/
def compList (cfg : Cfg) (σ π : List Nat) : List Nat :=
  (List.range cfg.nodes).map fun i => img σ (img π i)

theorem img_compList {cfg : Cfg} {σ π : List Nat} {i : Nat} (hi : i < cfg.nodes) :
    img (compList cfg σ π) i = img σ (img π i) := by
  have hlen : i < (compList cfg σ π).length := by simp [compList, hi]
  rw [img_eq_getElem hlen]
  simp [compList]

theorem map_img_perm_range {cfg : Cfg} {π : List Nat} (h : IsPerm cfg π) :
    ((List.range cfg.nodes).map (img π)).Perm (List.range cfg.nodes) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro x
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact h.img_lt hi
    · intro hx
      exact ⟨π.idxOf x, h.idxOf_lt hx, h.img_idxOf hx⟩
  · -- nodup of the map
    apply nodup_map_on' _ _ List.nodup_range
    intro i hi j hj hij
    simp only [List.mem_range] at hi hj
    exact img_injective h hij
  · exact List.nodup_range

theorem IsPerm_compList {cfg : Cfg} (hPN : cfg.proposers ≤ cfg.nodes)
    {σ π : List Nat} (hσ : IsPerm cfg σ) (hπ : IsPerm cfg π) :
    IsPerm cfg (compList cfg σ π) := by
  constructor
  · have h1 : ((List.range cfg.nodes).map (img π)).Perm (List.range cfg.nodes) :=
      map_img_perm_range hπ
    have h2 : (((List.range cfg.nodes).map (img π)).map (img σ)).Perm
        ((List.range cfg.nodes).map (img π)) := by
      rw [List.perm_ext_iff_of_nodup]
      · intro x
        simp only [List.mem_map, List.mem_range]
        constructor
        · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨π.idxOf (img σ (img π i)),
            hπ.idxOf_lt (hσ.img_lt (hπ.img_lt hi)),
            hπ.img_idxOf (hσ.img_lt (hπ.img_lt hi))⟩
        · rintro ⟨i, hi, rfl⟩
          refine ⟨img π (π.idxOf (σ.idxOf (img π i))),
            ⟨π.idxOf (σ.idxOf (img π i)), hπ.idxOf_lt (hσ.idxOf_lt (hπ.img_lt hi)), rfl⟩, ?_⟩
          rw [hπ.img_idxOf (hσ.idxOf_lt (hπ.img_lt hi)), hσ.img_idxOf (hπ.img_lt hi)]
      · exact nodup_map_on' _ _ (nodup_map_on' _ _ List.nodup_range
          (fun i _ j _ hij => img_injective hπ hij))
          (fun i _ j _ hij => img_injective hσ hij)
      · apply nodup_map_on' _ _ List.nodup_range
        intro i _ j _ hij
        exact img_injective hπ hij
    have hmap : (compList cfg σ π) =
        ((List.range cfg.nodes).map (img π)).map (img σ) := by
      simp [compList, List.map_map]
    rw [hmap]
    exact h2.trans h1
  · intro i hi
    rw [img_compList (Nat.lt_of_lt_of_le hi hPN), hπ.2 i hi, hσ.2 i hi]

/-- The inverse permutation list. -/
def invList (cfg : Cfg) (π : List Nat) : List Nat :=
  (List.range cfg.nodes).map fun j => π.idxOf j

theorem img_invList {cfg : Cfg} {π : List Nat} {j : Nat} (hj : j < cfg.nodes) :
    img (invList cfg π) j = π.idxOf j := by
  have hlen : j < (invList cfg π).length := by simp [invList, hj]
  rw [img_eq_getElem hlen]
  simp [invList]

theorem IsPerm_invList {cfg : Cfg} (hPN : cfg.proposers ≤ cfg.nodes) {π : List Nat}
    (hπ : IsPerm cfg π) : IsPerm cfg (invList cfg π) := by
  constructor
  · rw [List.perm_ext_iff_of_nodup]
    · intro x
      simp only [invList, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hπ.idxOf_lt hj
      · intro hx
        exact ⟨img π x, hπ.img_lt hx, hπ.idxOf_img hx⟩
    · apply nodup_map_on' _ _ List.nodup_range
      intro i hi j hj hij
      simp only [List.mem_range] at hi hj
      have := congrArg (img π) hij
      rw [hπ.img_idxOf hi, hπ.img_idxOf hj] at this
      exact this
    · exact List.nodup_range
  · intro i hi
    rw [img_invList (Nat.lt_of_lt_of_le hi hPN)]
    have : π.idxOf (img π i) = i := hπ.idxOf_img (Nat.lt_of_lt_of_le hi hPN)
    rwa [hπ.2 i hi] at this

theorem compList_invList {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) :
    compList cfg (invList cfg π) π = List.range cfg.nodes := by
  apply List.ext_getElem
  · simp [compList]
  · intro i hi1 hi2
    have hi : i < cfg.nodes := by
      have := hi1
      simp [compList] at this
      exact this
    calc (compList cfg (invList cfg π) π)[i]'hi1
        = img (compList cfg (invList cfg π) π) i := (img_eq_getElem hi1).symm
      _ = img (invList cfg π) (img π i) := img_compList hi
      _ = π.idxOf (img π i) := img_invList (hπ.img_lt hi)
      _ = i := hπ.idxOf_img hi
      _ = (List.range cfg.nodes)[i]'hi2 := by simp

theorem img_range {n i : Nat} (hi : i < n) : img (List.range n) i = i := by
  have hlen : i < (List.range n).length := by simp [hi]
  rw [img_eq_getElem hlen]
  simp

theorem isPerm_range (cfg : Cfg) (hPN : cfg.proposers ≤ cfg.nodes) :
    IsPerm cfg (List.range cfg.nodes) :=
  ⟨List.Perm.refl _, fun i hi => img_range (Nat.lt_of_lt_of_le hi hPN)⟩

/-- Two lists with the same count of every element are permutations. -/
theorem perm_of_count_eq {l₁ l₂ : List Nat}
    (h : ∀ a, List.count a l₁ = List.count a l₂) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.refl []
    | cons b t =>
      have hb := h b
      simp at hb
  | cons a xs ih =>
    have ha : a ∈ l₂ := by
      rw [← List.count_pos_iff]
      have := h a
      rw [List.count_cons_self] at this
      omega
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    have h' : ∀ b, List.count b xs = List.count b (s ++ t) := by
      intro b
      have hb := h b
      simp only [List.count_cons, List.count_append] at hb
      by_cases hba : a == b <;> simp [hba] at hb ⊢ <;> omega
    exact ((List.Perm.cons a (ih h')).trans List.perm_middle.symm)

theorem perm_perms {l p : List Nat} (h : p ∈ perms l) : p.Perm l := by
  induction l generalizing p with
  | nil =>
    simp [perms] at h
    rw [h]
  | cons x xs ih =>
    simp only [perms, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨q, hq, k, -, rfl⟩ := h
    have hqperm : q.Perm xs := ih hq
    have hmid : (q.take k ++ x :: q.drop k).Perm (x :: q) := by
      have h0 := @List.perm_middle Nat x (q.take k) (q.drop k)
      rwa [List.take_append_drop] at h0
    exact hmid.trans (hqperm.cons x)

theorem mem_perms_of_perm {l p : List Nat} (h : p.Perm l) : p ∈ perms l := by
  induction l generalizing p with
  | nil =>
    have : p = [] := List.Perm.eq_nil h
    simp [perms, this]
  | cons x xs ih =>
    have hx : x ∈ p := h.mem_iff.mpr (List.mem_cons_self)
    obtain ⟨u, v, huv⟩ := List.append_of_mem hx
    have h1 : (u ++ v).Perm xs := by
      have h2 : (x :: (u ++ v)).Perm (x :: xs) := by
        rw [huv] at h
        exact List.perm_middle.symm.trans h
      exact h2.cons_inv
    have hmem := ih h1
    have htake : (u ++ v).take u.length = u := by simp
    have hdrop : (u ++ v).drop u.length = v := by simp
    simp only [perms, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨u ++ v, hmem, u.length, ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · simp only [htake, hdrop]
      exact huv.symm

theorem isPerm_of_mem_group {cfg : Cfg} (hPN : cfg.proposers ≤ cfg.nodes)
    {π : List Nat} (h : π ∈ group cfg) : IsPerm cfg π := by
  simp only [group, List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  constructor
  · have hperm : (List.range cfg.proposers ++ q).Perm
        (List.range cfg.proposers ++ (List.range cfg.nodes).drop cfg.proposers) :=
      List.Perm.append_left _ (perm_perms hq)
    refine hperm.trans ?_
    have htake : (List.range cfg.nodes).take cfg.proposers = List.range cfg.proposers := by
      simp [List.take_range, Nat.min_eq_left hPN]
    rw [← htake, List.take_append_drop]
  · intro i hi
    have hlen : i < (List.range cfg.proposers ++ q).length := by
      simp only [List.length_append, List.length_range]
      omega
    rw [img_eq_getElem hlen, List.getElem_append_left (by simp [hi])]
    simp

theorem mem_group_of_isPerm {cfg : Cfg} (hPN : cfg.proposers ≤ cfg.nodes)
    {π : List Nat} (h : IsPerm cfg π) : π ∈ group cfg := by
  have hlen : π.length = cfg.nodes := h.length_eq
  have htake : π.take cfg.proposers = List.range cfg.proposers := by
    apply List.ext_getElem
    · simp [hlen, Nat.min_eq_left hPN]
    · intro i hi1 hi2
      have hiP : i < cfg.proposers := by
        have h1 := hi1
        simp only [List.length_take, hlen, Nat.min_eq_left hPN] at h1
        exact h1
      have hi : i < π.length := by omega
      calc (π.take cfg.proposers)[i]'hi1 = π[i]'hi := List.getElem_take ..
        _ = img π i := (img_eq_getElem hi).symm
        _ = i := h.2 i hiP
        _ = (List.range cfg.proposers)[i]'hi2 := (List.getElem_range hi2).symm
  have hsplit : π = List.range cfg.proposers ++ π.drop cfg.proposers := by
    rw [← htake, List.take_append_drop]
  have hdrop : (π.drop cfg.proposers).Perm ((List.range cfg.nodes).drop cfg.proposers) := by
    apply List.Perm.drop h.1
    rw [htake]
    simp [List.take_range, Nat.min_eq_left hPN]
  simp only [group, List.mem_map]
  exact ⟨π.drop cfg.proposers, mem_perms_of_perm hdrop, hsplit.symm⟩

theorem group_nonempty {cfg : Cfg} (hPN : cfg.proposers ≤ cfg.nodes) :
    ∃ π, π ∈ group cfg :=
  ⟨List.range cfg.nodes, mem_group_of_isPerm hPN (isPerm_range cfg hPN)⟩

/-! ## Well-formedness -/

/-- Every ballot in a message belongs to a proposer. -/
def msgBallotsLt (P : Nat) : Msg → Prop
  | .prepare b => b.node < P
  | .promise b acc => b.node < P ∧ ∀ b' v, acc = some (b', v) → b'.node < P
  | .nack b p => b.node < P ∧ p.node < P
  | .accept b _ => b.node < P
  | .accepted b => b.node < P
  | .decided _ => True

/-- A packet between nodes of the machine, carrying proposer ballots. -/
def packetWF (cfg : Cfg) (p : Packet) : Prop :=
  p.src < cfg.nodes ∧ p.dst < cfg.nodes ∧ msgBallotsLt cfg.proposers p.msg

theorem mapBallot_of_img_id {π : List Nat} {b : Ballot}
    (h : img π b.node = b.node) : mapBallot π b = b := by
  cases b
  simp [mapBallot, h]

theorem mapBallot_fix {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) {b : Ballot}
    (hb : b.node < cfg.proposers) : mapBallot π b = b :=
  mapBallot_of_img_id (hπ.2 b.node hb)

theorem mapAcc_fix {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    {acc : Option (Ballot × Value)}
    (hacc : ∀ b v, acc = some (b, v) → b.node < cfg.proposers) : mapAcc π acc = acc := by
  cases acc with
  | none => rfl
  | some a =>
    obtain ⟨b, v⟩ := a
    have hb : b.node < cfg.proposers := hacc b v rfl
    simp [mapAcc, mapBallot_fix hπ hb]

theorem mapMsg_fix {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) {m : Msg}
    (hm : msgBallotsLt cfg.proposers m) : mapMsg π m = m := by
  cases m with
  | prepare b => simp [mapMsg, mapBallot_fix hπ hm]
  | promise b acc =>
    obtain ⟨hb, hacc⟩ := hm
    simp [mapMsg, mapBallot_fix hπ hb, mapAcc_fix hπ hacc]
  | nack b p =>
    obtain ⟨hb, hp⟩ := hm
    simp [mapMsg, mapBallot_fix hπ hb, mapBallot_fix hπ hp]
  | accept b v => simp [mapMsg, mapBallot_fix hπ hm]
  | accepted b => simp [mapMsg, mapBallot_fix hπ hm]
  | decided v => rfl

theorem packetWF_mapPacket {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    {p : Packet} (hp : packetWF cfg p) : packetWF cfg (mapPacket π p) := by
  obtain ⟨hsrc, hdst, hmsg⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · show img π p.src < cfg.nodes
    exact hπ.img_lt hsrc
  · show img π p.dst < cfg.nodes
    exact hπ.img_lt hdst
  · show msgBallotsLt cfg.proposers (mapMsg π p.msg)
    rw [mapMsg_fix hπ hmsg]
    exact hmsg

theorem mapBallot_injective {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) :
    Function.Injective (mapBallot π) := by
  intro a b h
  obtain ⟨ar, an⟩ := a
  obtain ⟨br, bn⟩ := b
  simp only [mapBallot, Ballot.mk.injEq] at h
  have hn : an = bn := img_injective hπ h.2
  simp [h.1, hn]

theorem mapAcc_injective {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) :
    Function.Injective (mapAcc π) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some x => simp [mapAcc] at h
  | some x =>
    cases b with
    | none => simp [mapAcc] at h
    | some y =>
      obtain ⟨xb, xv⟩ := x
      obtain ⟨yb, yv⟩ := y
      simp only [mapAcc, Option.some.injEq, Prod.mk.injEq] at h
      simp [mapBallot_injective hπ h.1, h.2]

theorem mapMsg_injective {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) :
    Function.Injective (mapMsg π) := by
  intro a b h
  cases a <;> cases b <;> simp only [mapMsg] at h
  all_goals
    solve
      | (exfalso; injection h)
      | (injection h; congr 1 <;> first
          | exact mapBallot_injective hπ (by assumption)
          | exact mapAcc_injective hπ (by assumption)
          | assumption)

theorem mapPacket_injective {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) :
    Function.Injective (mapPacket π) := by
  intro a b h
  obtain ⟨as, ad, am⟩ := a
  obtain ⟨bs, bd, bm⟩ := b
  simp only [mapPacket, Packet.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hs : as = bs := img_injective hπ h1
  have hd : ad = bd := img_injective hπ h2
  have hm : am = bm := mapMsg_injective hπ h3
  simp [hs, hd, hm]

/-- A node well-formed at position `j`. The ballot/proposal conditions are
what keep proposer ballots (and only they) in every ballot field, so a
permutation of acceptors fixes them all. -/
def nodeWF (cfg : Cfg) (j : Nat) (n : Node) : Prop :=
  n.id = j ∧ n.peers = List.range cfg.nodes ∧ n.ballot.node = n.id ∧
  (∀ b, n.promised = some b → b.node < cfg.proposers) ∧
  (∀ b v, n.accepted = some (b, v) → b.node < cfg.proposers) ∧
  (∀ e ∈ n.promises, e.1 < cfg.nodes ∧
    ∀ b v, e.2 = some (b, v) → b.node < cfg.proposers) ∧
  (∀ a ∈ n.acks, a < cfg.nodes) ∧
  (n.proposal.isSome → n.id < cfg.proposers) ∧
  ((n.phase = .preparing ∨ ∃ v, n.phase = .accepting v) → n.proposal.isSome)

/-- Well-formedness for the symmetry: node ids match positions, peers are
the full range, packets are within bounds carrying proposer ballots, and
the state is in canonical (`mkSt`/`canonPackets`) form. `mapNode` leaves
`peers` alone, so `peers = range nodes` is essential (the `bad31`
counterexample to the unrestricted statement has acceptor ballots, which
the ballot conditions exclude). -/
def WF (cfg : Cfg) (s : St) : Prop :=
  s.nodes.length = cfg.nodes ∧
  (∀ j n, s.nodes[j]? = some n → nodeWF cfg j n) ∧
  (∀ p ∈ s.sent, packetWF cfg p) ∧
  CanonSt s ∧ s.sent = canonPackets s.sent

theorem getElem_eq_getD {α : Type} {l : List α} {i : Nat} (h : i < l.length) (d : α) :
    l[i]'h = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem getD_map_range {α : Type} (f : Nat → α) (d : α) (n i : Nat) :
    ((List.range n).map f).getD i d = if i < n then f i else d := by
  by_cases hi : i < n <;> simp [List.getD_eq_getElem?_getD, hi]

theorem map_congr_mem {α β : Type} {f g : α → β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h x (List.mem_cons_self),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))⟩

theorem canonPackets_eq_of_mem {l₁ l₂ : List Packet}
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : canonPackets l₁ = canonPackets l₂ := by
  rw [canonPackets_eq, canonPackets_eq]
  exact Examples.CanonSim.canonBy_eq_of_mem_iff packetKey (fun a b => packetKey_inj) h

theorem canonPackets_idem (l : List Packet) : canonPackets (canonPackets l) = canonPackets l :=
  canonPackets_eq_of_mem (fun x => canonPackets_mem)

theorem nodeWF_mapNode {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) {k : Nat}
    (hk : k < cfg.nodes) {n : Node} (hwf : nodeWF cfg k n) :
    nodeWF cfg (img π k) (mapNode π n) := by
  obtain ⟨hid, hpeers, hbal, hprom, hacc, hpromises, hacks, hprop, hphase⟩ := hwf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mapNode, hid]
  · simp [mapNode, hpeers]
  · simp [mapNode, mapBallot, hbal, hid]
  · intro b hb
    have hb2 : (n.promised.map (mapBallot π)) = some b := hb
    simp only [Option.map_eq_some_iff] at hb2
    obtain ⟨b0, hb0, rfl⟩ := hb2
    have hbP : b0.node < cfg.proposers := hprom b0 hb0
    simp [mapBallot, hπ.2 b0.node hbP, hbP]
  · intro b v hb
    have hb2 : mapAcc π n.accepted = some (b, v) := hb
    cases haccn : n.accepted with
    | none => simp [haccn, mapAcc] at hb2
    | some a =>
      obtain ⟨b0, v0⟩ := a
      simp [haccn, mapAcc] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      have hbP : b0.node < cfg.proposers := hacc b0 v0 haccn
      simp [mapBallot, hπ.2 b0.node hbP, hbP]
  · intro e he
    simp only [mapNode, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    obtain ⟨src, acc⟩ := e0
    obtain ⟨hsrc, hacc2⟩ := hpromises (src, acc) he0
    refine ⟨?_, ?_⟩
    · show img π src < cfg.nodes
      exact hπ.img_lt hsrc
    · intro b v hb
      cases acc with
      | none => simp [mapAcc] at hb
      | some a =>
        obtain ⟨b0, v0⟩ := a
        simp [mapAcc] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have hbP : b0.node < cfg.proposers := hacc2 b0 v0 rfl
        simp [mapBallot, hπ.2 b0.node hbP, hbP]
  · intro a ha
    simp only [mapNode, List.mem_map] at ha
    obtain ⟨a0, ha0, rfl⟩ := ha
    exact hπ.img_lt (hacks a0 ha0)
  · intro hsome
    have hsome2 : n.proposal.isSome = true := hsome
    have hkP : k < cfg.proposers := by
      have h2 : n.id < cfg.proposers := hprop hsome2
      rw [hid] at h2
      exact h2
    simp [mapNode, hid, hπ.2 k hkP, hkP]
  · intro hph
    simp only [mapNode] at hph ⊢
    exact hphase hph

theorem mapNode_id_of {cfg : Cfg} {τ : List Nat} (hPN : cfg.proposers ≤ cfg.nodes)
    (himg : ∀ i < cfg.nodes, img τ i = i) {j : Nat} (hj : j < cfg.nodes) {n : Node}
    (hwf : nodeWF cfg j n) : mapNode τ n = n := by
  obtain ⟨hid, hpeers, hbal, hprom, hacc, hpromises, hacks, -, -⟩ := hwf
  have hidN : n.id < cfg.nodes := by rw [hid]; exact hj
  have hballot : mapBallot τ n.ballot = n.ballot :=
    mapBallot_of_img_id (by rw [hbal]; exact himg n.id hidN)
  have hpromisesEq : n.promises.map (fun (src, acc) => (img τ src, mapAcc τ acc)) =
      n.promises := by
    refine (map_congr_mem ?_).trans (List.map_id _)
    intro e he
    obtain ⟨src, acc⟩ := e
    obtain ⟨hsrc, hacc2⟩ := hpromises (src, acc) he
    have haccEq : mapAcc τ acc = acc := by
      cases acc with
      | none => rfl
      | some a =>
        obtain ⟨b, v⟩ := a
        have hbP : b.node < cfg.proposers := hacc2 b v rfl
        simp [mapAcc, mapBallot_of_img_id (himg b.node (Nat.lt_of_lt_of_le hbP hPN))]
    simp [himg src hsrc, haccEq]
  have hacksEq : n.acks.map (img τ) = n.acks :=
    (map_congr_mem (fun a ha => himg a (hacks a ha))).trans (List.map_id _)
  have hpromisedEq : n.promised.map (mapBallot τ) = n.promised := by
    cases hp : n.promised with
    | none => simp
    | some b =>
      have hbP : b.node < cfg.proposers := hprom b hp
      simp [mapBallot_of_img_id (himg b.node (Nat.lt_of_lt_of_le hbP hPN))]
  have hacceptedEq : mapAcc τ n.accepted = n.accepted := by
    cases ha : n.accepted with
    | none => rfl
    | some a =>
      obtain ⟨b, v⟩ := a
      have hbP : b.node < cfg.proposers := hacc b v ha
      simp [mapAcc, mapBallot_of_img_id (himg b.node (Nat.lt_of_lt_of_le hbP hPN))]
  simp [mapNode, himg n.id hidN, hballot, hpromisesEq, hacksEq, hpromisedEq, hacceptedEq]

theorem mapNode_comp {cfg : Cfg} (hPN : cfg.proposers ≤ cfg.nodes)
    {σ π : List Nat} (hσ : IsPerm cfg σ) (hπ : IsPerm cfg π) {j : Nat}
    (hj : j < cfg.nodes) {n : Node} (hwf : nodeWF cfg j n) :
    mapNode σ (mapNode π n) = mapNode (compList cfg σ π) n := by
  have hcomp : IsPerm cfg (compList cfg σ π) := IsPerm_compList hPN hσ hπ
  obtain ⟨hid, -, hbal, hprom, hacc, hpromises, hacks, -, -⟩ := hwf
  have hidN : n.id < cfg.nodes := by rw [hid]; exact hj
  have hballotN : n.ballot.node < cfg.nodes := by rw [hbal, hid]; exact hj
  have hpromisesEq :
      (n.promises.map (fun (src, acc) => (img π src, mapAcc π acc))).map
        (fun (src, acc) => (img σ src, mapAcc σ acc)) =
      n.promises.map (fun (src, acc) => (img (compList cfg σ π) src,
        mapAcc (compList cfg σ π) acc)) := by
    rw [List.map_map]
    apply map_congr_mem
    intro e he
    obtain ⟨src, acc⟩ := e
    obtain ⟨hsrc, hacc2⟩ := hpromises (src, acc) he
    have haccEq : mapAcc σ (mapAcc π acc) = mapAcc (compList cfg σ π) acc := by
      cases acc with
      | none => rfl
      | some a =>
        obtain ⟨b, v⟩ := a
        have hbP : b.node < cfg.proposers := hacc2 b v rfl
        simp [mapAcc, mapBallot_fix hπ hbP, mapBallot_fix hσ hbP, mapBallot_fix hcomp hbP]
    simp [Function.comp_apply, img_compList hsrc, haccEq]
  have hacksEq : (n.acks.map (img π)).map (img σ) =
      n.acks.map (img (compList cfg σ π)) := by
    rw [List.map_map]
    exact map_congr_mem (fun a ha => (img_compList (hacks a ha)).symm)
  have hpromisedEq :
      (n.promised.map (mapBallot π)).map (mapBallot σ) =
      n.promised.map (mapBallot (compList cfg σ π)) := by
    cases hp : n.promised with
    | none => simp
    | some b =>
      have hbP : b.node < cfg.proposers := hprom b hp
      simp [mapBallot_fix hπ hbP, mapBallot_fix hσ hbP, mapBallot_fix hcomp hbP]
  have hacceptedEq :
      mapAcc σ (mapAcc π n.accepted) = mapAcc (compList cfg σ π) n.accepted := by
    cases ha : n.accepted with
    | none => rfl
    | some a =>
      obtain ⟨b, v⟩ := a
      have hbP : b.node < cfg.proposers := hacc b v ha
      simp [mapAcc, mapBallot_fix hπ hbP, mapBallot_fix hσ hbP, mapBallot_fix hcomp hbP]
  have hballotEq : mapBallot σ (mapBallot π n.ballot) =
      mapBallot (compList cfg σ π) n.ballot := by
    cases hb : n.ballot with
    | mk r node =>
      have hnodeN : node < cfg.nodes := by
        have h1 : n.ballot.node = node := by rw [hb]
        rw [← h1]
        exact hballotN
      simp [mapBallot, img_compList hnodeN]
  simp [mapNode, img_compList hidN, hpromisesEq, hacksEq, hpromisedEq, hacceptedEq,
    hballotEq]

theorem mapSt_nodes_eq (π : List Nat) (s : St) :
    (mapSt π s).nodes = (List.range s.nodes.length).map
      (fun j => mapNode π (s.nodes.getD (π.idxOf j) (Node.init 0 []))) := rfl

theorem mapSt_sent_eq (π : List Nat) (s : St) :
    (mapSt π s).sent = canonPackets (s.sent.map (mapPacket π)) := rfl

theorem mapSt_nodes_getD {cfg : Cfg} {π : List Nat} {s : St} (hs : WF cfg s) {j : Nat}
    (hj : j < cfg.nodes) (d : Node) :
    (mapSt π s).nodes.getD j d =
      mapNode π (s.nodes.getD (π.idxOf j) (Node.init 0 [])) := by
  have hjl : j < s.nodes.length := by
    have := hs.1
    omega
  rw [mapSt_nodes_eq, getD_map_range, if_pos hjl]

theorem mem_mapSt_nodes {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) {s : St}
    (hs : WF cfg s) {x : Node} :
    x ∈ (mapSt π s).nodes ↔ ∃ n ∈ s.nodes, x = mapNode π n := by
  have hlen : s.nodes.length = cfg.nodes := hs.1
  constructor
  · intro hx
    rw [mapSt_nodes_eq] at hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hjlen, hjx⟩ := hx
    have hj : j < cfg.nodes := by omega
    refine ⟨s.nodes.getD (π.idxOf j) (Node.init 0 []), ?_, hjx.symm⟩
    have hk : π.idxOf j < s.nodes.length := by
      have := hπ.idxOf_lt hj
      omega
    rw [← getElem_eq_getD hk]
    exact List.getElem_mem hk
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨k, hk, hnk⟩ := List.mem_iff_getElem.1 hn
    have hkN : k < cfg.nodes := by omega
    rw [mapSt_nodes_eq]
    simp only [List.mem_map, List.mem_range]
    refine ⟨img π k, by have h1 := hπ.img_lt hkN; have h2 := hs.1; omega, ?_⟩
    show mapNode π (s.nodes.getD (π.idxOf (img π k)) (Node.init 0 [])) = mapNode π n
    rw [hπ.idxOf_img hkN]
    have hget : s.nodes.getD k (Node.init 0 []) = n := by
      rw [← getElem_eq_getD hk]
      exact hnk
    rw [hget]

theorem WF_mapSt {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) {s : St} (hs : WF cfg s) :
    WF cfg (mapSt π s) := by
  refine ⟨?_, ?_, ?_, canonSt_mapSt π s, ?_⟩
  · rw [mapSt_nodes_eq]
    simp [hs.1]
  · intro j nn hget
    have hlenM : (mapSt π s).nodes.length = cfg.nodes := by
      rw [mapSt_nodes_eq]
      simp [hs.1]
    by_cases hj : j < cfg.nodes
    · have hjl : j < (mapSt π s).nodes.length := by omega
      have hnn : nn = (mapSt π s).nodes[j]'hjl := by
        have h1 : (mapSt π s).nodes[j]? = some ((mapSt π s).nodes[j]'hjl) :=
          List.getElem?_eq_getElem hjl
        rw [h1] at hget
        exact (Option.some.inj hget).symm
      rw [hnn, getElem_eq_getD hjl (Node.init 0 []), mapSt_nodes_getD hs hj (Node.init 0 [])]
      have hk : π.idxOf j < s.nodes.length := by
        have h1 := hπ.idxOf_lt hj
        have h2 := hs.1
        omega
      rw [← getElem_eq_getD hk]
      have hnode := hs.2.1 (π.idxOf j) _ (List.getElem?_eq_getElem hk)
      have hmap := nodeWF_mapNode hπ (hπ.idxOf_lt hj) hnode
      rwa [hπ.img_idxOf hj] at hmap
    · have hnone : (mapSt π s).nodes[j]? = none := List.getElem?_eq_none (by omega)
      rw [hnone] at hget
      simp at hget
  · intro p hp
    rw [mapSt_sent_eq, canonPackets_mem] at hp
    simp only [List.mem_map] at hp
    obtain ⟨p0, hp0, rfl⟩ := hp
    exact packetWF_mapPacket hπ (hs.2.2.1 p0 hp0)
  · rw [mapSt_sent_eq]
    exact (canonPackets_idem _).symm

theorem mapPacket_comp {cfg : Cfg} (hPN : cfg.proposers ≤ cfg.nodes)
    {σ π : List Nat} (hσ : IsPerm cfg σ) (hπ : IsPerm cfg π) {p : Packet}
    (hp : packetWF cfg p) :
    mapPacket σ (mapPacket π p) = mapPacket (compList cfg σ π) p := by
  obtain ⟨hsrc, hdst, hmsg⟩ := hp
  have hcomp : IsPerm cfg (compList cfg σ π) := IsPerm_compList hPN hσ hπ
  cases p with | mk src dst msg =>
    cases msg with
    | prepare b =>
      simp [mapPacket, mapMsg, mapBallot_fix hπ hmsg, mapBallot_fix hσ hmsg,
        mapBallot_fix hcomp hmsg, img_compList hsrc, img_compList hdst]
    | promise b acc =>
      obtain ⟨hb, hacc⟩ := hmsg
      simp [mapPacket, mapMsg, mapBallot_fix hπ hb, mapBallot_fix hσ hb,
        mapBallot_fix hcomp hb, mapAcc_fix hπ hacc, mapAcc_fix hσ hacc,
        mapAcc_fix hcomp hacc, img_compList hsrc, img_compList hdst]
    | nack b q =>
      obtain ⟨hb, hq⟩ := hmsg
      simp [mapPacket, mapMsg, mapBallot_fix hπ hb, mapBallot_fix hσ hb,
        mapBallot_fix hcomp hb, mapBallot_fix hπ hq, mapBallot_fix hσ hq,
        mapBallot_fix hcomp hq, img_compList hsrc, img_compList hdst]
    | accept b v =>
      simp [mapPacket, mapMsg, mapBallot_fix hπ hmsg, mapBallot_fix hσ hmsg,
        mapBallot_fix hcomp hmsg, img_compList hsrc, img_compList hdst]
    | accepted b =>
      simp [mapPacket, mapMsg, mapBallot_fix hπ hmsg, mapBallot_fix hσ hmsg,
        mapBallot_fix hcomp hmsg, img_compList hsrc, img_compList hdst]
    | decided v =>
      simp [mapPacket, mapMsg, img_compList hsrc, img_compList hdst]

theorem mapSt_comp {cfg : Cfg} (hPN : cfg.proposers ≤ cfg.nodes)
    {σ π : List Nat} (hσ : IsPerm cfg σ) (hπ : IsPerm cfg π) {s : St} (hs : WF cfg s) :
    mapSt σ (mapSt π s) = mapSt (compList cfg σ π) s := by
  have hcomp : IsPerm cfg (compList cfg σ π) := IsPerm_compList hPN hσ hπ
  have hsπ : WF cfg (mapSt π s) := WF_mapSt hπ hs
  apply eq_of_canonSt_of_components (canonSt_mapSt σ _) (canonSt_mapSt _ s)
  · -- nodes
    have hlen1 : (mapSt σ (mapSt π s)).nodes.length = cfg.nodes := by
      rw [mapSt_nodes_eq]
      simp [hsπ.1]
    have hlen2 : (mapSt (compList cfg σ π) s).nodes.length = cfg.nodes := by
      rw [mapSt_nodes_eq]
      simp [hs.1]
    apply List.ext_getElem (by rw [hlen1, hlen2])
    intro j hj1 hj2
    have hj : j < cfg.nodes := by omega
    rw [getElem_eq_getD hj1 (Node.init 0 []), getElem_eq_getD hj2 (Node.init 0 []),
      mapSt_nodes_getD hsπ hj (Node.init 0 []), mapSt_nodes_getD hs hj (Node.init 0 [])]
    have hk1 : σ.idxOf j < cfg.nodes := hσ.idxOf_lt hj
    have hk2 : π.idxOf (σ.idxOf j) < cfg.nodes := hπ.idxOf_lt hk1
    have hget1 : (mapSt π s).nodes.getD (σ.idxOf j) (Node.init 0 []) =
        mapNode π (s.nodes.getD (π.idxOf (σ.idxOf j)) (Node.init 0 [])) :=
      mapSt_nodes_getD hs hk1 _
    rw [hget1]
    have hidx : (compList cfg σ π).idxOf j = π.idxOf (σ.idxOf j) := by
      apply hcomp.idxOf_eq_of_getElem hk2
      have hlenk : π.idxOf (σ.idxOf j) < (compList cfg σ π).length := by
        have := hcomp.length_eq
        omega
      rw [← img_eq_getElem hlenk, img_compList hk2, hπ.img_idxOf hk1, hσ.img_idxOf hj]
    rw [hidx]
    have hk : π.idxOf (σ.idxOf j) < s.nodes.length := by
      have := hs.1
      omega
    rw [← getElem_eq_getD hk]
    have hnode := hs.2.1 _ _ (List.getElem?_eq_getElem hk)
    exact mapNode_comp hPN hσ hπ hk2 hnode
  · -- sent
    apply canonPackets_eq_of_mem
    intro x
    simp only [mapSt_sent_eq, canonPackets_mem, List.mem_map]
    constructor
    · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, (mapPacket_comp hPN hσ hπ (hs.2.2.1 p hp)).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mapPacket π p, ⟨p, hp, rfl⟩, mapPacket_comp hPN hσ hπ (hs.2.2.1 p hp)⟩
  · rfl
  · rfl

theorem mapPacket_id_of {cfg : Cfg} {τ : List Nat} (hPN : cfg.proposers ≤ cfg.nodes)
    (himg : ∀ i < cfg.nodes, img τ i = i) {p : Packet} (hp : packetWF cfg p) :
    mapPacket τ p = p := by
  obtain ⟨hsrc, hdst, hmsg⟩ := hp
  have hfix : ∀ b : Ballot, b.node < cfg.proposers → mapBallot τ b = b :=
    fun b hb => mapBallot_of_img_id (himg b.node (Nat.lt_of_lt_of_le hb hPN))
  cases p with | mk src dst msg =>
    cases msg with
    | prepare b => simp [mapPacket, mapMsg, hfix b hmsg, himg src hsrc, himg dst hdst]
    | promise b acc =>
      obtain ⟨hb, hacc⟩ := hmsg
      have haccEq : mapAcc τ acc = acc := by
        cases acc with
        | none => rfl
        | some a =>
          obtain ⟨b0, v0⟩ := a
          simp [mapAcc, hfix b0 (hacc b0 v0 rfl)]
      simp [mapPacket, mapMsg, hfix b hb, haccEq, himg src hsrc, himg dst hdst]
    | nack b q =>
      obtain ⟨hb, hq⟩ := hmsg
      simp [mapPacket, mapMsg, hfix b hb, hfix q hq, himg src hsrc, himg dst hdst]
    | accept b v => simp [mapPacket, mapMsg, hfix b hmsg, himg src hsrc, himg dst hdst]
    | accepted b => simp [mapPacket, mapMsg, hfix b hmsg, himg src hsrc, himg dst hdst]
    | decided v => simp [mapPacket, mapMsg, himg src hsrc, himg dst hdst]

theorem mapSt_range_id {cfg : Cfg} (hPN : cfg.proposers ≤ cfg.nodes) {s : St}
    (hs : WF cfg s) : mapSt (List.range cfg.nodes) s = s := by
  apply eq_of_canonSt_of_components (canonSt_mapSt _ s) hs.2.2.2.1
  · have hlen1 : (mapSt (List.range cfg.nodes) s).nodes.length = cfg.nodes := by
      have e := congrArg List.length (mapSt_nodes_eq (List.range cfg.nodes) s)
      simp only [List.length_map, List.length_range, hs.1] at e
      exact e
    apply List.ext_getElem (by rw [hlen1, hs.1])
    intro j hj1 hj2
    have hj : j < cfg.nodes := by omega
    have hidx : (List.range cfg.nodes).idxOf j = j := by
      have h1 := List.Nodup.idxOf_getElem (xs := List.range cfg.nodes)
        List.nodup_range j (by simp [hj])
      simpa using h1
    rw [getElem_eq_getD hj1 (Node.init 0 []), getElem_eq_getD hj2 (Node.init 0 []), mapSt_nodes_getD hs hj (Node.init 0 []), hidx,
      ← getElem_eq_getD hj2]
    have hnode := hs.2.1 j _ (List.getElem?_eq_getElem hj2)
    exact mapNode_id_of hPN (fun i hi => img_range hi) hj hnode
  · show canonPackets (s.sent.map (mapPacket (List.range cfg.nodes))) = s.sent
    have hmap : s.sent.map (mapPacket (List.range cfg.nodes)) = s.sent :=
      (map_congr_mem (fun p hp => mapPacket_id_of hPN (fun i hi => img_range hi)
        (hs.2.2.1 p hp))).trans (List.map_id _)
    rw [hmap]
    exact hs.2.2.2.2.symm
  · rfl
  · rfl

theorem wf_init (cfg : Cfg) : WF cfg (ofExplore (State.init cfg)) := by
  have hnodes : (ofExplore (State.init cfg)).nodes =
      (List.range cfg.nodes).map (fun i => Node.init i (List.range cfg.nodes)) := by
    simp [ofExplore, State.init, mkSt]
  have hsent : (ofExplore (State.init cfg)).sent = [] := by
    simp [ofExplore, State.init, mkSt, canonPackets, dedupList]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hnodes]
  · intro j n hget
    rw [hnodes] at hget
    have hj : j < cfg.nodes := by
      by_cases hj : j < cfg.nodes
      · exact hj
      · exfalso
        rw [List.getElem?_eq_none (by simp; omega)] at hget
        simp at hget
    have hn : n = Node.init j (List.range cfg.nodes) := by
      have h1 : ((List.range cfg.nodes).map (fun i => Node.init i (List.range cfg.nodes)))[j]?
          = some (Node.init j (List.range cfg.nodes)) := by
        simp [hj]
      rw [h1] at hget
      exact (Option.some.inj hget).symm
    subst hn
    refine ⟨rfl, rfl, rfl, by simp [Node.init], by simp [Node.init], by simp [Node.init],
      by simp [Node.init], by simp [Node.init], by simp [Node.init]⟩
  · intro p hp
    rw [hsent] at hp
    simp at hp
  · unfold ofExplore
    exact canonSt_mkSt _ _ _ _
  · rw [hsent]
    simp [canonPackets, dedupList]

/-! ## The protocol step under `mapNode` -/

def mapProtoEv (π : List Nat) : Event → Event
  | .propose v => .propose v
  | .timeout => .timeout
  | .recv p => .recv (mapPacket π p)

theorem perm_map_img_range {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) {α : Type}
    (g : Nat → α) :
    (((List.range cfg.nodes).map (img π)).map g).Perm ((List.range cfg.nodes).map g) :=
  (map_img_perm_range hπ).map g

theorem broadcast_mapNode_perm {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    {n : Node} (hpeers : n.peers = List.range cfg.nodes) (m : Msg) :
    (broadcast (mapNode π n) (mapMsg π m)).Perm ((broadcast n m).map (mapPacket π)) := by
  have hrhs : (broadcast n m).map (mapPacket π) =
      ((List.range cfg.nodes).map (img π)).map
        (fun dst => ({ src := img π n.id, dst := dst, msg := mapMsg π m } : Packet)) := by
    simp [broadcast, hpeers, List.map_map, mapPacket, Function.comp_apply]
  rw [hrhs]
  have hlhs : broadcast (mapNode π n) (mapMsg π m) =
      (List.range cfg.nodes).map
        (fun dst => ({ src := img π n.id, dst := dst, msg := mapMsg π m } : Packet)) := by
    simp [broadcast, mapNode, hpeers]
  rw [hlhs]
  exact (perm_map_img_range hπ _).symm

theorem mapNode_promised_some {π : List Nat} {n : Node} {b : Ballot}
    (hb : mapBallot π b = b) :
    mapNode π { n with promised := some b } = { mapNode π n with promised := some b } := by
  cases n
  simp [mapNode, hb]

theorem mapNode_accepted_some {π : List Nat} {n : Node} {b : Ballot} {v : Value}
    (hb : mapBallot π b = b) :
    mapNode π { n with promised := some b, accepted := some (b, v) } =
    { mapNode π n with promised := some b, accepted := some (b, v) } := by
  cases n
  simp [mapNode, mapAcc, hb]

theorem mapNode_promises_cons {π : List Nat} {n : Node} {src : NodeId}
    {acc : Option (Ballot × Value)} {l : List (NodeId × Option (Ballot × Value))} :
    mapNode π { n with promises := (src, acc) :: l } =
    { mapNode π n with promises :=
      (img π src, mapAcc π acc) :: l.map (fun e => (img π e.1, mapAcc π e.2)) } := by
  cases n
  simp [mapNode]

theorem mapNode_promises_phase {π : List Nat} {n : Node}
    {l : List (NodeId × Option (Ballot × Value))} {v : Value} :
    mapNode π { n with promises := l, phase := .accepting v } = { mapNode π n with promises := l.map (fun e => (img π e.1, mapAcc π e.2)), phase := .accepting v } := by
  cases n
  simp [mapNode]

theorem mapNode_acks_cons {π : List Nat} {n : Node} {src : NodeId} {l : List NodeId} :
    mapNode π { n with acks := src :: l } =
    { mapNode π n with acks := img π src :: l.map (img π) } := by
  cases n
  simp [mapNode]

theorem mapNode_acks_done {π : List Nat} {n : Node} {l : List NodeId} {v : Value} :
    mapNode π { n with acks := l, phase := .done, chosen := some v } =
    { mapNode π n with acks := l.map (img π), phase := .done, chosen := some v } := by
  cases n
  simp [mapNode]

theorem mapNode_maxRound {π : List Nat} {n : Node} {m : Nat} :
    mapNode π { n with maxRound := m } = { mapNode π n with maxRound := m } := by
  cases n
  simp [mapNode]

theorem mapNode_chosen_done {π : List Nat} {n : Node} {v : Value} :
    mapNode π { n with chosen := some v, phase := .done } =
    { mapNode π n with chosen := some v, phase := .done } := by
  cases n
  simp [mapNode]

theorem mapNode_proposal {π : List Nat} {n : Node} {v : Value} :
    mapNode π { n with proposal := some v } =
    { mapNode π n with proposal := some v } := by
  cases n
  simp [mapNode]

theorem startRound_some_none {n : Node} {v : Value}
    (hp : n.proposal = some v) (hc : n.chosen = none) :
    startRound n = ({ n with ballot := (⟨max n.ballot.round n.maxRound + 1, n.id⟩ : Ballot), phase := .preparing, promises := [], acks := [], maxRound := max n.ballot.round n.maxRound + 1 }, broadcast n (.prepare (⟨max n.ballot.round n.maxRound + 1, n.id⟩ : Ballot))) := by
  unfold startRound
  rw [hp, hc]

theorem startRound_none_proposal {n : Node} (hp : n.proposal = none) :
    startRound n = (n, []) := by
  unfold startRound
  rw [hp]

theorem startRound_some_chosen {n : Node} {v : Value} {c : Value}
    (hp : n.proposal = some v) (hc : n.chosen = some c) :
    startRound n = (n, []) := by
  unfold startRound
  rw [hp, hc]

theorem startRound_mapNode {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    {n : Node} (hpeers : n.peers = List.range cfg.nodes) :
    (startRound (mapNode π n)).1 = mapNode π (startRound n).1 ∧
    (startRound (mapNode π n)).2.Perm ((startRound n).2.map (mapPacket π)) := by
  cases hp : n.proposal with
  | none =>
    rw [startRound_none_proposal hp,
      startRound_none_proposal (show (mapNode π n).proposal = none from hp)]
    exact ⟨rfl, List.Perm.refl _⟩
  | some v =>
    cases hc : n.chosen with
    | some c =>
      rw [startRound_some_chosen hp hc,
        startRound_some_chosen (show (mapNode π n).proposal = some v from hp)
          (show (mapNode π n).chosen = some c from hc)]
      exact ⟨rfl, List.Perm.refl _⟩
    | none =>
      rw [startRound_some_none hp hc,
        startRound_some_none (show (mapNode π n).proposal = some v from hp)
          (show (mapNode π n).chosen = none from hc)]
      refine ⟨?_, ?_⟩
      · cases n
        simp [mapNode, mapBallot]
      · exact broadcast_mapNode_perm hπ hpeers (Msg.prepare (⟨max n.ballot.round n.maxRound + 1, n.id⟩ : Ballot))

theorem broadcast_packetWF {cfg : Cfg} {n : Node} {m : Msg} (hid : n.id < cfg.nodes)
    (hpeers : ∀ d ∈ n.peers, d < cfg.nodes) (hm : msgBallotsLt cfg.proposers m) :
    ∀ q ∈ broadcast n m, packetWF cfg q := by
  intro q hq
  simp only [broadcast, List.mem_map] at hq
  obtain ⟨d, hd, rfl⟩ := hq
  exact ⟨hid, hpeers d hd, hm⟩

theorem reply_packetWF {cfg : Cfg} {n : Node} {dst : NodeId} {m : Msg}
    (hid : n.id < cfg.nodes) (hdst : dst < cfg.nodes)
    (hm : msgBallotsLt cfg.proposers m) :
    ∀ q ∈ reply n dst m, packetWF cfg q := by
  intro q hq
  simp only [reply, List.mem_singleton] at hq
  rw [hq]
  exact ⟨hid, hdst, hm⟩

theorem startRound_nodeWF {cfg : Cfg} {j : Nat} (hj : j < cfg.nodes) {n : Node}
    (hwf : nodeWF cfg j n) :
    nodeWF cfg j (startRound n).1 ∧ ∀ q ∈ (startRound n).2, packetWF cfg q := by
  have hwf2 := hwf
  obtain ⟨hid, hpeers, hbal, hprom, hacc, hpromises, hacks, hprop, hphase⟩ := hwf
  cases hp : n.proposal with
  | none =>
    rw [startRound_none_proposal hp]
    refine ⟨hwf2, ?_⟩
    intro q hq
    simp at hq
  | some v =>
    cases hc : n.chosen with
    | some c =>
      rw [startRound_some_chosen hp hc]
      refine ⟨hwf2, ?_⟩
      intro q hq
      simp at hq
    | none =>
      rw [startRound_some_none hp hc]
      have hjP : j < cfg.proposers := by
        have h1 : n.proposal.isSome = true := by simp [hp]
        have h2 := hprop h1
        rw [← hid]
        exact h2
      refine ⟨?_, ?_⟩
      · refine ⟨hid, hpeers, rfl, hprom, hacc, by simp, by simp, ?_, ?_⟩
        · intro _
          rw [hid]
          exact hjP
        · intro _
          simp [hp]
      · apply broadcast_packetWF
        · rw [hid]
          exact hj
        · intro d hd
          rw [hpeers] at hd
          exact List.mem_range.1 hd
        · show (⟨max n.ballot.round n.maxRound + 1, n.id⟩ : Ballot).node < cfg.proposers
          simp [hid, hjP]

theorem beq_img_eq {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) (a b : Nat) :
    (img π a == img π b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro hh
    exact img_injective hπ hh
  · intro hh
    rw [hh]

theorem beq_mapBallot_eq {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) {a b : Ballot}
    (ha : mapBallot π a = a) : (a == mapBallot π b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro hh
    apply mapBallot_injective hπ
    rw [ha]
    exact hh
  · intro hh
    subst hh
    exact ha.symm

theorem any_promises_src {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    (l : List (NodeId × Option (Ballot × Value))) (src : NodeId) :
    (l.map (fun e => (img π e.1, mapAcc π e.2))).any (fun e => e.1 == img π src) =
    l.any (fun e => e.1 == src) := by
  rw [List.any_map]
  induction l with
  | nil => rfl
  | cons e es ih => simp [List.any_cons, Function.comp_apply, beq_img_eq hπ, ih]

theorem contains_map_img {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    (l : List Nat) (src : Nat) :
    (l.map (img π)).contains (img π src) = l.contains src := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, List.contains_iff_mem]
  simp only [List.mem_map]
  constructor
  · rintro ⟨a, ha, haa⟩
    have h1 : a = src := img_injective hπ haa
    rwa [h1] at ha
  · intro ha
    exact ⟨src, ha, rfl⟩

theorem pickValue_mapPromises {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    {l : List (NodeId × Option (Ballot × Value))}
    (hl : ∀ e ∈ l, ∀ b v, e.2 = some (b, v) → b.node < cfg.proposers) (own : Value) :
    pickValue own (l.map (fun e => (img π e.1, mapAcc π e.2))) = pickValue own l := by
  have hfold : ∀ (best : Option (Ballot × Value))
      (l : List (NodeId × Option (Ballot × Value))),
      (∀ e ∈ l, ∀ b v, e.2 = some (b, v) → b.node < cfg.proposers) →
      l.foldl (fun best (_, acc) => match best, acc with
        | none, a => a
        | some b, some a => if b.1.lt a.1 then some a else some b
        | some b, none => some b) best =
      (l.map (fun e => (img π e.1, mapAcc π e.2))).foldl (fun best (_, acc) =>
        match best, acc with
        | none, a => a
        | some b, some a => if b.1.lt a.1 then some a else some b
        | some b, none => some b) best := by
    intro best l hl
    induction l generalizing best with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨src, acc⟩ := e
      have hacc : mapAcc π acc = acc :=
        mapAcc_fix hπ (hl (src, acc) List.mem_cons_self)
      simp only [List.map_cons, List.foldl_cons]
      rw [← ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      rw [hacc]
  unfold pickValue
  dsimp only
  exact congrArg (fun best => match best with | some (_, v) => v | none => own)
    (hfold none l hl).symm

theorem reply_mapPacket {π : List Nat} {n : Node} {dst : NodeId} {m : Msg} :
    reply (mapNode π n) (img π dst) (mapMsg π m) =
    (reply n dst m).map (mapPacket π) := by
  simp [reply, mapPacket, mapNode]

/-- The protocol step commutes with `mapNode π` on a well-formed node:
the new node is the mapped new node, and the packets sent are a
permutation of the mapped packets (broadcast order differs; the
machine canonicalises `sent`, so this is enough after `canonPackets`). -/
theorem step_mapNode {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) {j : Nat}
    (hj : j < cfg.nodes) {n : Node} (hwf : nodeWF cfg j n) {e : Event}
    (he : ∀ p, e = .recv p → packetWF cfg p) :
    (step (mapNode π n) (mapProtoEv π e)).1 = mapNode π (step n e).1 ∧
    (step (mapNode π n) (mapProtoEv π e)).2.Perm ((step n e).2.map (mapPacket π)) := by
  obtain ⟨hid, hpeers, hbal, hprom, hacc, hpromises, hacks, hprop, hphase⟩ := hwf
  cases e with
  | propose v =>
    simp only [mapProtoEv]
    cases hch : n.chosen with
    | some c =>
      have h1 : step (mapNode π n) (.propose v) = (mapNode π n, []) := by
        simp [Examples.Paxos.step, mapProtoEv, mapNode, hch]
      have h2 : step n (.propose v) = (n, []) := by simp [Examples.Paxos.step, hch]
      rw [h1, h2]
      exact ⟨rfl, List.Perm.refl _⟩
    | none =>
      have h1 : step (mapNode π n) (.propose v) =
          startRound { mapNode π n with proposal := some v } := by
        simp [Examples.Paxos.step, mapProtoEv, mapNode, hch]
      have h2 : step n (.propose v) = startRound { n with proposal := some v } := by
        simp [Examples.Paxos.step, hch]
      rw [h1, h2, ← mapNode_proposal]
      exact startRound_mapNode hπ
        (show (mapNode π { n with proposal := some v }).peers = List.range cfg.nodes from hpeers)
  | timeout =>
    simp only [mapProtoEv]
    cases hph : n.phase with
    | idle =>
      have h1 : step (mapNode π n) .timeout = (mapNode π n, []) := by
        simp [Examples.Paxos.step, mapProtoEv, mapNode, hph]
      have h2 : step n .timeout = (n, []) := by simp [Examples.Paxos.step, hph]
      rw [h1, h2]
      exact ⟨rfl, List.Perm.refl _⟩
    | preparing =>
      have h1 : step (mapNode π n) .timeout = startRound (mapNode π n) := by
        simp [Examples.Paxos.step, mapProtoEv, mapNode, hph]
      have h2 : step n .timeout = startRound n := by simp [Examples.Paxos.step, hph]
      rw [h1, h2]
      exact startRound_mapNode hπ hpeers
    | accepting v =>
      have h1 : step (mapNode π n) .timeout = startRound (mapNode π n) := by
        simp [Examples.Paxos.step, mapProtoEv, mapNode, hph]
      have h2 : step n .timeout = startRound n := by simp [Examples.Paxos.step, hph]
      rw [h1, h2]
      exact startRound_mapNode hπ hpeers
    | done =>
      have h1 : step (mapNode π n) .timeout = (mapNode π n, []) := by
        simp [Examples.Paxos.step, mapProtoEv, mapNode, hph]
      have h2 : step n .timeout = (n, []) := by simp [Examples.Paxos.step, hph]
      rw [h1, h2]
      exact ⟨rfl, List.Perm.refl _⟩
  | recv p =>
    simp only [mapProtoEv]
    have hpWF : packetWF cfg p := he p rfl
    obtain ⟨hpsrc, hpdst, hpmsg⟩ := hpWF
    obtain ⟨src, dst, msg⟩ := p
    cases msg with
    | prepare b =>
      have hb : b.node < cfg.proposers := hpmsg
      cases hpromised : n.promised with
      | none =>
        have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.prepare b⟩)) =
            ({ mapNode π n with promised := some b },
              reply (mapNode π n) (img π src) (.promise b (mapAcc π n.accepted))) := by
          simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, mapNode, onPrepare, mapNode, hpromised,
            mapBallot_fix hπ hb]
        have h2 : step n (.recv ⟨src, dst, Msg.prepare b⟩) =
            ({ n with promised := some b }, reply n src (.promise b n.accepted)) := by
          simp [Examples.Paxos.step, onPrepare, hpromised]
        rw [h1, h2]
        refine ⟨(mapNode_promised_some (mapBallot_fix hπ hb)).symm, ?_⟩
        simp only [reply, mapPacket, mapMsg, mapBallot_fix hπ hb, mapNode,
          List.map_cons, List.map_nil]
        exact List.Perm.refl _
      | some pr =>
        have hprP : pr.node < cfg.proposers := hprom pr hpromised
        have hltEq : (mapBallot π pr).lt (mapBallot π b) = pr.lt b := by
          rw [mapBallot_fix hπ hprP, mapBallot_fix hπ hb]
        by_cases hlt : pr.lt b = true
        · have hlt' : (mapBallot π pr).lt b = true := by
            rw [mapBallot_fix hπ hprP]
            exact hlt
          have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.prepare b⟩)) =
              ({ mapNode π n with promised := some b },
                reply (mapNode π n) (img π src) (.promise b (mapAcc π n.accepted))) := by
            simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, mapNode, onPrepare, mapNode, hpromised,
              mapBallot_fix hπ hb, hlt']
          have h2 : step n (.recv ⟨src, dst, Msg.prepare b⟩) =
              ({ n with promised := some b }, reply n src (.promise b n.accepted)) := by
            simp [Examples.Paxos.step, onPrepare, hpromised, hlt]
          rw [h1, h2]
          refine ⟨(mapNode_promised_some (mapBallot_fix hπ hb)).symm, ?_⟩
          simp only [reply, mapPacket, mapMsg, mapBallot_fix hπ hb, mapNode,
            List.map_cons, List.map_nil]
          exact List.Perm.refl _
        · have hltF : pr.lt b = false := by
            cases hh : pr.lt b with
            | false => rfl
            | true => exact absurd hh hlt
          have hltF' : (mapBallot π pr).lt b = false := by
            rw [mapBallot_fix hπ hprP]
            exact hltF
          have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.prepare b⟩)) =
              (mapNode π n, reply (mapNode π n) (img π src) (.nack b (mapBallot π pr))) := by
            simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, mapNode, onPrepare, mapNode, hpromised,
              mapBallot_fix hπ hb, hltF']
          have h2 : step n (.recv ⟨src, dst, Msg.prepare b⟩) =
              (n, reply n src (.nack b pr)) := by
            simp [Examples.Paxos.step, onPrepare, hpromised, hltF]
          rw [h1, h2]
          refine ⟨rfl, ?_⟩
          simp only [reply, mapPacket, mapMsg, mapBallot_fix hπ hb,
            mapBallot_fix hπ hprP, mapNode, List.map_cons, List.map_nil]
          exact List.Perm.refl _
    | promise b acc =>
      obtain ⟨hb, haccP⟩ := hpmsg
      have hbeq : (b == mapBallot π n.ballot) = (b == n.ballot) :=
        beq_mapBallot_eq hπ (mapBallot_fix hπ hb)
      have hcondEq : ((mapNode π n).phase != .preparing || !(b == (mapNode π n).ballot) ||
            (mapNode π n).promises.any (fun e => e.1 == img π src)) =
          (n.phase != .preparing || !(b == n.ballot) ||
            n.promises.any (fun e => e.1 == src)) := by
        rw [show (mapNode π n).promises = n.promises.map (fun e => (img π e.1, mapAcc π e.2)) from rfl,
          show (mapNode π n).phase = n.phase from rfl,
          show (mapNode π n).ballot = mapBallot π n.ballot from rfl,
          any_promises_src hπ, hbeq]
      by_cases hc : (n.phase != .preparing || !(b == n.ballot) ||
          n.promises.any (fun e => e.1 == src)) = true
      · have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.promise b acc⟩)) =
            (mapNode π n, []) := by
          simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, onPromise, mapBallot_fix hπ hb,
            mapAcc_fix hπ haccP, hcondEq, hc]
        have h2 : step n (.recv ⟨src, dst, Msg.promise b acc⟩) = (n, []) := by
          simp [Examples.Paxos.step, onPromise, hc]
        rw [h1, h2]
        exact ⟨rfl, List.Perm.refl _⟩
      · have hcF : (n.phase != .preparing || !(b == n.ballot) ||
            n.promises.any (fun e => e.1 == src)) = false := by
          cases hh : (n.phase != .preparing || !(b == n.ballot) ||
              n.promises.any (fun e => e.1 == src)) with
          | false => rfl
          | true => exact absurd hh hc
        have hlenEq : (((img π src, acc) :: (mapNode π n).promises).length < quorum (mapNode π n)) = (((src, acc) :: n.promises).length < quorum n) := by
          simp [mapNode, quorum]
        by_cases hlen : ((src, acc) :: n.promises).length < quorum n
        · have hlenM : (mapNode π n).promises.length + 1 < quorum (mapNode π n) := by
            have hh : ((img π src, acc) :: (mapNode π n).promises).length < quorum (mapNode π n) := by
              rw [hlenEq]
              exact hlen
            exact hh
          have hlenO : n.promises.length + 1 < quorum n := hlen
          have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.promise b acc⟩)) =
              ({ mapNode π n with promises := (img π src, acc) :: (mapNode π n).promises }, []) := by
            simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, onPromise, mapBallot_fix hπ hb,
              mapAcc_fix hπ haccP, hcondEq, hcF, hlenM]
          have h2 : step n (.recv ⟨src, dst, Msg.promise b acc⟩) =
              ({ n with promises := (src, acc) :: n.promises }, []) := by
            simp [Examples.Paxos.step, onPromise, hcF, hlenO]
          rw [h1, h2]
          refine ⟨?_, List.Perm.refl _⟩
          cases n
          simp [mapNode, mapAcc_fix hπ haccP]
        · have hpick : pickValue ((mapNode π n).proposal.getD "")
              ((img π src, acc) :: (mapNode π n).promises) =
              pickValue (n.proposal.getD "") ((src, acc) :: n.promises) := by
            have h1 : ((img π src, acc) :: (mapNode π n).promises) =
                ((src, acc) :: n.promises).map (fun e => (img π e.1, mapAcc π e.2)) := by
              simp [mapNode, mapAcc_fix hπ haccP]
            rw [h1]
            exact pickValue_mapPromises hπ (fun e he => by
              cases List.mem_cons.1 he with
              | inl hh =>
                subst hh
                exact haccP
              | inr hh => exact (hpromises e hh).2) _
          have hlenM : ¬ (mapNode π n).promises.length + 1 < quorum (mapNode π n) := by
            intro hh
            apply hlen
            rw [← hlenEq]
            exact hh
          have hlenO : ¬ n.promises.length + 1 < quorum n := hlen
          have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.promise b acc⟩)) = ({ mapNode π n with promises := (img π src, acc) :: (mapNode π n).promises, phase := .accepting (pickValue (n.proposal.getD "") ((src, acc) :: n.promises)) }, broadcast (mapNode π n) (.accept b (pickValue (n.proposal.getD "") ((src, acc) :: n.promises)))) := by
            simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, onPromise, mapBallot_fix hπ hb,
              mapAcc_fix hπ haccP, hcondEq, hcF, hlenM, hpick]
          have h2 : step n (.recv ⟨src, dst, Msg.promise b acc⟩) = ({ n with promises := (src, acc) :: n.promises, phase := .accepting (pickValue (n.proposal.getD "") ((src, acc) :: n.promises)) }, broadcast n (.accept b (pickValue (n.proposal.getD "") ((src, acc) :: n.promises)))) := by
            simp [Examples.Paxos.step, onPromise, hcF, hlenO]
          rw [h1, h2]
          refine ⟨?_, ?_⟩
          · cases n
            simp [mapNode, mapAcc_fix hπ haccP]
          · dsimp only
            conv =>
              lhs
              rw [show Msg.accept b (pickValue (n.proposal.getD "") ((src, acc) :: n.promises)) = mapMsg π (.accept b (pickValue (n.proposal.getD "") ((src, acc) :: n.promises))) from by simp [mapMsg, mapBallot_fix hπ hb]]
            exact broadcast_mapNode_perm hπ hpeers _
    | nack b pr =>
      obtain ⟨hb, hprP⟩ := hpmsg
      have hbeq : (b == mapBallot π n.ballot) = (b == n.ballot) :=
        beq_mapBallot_eq hπ (mapBallot_fix hπ hb)
      by_cases hbEq : (b == n.ballot) = true
      · have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.nack b pr⟩)) =
            ({ mapNode π n with maxRound := max n.maxRound pr.round }, []) := by
          simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, mapNode, onNack, mapBallot_fix hπ hb,
            mapBallot_fix hπ hprP, hbeq, hbEq, mapNode]
        have h2 : step n (.recv ⟨src, dst, Msg.nack b pr⟩) =
            ({ n with maxRound := max n.maxRound pr.round }, []) := by
          simp [Examples.Paxos.step, onNack, hbEq]
        rw [h1, h2]
        refine ⟨(mapNode_maxRound).symm, List.Perm.refl _⟩
      · have hbEqF : (b == n.ballot) = false := by
          cases hh : (b == n.ballot) with
          | false => rfl
          | true => exact absurd hh hbEq
        have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.nack b pr⟩)) =
            (mapNode π n, []) := by
          simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, mapNode, onNack, mapBallot_fix hπ hb, hbeq, hbEqF]
        have h2 : step n (.recv ⟨src, dst, Msg.nack b pr⟩) = (n, []) := by
          simp [Examples.Paxos.step, onNack, hbEqF]
        rw [h1, h2]
        exact ⟨rfl, List.Perm.refl _⟩
    | accept b v =>
      have hb : b.node < cfg.proposers := hpmsg
      cases hpromised : n.promised with
      | none =>
        have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.accept b v⟩)) =
            ({ mapNode π n with promised := some b, accepted := some (b, v) },
              reply (mapNode π n) (img π src) (.accepted b)) := by
          simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, mapNode, onAccept, mapNode, hpromised,
            mapBallot_fix hπ hb]
        have h2 : step n (.recv ⟨src, dst, Msg.accept b v⟩) =
            ({ n with promised := some b, accepted := some (b, v) },
              reply n src (.accepted b)) := by
          simp [Examples.Paxos.step, onAccept, hpromised]
        rw [h1, h2]
        refine ⟨(mapNode_accepted_some (mapBallot_fix hπ hb)).symm, ?_⟩
        simp only [reply, mapPacket, mapMsg, mapBallot_fix hπ hb, mapNode,
          List.map_cons, List.map_nil]
        exact List.Perm.refl _
      | some pr =>
        have hprP : pr.node < cfg.proposers := hprom pr hpromised
        have hleEq : (mapBallot π pr).le (mapBallot π b) = pr.le b := by
          rw [mapBallot_fix hπ hprP, mapBallot_fix hπ hb]
        by_cases hok : pr.le b = true
        · have hok' : (mapBallot π pr).le b = true := by
            rw [mapBallot_fix hπ hprP]
            exact hok
          have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.accept b v⟩)) =
              ({ mapNode π n with promised := some b, accepted := some (b, v) },
                reply (mapNode π n) (img π src) (.accepted b)) := by
            simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, mapNode, onAccept, mapNode, hpromised,
              mapBallot_fix hπ hb, hok']
          have h2 : step n (.recv ⟨src, dst, Msg.accept b v⟩) =
              ({ n with promised := some b, accepted := some (b, v) },
                reply n src (.accepted b)) := by
            simp [Examples.Paxos.step, onAccept, hpromised, hok]
          rw [h1, h2]
          refine ⟨(mapNode_accepted_some (mapBallot_fix hπ hb)).symm, ?_⟩
          simp only [reply, mapPacket, mapMsg, mapBallot_fix hπ hb, mapNode,
            List.map_cons, List.map_nil]
          exact List.Perm.refl _
        · have hokF : pr.le b = false := by
            cases hh : pr.le b with
            | false => rfl
            | true => exact absurd hh hok
          have hokF' : (mapBallot π pr).le b = false := by
            rw [mapBallot_fix hπ hprP]
            exact hokF
          have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.accept b v⟩)) =
              (mapNode π n, reply (mapNode π n) (img π src) (.nack b (mapBallot π pr))) := by
            simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, mapNode, onAccept, mapNode, hpromised,
              mapBallot_fix hπ hb, hokF']
          have h2 : step n (.recv ⟨src, dst, Msg.accept b v⟩) =
              (n, reply n src (.nack b pr)) := by
            simp [Examples.Paxos.step, onAccept, hpromised, hokF]
          rw [h1, h2]
          refine ⟨rfl, ?_⟩
          simp only [reply, mapPacket, mapMsg, mapBallot_fix hπ hb,
            mapBallot_fix hπ hprP, mapNode, List.map_cons, List.map_nil]
          exact List.Perm.refl _
    | accepted b =>
      have hb : b.node < cfg.proposers := hpmsg
      cases hph : n.phase with
      | accepting v =>
        have hphM : (mapNode π n).phase = .accepting v := hph
        have hbeq : (b == mapBallot π n.ballot) = (b == n.ballot) :=
          beq_mapBallot_eq hπ (mapBallot_fix hπ hb)
        have hcondEq : (!(b == (mapNode π n).ballot) ||
              (mapNode π n).acks.contains (img π src)) =
            (!(b == n.ballot) || n.acks.contains src) := by
          rw [show (mapNode π n).acks = n.acks.map (img π) from rfl,
            show (mapNode π n).ballot = mapBallot π n.ballot from rfl,
            contains_map_img hπ, hbeq]
        by_cases hc : (!(b == n.ballot) || n.acks.contains src) = true
        · have hcN : ¬b = n.ballot ∨ src ∈ n.acks := by
            simpa [beq_iff_eq, List.contains_iff_mem] using hc
          have hcMN : ¬b = (mapNode π n).ballot ∨ img π src ∈ (mapNode π n).acks := by
            cases hcN with
            | inl hh =>
              refine Or.inl (fun hb2 => hh (mapBallot_injective hπ (by
                rw [mapBallot_fix hπ hb]
                exact hb2)))
            | inr hh => exact Or.inr (List.mem_map.2 ⟨src, hh, rfl⟩)
          have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.accepted b⟩)) =
              (mapNode π n, []) := by
            simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, onAccepted, mapBallot_fix hπ hb,
              hcondEq, hcMN, hphM]
          have h2 : step n (.recv ⟨src, dst, Msg.accepted b⟩) = (n, []) := by
            simp [Examples.Paxos.step, onAccepted, hcN, hph]
          rw [h1, h2]
          exact ⟨rfl, List.Perm.refl _⟩
        · have hcF : (!(b == n.ballot) || n.acks.contains src) = false := by
            cases hh : (!(b == n.ballot) || n.acks.contains src) with
            | false => rfl
            | true => exact absurd hh hc
          have hcFN : b = n.ballot ∧ src ∉ n.acks := by
            constructor
            · by_cases hbne : b = n.ballot
              · exact hbne
              · exfalso
                apply hc
                simp [beq_iff_eq, List.contains_iff_mem, hbne]
            · intro hsrc
              apply hc
              simp [beq_iff_eq, List.contains_iff_mem, hsrc]
          have hcFN' : ¬(¬b = n.ballot ∨ src ∈ n.acks) := by simp [hcFN.1, hcFN.2]
          have hcFM' : ¬(¬b = (mapNode π n).ballot ∨ img π src ∈ (mapNode π n).acks) := by
            intro hcond
            cases hcond with
            | inl hh =>
              apply hh
              show b = mapBallot π n.ballot
              rw [← hcFN.1, mapBallot_fix hπ hb]
            | inr hh =>
              obtain ⟨a, ha, haa⟩ := List.mem_map.1 hh
              exact hcFN.2 ((img_injective hπ haa) ▸ ha)
          have hlenEq : (((img π src) :: (mapNode π n).acks).length < quorum (mapNode π n)) = ((src :: n.acks).length < quorum n) := by
            simp [mapNode, quorum]
          by_cases hlen : (src :: n.acks).length < quorum n
          · have hlenM : (mapNode π n).acks.length + 1 < quorum (mapNode π n) := by
              have hh : ((img π src) :: (mapNode π n).acks).length < quorum (mapNode π n) := by
                rw [hlenEq]
                exact hlen
              exact hh
            have hlenO : n.acks.length + 1 < quorum n := hlen
            have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.accepted b⟩)) =
                ({ mapNode π n with acks := (img π src) :: (mapNode π n).acks }, []) := by
              simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, onAccepted, mapBallot_fix hπ hb,
                hcondEq, hcF, hcFM', hphM, hlenM]
            have h2 : step n (.recv ⟨src, dst, Msg.accepted b⟩) =
                ({ n with acks := src :: n.acks }, []) := by
              simp [Examples.Paxos.step, onAccepted, hcF, hcFN', hph, hlenO]
            rw [h1, h2]
            refine ⟨(mapNode_acks_cons).symm, List.Perm.refl _⟩
          · have hlenM : ¬ (mapNode π n).acks.length + 1 < quorum (mapNode π n) := by
              intro hh
              apply hlen
              rw [← hlenEq]
              exact hh
            have hlenO : ¬ n.acks.length + 1 < quorum n := hlen
            have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.accepted b⟩)) =
                ({ mapNode π n with acks := (img π src) :: (mapNode π n).acks, phase := .done, chosen := some v }, broadcast (mapNode π n) (.decided v)) := by
              simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, onAccepted, mapBallot_fix hπ hb,
                hcondEq, hcF, hcFM', hphM, hlenM]
            have h2 : step n (.recv ⟨src, dst, Msg.accepted b⟩) =
                ({ n with acks := src :: n.acks, phase := .done, chosen := some v }, broadcast n (.decided v)) := by
              simp [Examples.Paxos.step, onAccepted, hcF, hcFN', hph, hlenO]
            rw [h1, h2]
            refine ⟨?_, ?_⟩
            · cases n
              simp [mapNode]
            · rw [show Msg.decided v = mapMsg π (.decided v) from rfl]
              exact broadcast_mapNode_perm hπ hpeers _
      | idle =>
        have hphM : (mapNode π n).phase = .idle := hph
        have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.accepted b⟩)) =
            (mapNode π n, []) := by
          simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, onAccepted, hphM]
        have h2 : step n (.recv ⟨src, dst, Msg.accepted b⟩) = (n, []) := by
          simp [Examples.Paxos.step, onAccepted, hph]
        rw [h1, h2]
        exact ⟨rfl, List.Perm.refl _⟩
      | preparing =>
        have hphM : (mapNode π n).phase = .preparing := hph
        have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.accepted b⟩)) =
            (mapNode π n, []) := by
          simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, onAccepted, hphM]
        have h2 : step n (.recv ⟨src, dst, Msg.accepted b⟩) = (n, []) := by
          simp [Examples.Paxos.step, onAccepted, hph]
        rw [h1, h2]
        exact ⟨rfl, List.Perm.refl _⟩
      | done =>
        have hphM : (mapNode π n).phase = .done := hph
        have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.accepted b⟩)) =
            (mapNode π n, []) := by
          simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, onAccepted, hphM]
        have h2 : step n (.recv ⟨src, dst, Msg.accepted b⟩) = (n, []) := by
          simp [Examples.Paxos.step, onAccepted, hph]
        rw [h1, h2]
        exact ⟨rfl, List.Perm.refl _⟩
    | decided v =>
      have h1 : step (mapNode π n) (.recv (mapPacket π ⟨src, dst, Msg.decided v⟩)) =
          ({ mapNode π n with chosen := some v, phase := .done }, []) := by
        simp [Examples.Paxos.step, mapProtoEv, mapPacket, mapMsg, mapNode, mapMsg]
      have h2 : step n (.recv ⟨src, dst, Msg.decided v⟩) =
          ({ n with chosen := some v, phase := .done }, []) := by
        simp [Examples.Paxos.step]
      rw [h1, h2]
      exact ⟨(mapNode_chosen_done).symm, List.Perm.refl _⟩

/-- A protocol step on a well-formed node stays well-formed, and every
packet it sends is within bounds carrying proposer ballots. -/
theorem step_nodeWF {cfg : Cfg} {j : Nat} (hj : j < cfg.nodes) {n : Node}
    (hwf : nodeWF cfg j n) {e : Event}
    (he : ∀ p, e = .recv p → packetWF cfg p)
    (hpropEv : ∀ v, e = .propose v → j < cfg.proposers) :
    nodeWF cfg j (step n e).1 ∧ ∀ q ∈ (step n e).2, packetWF cfg q := by
  have hwf2 := hwf
  obtain ⟨hid, hpeers, hbal, hprom, hacc, hpromises, hacks, hprop, hphase⟩ := hwf
  have hidN : n.id < cfg.nodes := by rw [hid]; exact hj
  have hpeersN : ∀ d ∈ n.peers, d < cfg.nodes := by
    intro d hd
    rw [hpeers] at hd
    exact List.mem_range.1 hd
  cases e with
  | propose v =>
    have hjP : j < cfg.proposers := hpropEv v rfl
    cases hch : n.chosen with
    | some c =>
      have h1 : step n (.propose v) = (n, []) := by simp [Examples.Paxos.step, hch]
      rw [h1]
      refine ⟨hwf2, ?_⟩
      intro q hq
      simp at hq
    | none =>
      have h1 : step n (.propose v) = startRound { n with proposal := some v } := by
        simp [Examples.Paxos.step, hch]
      rw [h1]
      apply startRound_nodeWF hj
      refine ⟨hid, hpeers, hbal, hprom, hacc, hpromises, hacks, ?_, fun _ => by simp⟩
      intro _
      show n.id < cfg.proposers
      rw [hid]
      exact hjP
  | timeout =>
    cases hph : n.phase with
    | idle =>
      have h1 : step n .timeout = (n, []) := by simp [Examples.Paxos.step, hph]
      rw [h1]
      refine ⟨hwf2, ?_⟩
      intro q hq
      simp at hq
    | preparing =>
      have h1 : step n .timeout = startRound n := by simp [Examples.Paxos.step, hph]
      rw [h1]
      exact startRound_nodeWF hj hwf2
    | accepting v =>
      have h1 : step n .timeout = startRound n := by simp [Examples.Paxos.step, hph]
      rw [h1]
      exact startRound_nodeWF hj hwf2
    | done =>
      have h1 : step n .timeout = (n, []) := by simp [Examples.Paxos.step, hph]
      rw [h1]
      refine ⟨hwf2, ?_⟩
      intro q hq
      simp at hq
  | recv p =>
    have hpWF : packetWF cfg p := he p rfl
    obtain ⟨hpsrc, hpdst, hpmsg⟩ := hpWF
    obtain ⟨src, dst, msg⟩ := p
    cases msg with
    | prepare b =>
      have hb : b.node < cfg.proposers := hpmsg
      cases hpromised : n.promised with
      | none =>
        have h1 : step n (.recv ⟨src, dst, Msg.prepare b⟩) =
            ({ n with promised := some b }, reply n src (.promise b n.accepted)) := by
          simp [Examples.Paxos.step, onPrepare, hpromised]
        rw [h1]
        refine ⟨?_, ?_⟩
        · refine ⟨hid, hpeers, hbal, ?_, hacc, hpromises, hacks, hprop, hphase⟩
          intro b0 hb0
          have hb1 : b = b0 := Option.some.inj hb0
          subst hb1
          exact hb
        · exact reply_packetWF hidN hpsrc ⟨hb, hacc⟩
      | some pr =>
        have hprP : pr.node < cfg.proposers := hprom pr hpromised
        by_cases hlt : pr.lt b = true
        · have h1 : step n (.recv ⟨src, dst, Msg.prepare b⟩) =
              ({ n with promised := some b }, reply n src (.promise b n.accepted)) := by
            simp [Examples.Paxos.step, onPrepare, hpromised, hlt]
          rw [h1]
          refine ⟨?_, ?_⟩
          · refine ⟨hid, hpeers, hbal, ?_, hacc, hpromises, hacks, hprop, hphase⟩
            intro b0 hb0
            have hb1 : b = b0 := Option.some.inj hb0
            subst hb1
            exact hb
          · exact reply_packetWF hidN hpsrc ⟨hb, hacc⟩
        · have hltF : pr.lt b = false := by
            cases hh : pr.lt b with
            | false => rfl
            | true => exact absurd hh hlt
          have h1 : step n (.recv ⟨src, dst, Msg.prepare b⟩) =
              (n, reply n src (.nack b pr)) := by
            simp [Examples.Paxos.step, onPrepare, hpromised, hltF]
          rw [h1]
          refine ⟨hwf2, ?_⟩
          exact reply_packetWF hidN hpsrc ⟨hb, hprP⟩
    | promise b acc =>
      obtain ⟨hb, haccP⟩ := hpmsg
      by_cases hc : (n.phase != .preparing || !(b == n.ballot) ||
          n.promises.any (fun e => e.1 == src)) = true
      · have h1 : step n (.recv ⟨src, dst, Msg.promise b acc⟩) = (n, []) := by
          simp [Examples.Paxos.step, onPromise, hc]
        rw [h1]
        refine ⟨hwf2, ?_⟩
        intro q hq
        simp at hq
      · have hcF : (n.phase != .preparing || !(b == n.ballot) ||
            n.promises.any (fun e => e.1 == src)) = false := by
          cases hh : (n.phase != .preparing || !(b == n.ballot) ||
              n.promises.any (fun e => e.1 == src)) with
          | false => rfl
          | true => exact absurd hh hc
        have hpromises' : ∀ e ∈ (src, acc) :: n.promises, e.1 < cfg.nodes ∧
            ∀ b0 v, e.2 = some (b0, v) → b0.node < cfg.proposers := by
          intro e he
          cases List.mem_cons.1 he with
          | inl hh =>
            subst hh
            exact ⟨hpsrc, haccP⟩
          | inr hh => exact hpromises e hh
        by_cases hlen : ((src, acc) :: n.promises).length < quorum n
        · have hlenO : n.promises.length + 1 < quorum n := hlen
          have h1 : step n (.recv ⟨src, dst, Msg.promise b acc⟩) =
              ({ n with promises := (src, acc) :: n.promises }, []) := by
            simp [Examples.Paxos.step, onPromise, hcF, hlenO]
          rw [h1]
          refine ⟨?_, ?_⟩
          · exact ⟨hid, hpeers, hbal, hprom, hacc, hpromises', hacks, hprop, hphase⟩
          · intro q hq
            simp at hq
        · have hlenO : ¬ n.promises.length + 1 < quorum n := hlen
          have hphases : n.phase = .preparing := by
            by_cases hh : n.phase = .preparing
            · exact hh
            · exfalso
              apply hc
              simp [hh]
          have h1 : step n (.recv ⟨src, dst, Msg.promise b acc⟩) = ({ n with promises := (src, acc) :: n.promises, phase := .accepting (pickValue (n.proposal.getD "") ((src, acc) :: n.promises)) }, broadcast n (.accept b (pickValue (n.proposal.getD "") ((src, acc) :: n.promises)))) := by
            simp [Examples.Paxos.step, onPromise, hcF, hlenO]
          rw [h1]
          refine ⟨?_, ?_⟩
          · refine ⟨hid, hpeers, hbal, hprom, hacc, hpromises', hacks, hprop, ?_⟩
            intro _
            exact hphase (Or.inl hphases)
          · exact broadcast_packetWF hidN hpeersN hb
    | nack b pr =>
      obtain ⟨hb, hprP⟩ := hpmsg
      by_cases hbEq : (b == n.ballot) = true
      · have h1 : step n (.recv ⟨src, dst, Msg.nack b pr⟩) =
            ({ n with maxRound := max n.maxRound pr.round }, []) := by
          simp [Examples.Paxos.step, onNack, hbEq]
        rw [h1]
        refine ⟨hwf2, ?_⟩
        intro q hq
        simp at hq
      · have hbEqF : (b == n.ballot) = false := by
          cases hh : (b == n.ballot) with
          | false => rfl
          | true => exact absurd hh hbEq
        have h1 : step n (.recv ⟨src, dst, Msg.nack b pr⟩) = (n, []) := by
          simp [Examples.Paxos.step, onNack, hbEqF]
        rw [h1]
        refine ⟨hwf2, ?_⟩
        intro q hq
        simp at hq
    | accept b v =>
      have hb : b.node < cfg.proposers := hpmsg
      cases hpromised : n.promised with
      | none =>
        have h1 : step n (.recv ⟨src, dst, Msg.accept b v⟩) =
            ({ n with promised := some b, accepted := some (b, v) },
              reply n src (.accepted b)) := by
          simp [Examples.Paxos.step, onAccept, hpromised]
        rw [h1]
        refine ⟨?_, ?_⟩
        · refine ⟨hid, hpeers, hbal, ?_, ?_, hpromises, hacks, hprop, hphase⟩
          · intro b0 hb0
            have hb1 : b = b0 := Option.some.inj hb0
            subst hb1
            exact hb
          · intro b0 v0 hb0
            simp at hb0
            obtain ⟨rfl, rfl⟩ := hb0
            exact hb
        · exact reply_packetWF hidN hpsrc hb
      | some pr =>
        have hprP : pr.node < cfg.proposers := hprom pr hpromised
        by_cases hok : pr.le b = true
        · have h1 : step n (.recv ⟨src, dst, Msg.accept b v⟩) =
              ({ n with promised := some b, accepted := some (b, v) },
                reply n src (.accepted b)) := by
            simp [Examples.Paxos.step, onAccept, hpromised, hok]
          rw [h1]
          refine ⟨?_, ?_⟩
          · refine ⟨hid, hpeers, hbal, ?_, ?_, hpromises, hacks, hprop, hphase⟩
            · intro b0 hb0
              have hb1 : b = b0 := Option.some.inj hb0
              subst hb1
              exact hb
            · intro b0 v0 hb0
              simp at hb0
              obtain ⟨rfl, rfl⟩ := hb0
              exact hb
          · exact reply_packetWF hidN hpsrc hb
        · have hokF : pr.le b = false := by
            cases hh : pr.le b with
            | false => rfl
            | true => exact absurd hh hok
          have h1 : step n (.recv ⟨src, dst, Msg.accept b v⟩) =
              (n, reply n src (.nack b pr)) := by
            simp [Examples.Paxos.step, onAccept, hpromised, hokF]
          rw [h1]
          refine ⟨hwf2, ?_⟩
          exact reply_packetWF hidN hpsrc ⟨hb, hprP⟩
    | accepted b =>
      have hb : b.node < cfg.proposers := hpmsg
      cases hph : n.phase with
      | accepting v =>
        by_cases hc : (!(b == n.ballot) || n.acks.contains src) = true
        · have hcN : ¬b = n.ballot ∨ src ∈ n.acks := by
            simpa [beq_iff_eq, List.contains_iff_mem] using hc
          have h1 : step n (.recv ⟨src, dst, Msg.accepted b⟩) = (n, []) := by
            simp [Examples.Paxos.step, onAccepted, hcN, hph]
          rw [h1]
          refine ⟨hwf2, ?_⟩
          intro q hq
          simp at hq
        · have hcF : (!(b == n.ballot) || n.acks.contains src) = false := by
            cases hh : (!(b == n.ballot) || n.acks.contains src) with
            | false => rfl
            | true => exact absurd hh hc
          have hcN' : ¬(¬b = n.ballot ∨ src ∈ n.acks) := by
            intro hcond
            apply hc
            simpa [beq_iff_eq, List.contains_iff_mem] using hcond
          have hacks' : ∀ a ∈ src :: n.acks, a < cfg.nodes := by
            intro a ha
            cases List.mem_cons.1 ha with
            | inl hh =>
              subst hh
              exact hpsrc
            | inr hh => exact hacks a hh
          by_cases hlen : (src :: n.acks).length < quorum n
          · have hlenO : n.acks.length + 1 < quorum n := hlen
            have h1 : step n (.recv ⟨src, dst, Msg.accepted b⟩) =
                ({ n with acks := src :: n.acks }, []) := by
              simp [Examples.Paxos.step, onAccepted, hcF, hcN', hph, hlenO]
            rw [h1]
            refine ⟨?_, ?_⟩
            · exact ⟨hid, hpeers, hbal, hprom, hacc, hpromises, hacks', hprop, hphase⟩
            · intro q hq
              simp at hq
          · have hlenO : ¬ n.acks.length + 1 < quorum n := hlen
            have h1 : step n (.recv ⟨src, dst, Msg.accepted b⟩) = ({ n with acks := src :: n.acks, phase := .done, chosen := some v }, broadcast n (.decided v)) := by
              simp [Examples.Paxos.step, onAccepted, hcF, hcN', hph, hlenO]
            rw [h1]
            refine ⟨?_, ?_⟩
            · refine ⟨hid, hpeers, hbal, hprom, hacc, hpromises, hacks', hprop, ?_⟩
              intro hh
              cases hh with
              | inl hh => simp at hh
              | inr hh =>
                obtain ⟨w, hw⟩ := hh
                simp at hw
            · exact broadcast_packetWF hidN hpeersN trivial
      | idle =>
        have h1 : step n (.recv ⟨src, dst, Msg.accepted b⟩) = (n, []) := by
          simp [Examples.Paxos.step, onAccepted, hph]
        rw [h1]
        refine ⟨hwf2, ?_⟩
        intro q hq
        simp at hq
      | preparing =>
        have h1 : step n (.recv ⟨src, dst, Msg.accepted b⟩) = (n, []) := by
          simp [Examples.Paxos.step, onAccepted, hph]
        rw [h1]
        refine ⟨hwf2, ?_⟩
        intro q hq
        simp at hq
      | done =>
        have h1 : step n (.recv ⟨src, dst, Msg.accepted b⟩) = (n, []) := by
          simp [Examples.Paxos.step, onAccepted, hph]
        rw [h1]
        refine ⟨hwf2, ?_⟩
        intro q hq
        simp at hq
    | decided v =>
      have h1 : step n (.recv ⟨src, dst, Msg.decided v⟩) =
          ({ n with chosen := some v, phase := .done }, []) := by
        simp [Examples.Paxos.step]
      rw [h1]
      refine ⟨?_, ?_⟩
      · refine ⟨hid, hpeers, hbal, hprom, hacc, hpromises, hacks, hprop, ?_⟩
        intro hh
        cases hh with
        | inl hh => simp at hh
        | inr hh =>
          obtain ⟨w, hw⟩ := hh
          simp at hw
      · intro q hq
        simp at hq

theorem all_congr_mem {α : Type} {f g : α → Bool} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x (List.mem_cons_self),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem any_congr_mem {α : Type} {f g : α → Bool} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x (List.mem_cons_self),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem acceptedWithin_mapNode {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) {n : Node}
    (hprom : ∀ b, n.promised = some b → b.node < cfg.proposers)
    (hacc : ∀ b v, n.accepted = some (b, v) → b.node < cfg.proposers) :
    acceptedWithin (mapNode π n) = acceptedWithin n := by
  cases hp : n.promised with
  | none =>
    cases ha : n.accepted with
    | none => simp [acceptedWithin, mapNode, hp, ha, mapAcc]
    | some a =>
      obtain ⟨b, v⟩ := a
      simp [acceptedWithin, mapNode, hp, ha, mapAcc, mapBallot_fix hπ (hacc b v ha)]
  | some pr =>
    have hprP : pr.node < cfg.proposers := hprom pr hp
    cases ha : n.accepted with
    | none => simp [acceptedWithin, mapNode, hp, ha, mapAcc]
    | some a =>
      obtain ⟨b, v⟩ := a
      have hbP : b.node < cfg.proposers := hacc b v ha
      simp [acceptedWithin, mapNode, hp, ha, mapAcc, mapBallot_fix hπ hbP,
        mapBallot_fix hπ hprP]

theorem pickHighestOk_mapPromises {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    {l : List (NodeId × Option (Ballot × Value))}
    (hl : ∀ e ∈ l, ∀ b v, e.2 = some (b, v) → b.node < cfg.proposers)
    (own v : Value) :
    pickHighestOk own v (l.map (fun e => (img π e.1, mapAcc π e.2))) =
    pickHighestOk own v l := by
  have hall : ∀ (f : Option (Ballot × Value) → Bool),
      (∀ e ∈ l, f (mapAcc π e.2) = f e.2) →
      (l.map (fun e => (img π e.1, mapAcc π e.2))).all (fun e => f e.2) =
      l.all (fun e => f e.2) := by
    intro f hf
    rw [List.all_map]
    exact all_congr_mem (fun e he => hf e he)
  unfold pickHighestOk
  rw [hall (fun a => a.isNone) (fun e _ => by cases e.2 <;> simp [mapAcc])]
  congr 1
  rw [List.any_map]
  apply any_congr_mem
  intro e he
  obtain ⟨src, acc⟩ := e
  cases acc with
  | none => simp [mapAcc]
  | some a =>
    obtain ⟨b1, w⟩ := a
    have hb1P : b1.node < cfg.proposers := hl (src, some (b1, w)) he b1 w rfl
    have hacc1 : mapAcc π (some (b1, w)) = some (b1, w) := by
      simp [mapAcc, mapBallot_fix hπ hb1P]
    have hInner : (l.map (fun e => (img π e.1, mapAcc π e.2))).all
          (fun q => match q.2 with | some (b', _) => b'.le b1 | none => true) =
        l.all (fun q => match q.2 with | some (b', _) => b'.le b1 | none => true) :=
      hall (fun a => match a with | some (b', _) => b'.le b1 | none => true) (by
        intro e' he'
        cases h2 : e'.2 with
        | none => simp [mapAcc, h2]
        | some a' =>
          obtain ⟨b2, w2⟩ := a'
          have hb2P : b2.node < cfg.proposers := hl e' he' b2 w2 (by rw [h2])
          simp [mapAcc, h2, mapBallot_fix hπ hb2P])
    simp only [Function.comp_apply]
    rw [hacc1]
    dsimp only
    exact congrArg (fun x => (w == v) && x) hInner

/-- `lapsesOf` (the transition-spec ghost) is respected by `mapNode`:
permuting a node permutes the packets it sent (step commutation) and
renames every ballot/id consistently, and all ballot comparisons in
the specs are between proposer ballots, which the permutation fixes. -/
theorem lapsesOf_mapNode {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) {j : Nat}
    (hj : j < cfg.nodes) {n n' : Node} (hwf : nodeWF cfg j n) (hwf' : nodeWF cfg j n')
    {e : Event} (he : ∀ p, e = .recv p → packetWF cfg p)
    {out : List Packet} (hout : ∀ q ∈ out, packetWF cfg q)
    {out' : List Packet} (hperm : out'.Perm (out.map (mapPacket π))) :
    lapsesOf (mapNode π n) (mapNode π n') (mapProtoEv π e) out' =
    lapsesOf n n' e out := by
  obtain ⟨hid, hpeers, hbal, hprom, hacc, hpromises, hacks, hprop, hphase⟩ := hwf
  obtain ⟨hid', hpeers', hbal', hprom', hacc', hpromises', hacks', hprop', hphase'⟩ := hwf'
  have haccW : acceptedWithin (mapNode π n) = acceptedWithin n :=
    acceptedWithin_mapNode hπ hprom hacc
  have haccW' : acceptedWithin (mapNode π n') = acceptedWithin n' :=
    acceptedWithin_mapNode hπ hprom' hacc'
  have hpick : ∀ v, pickHighestOk ((mapNode π n').proposal.getD "") v
        (mapNode π n').promises =
      pickHighestOk (n'.proposal.getD "") v n'.promises :=
    fun v => pickHighestOk_mapPromises hπ (fun e he => (hpromises' e he).2) _ _
  have hcheck : ∀ q, packetWF cfg q →
      (match (mapPacket π q).msg with
        | .promise b acc => (mapNode π n').promised == some b &&
            (mapNode π n').accepted == acc
        | _ => true) =
      (match q.msg with
        | .promise b acc => n'.promised == some b && n'.accepted == acc
        | _ => true) := by
    intro q hq
    obtain ⟨hqsrc, hqdst, hqmsg⟩ := hq
    obtain ⟨src, dst, msg⟩ := q
    cases msg with
    | promise b acc =>
      obtain ⟨hb, haccq⟩ := hqmsg
      cases acc with
      | none =>
        cases hp' : n'.promised with
        | none =>
          cases ha' : n'.accepted with
          | none => simp [mapPacket, mapMsg, mapNode, hp', ha', mapBallot_fix hπ hb, mapAcc]
          | some a =>
            obtain ⟨b2, v2⟩ := a
            have hb2P : b2.node < cfg.proposers := hacc' b2 v2 ha'
            simp [mapPacket, mapMsg, mapNode, hp', ha', mapBallot_fix hπ hb, mapAcc,
              mapBallot_fix hπ hb2P]
        | some b' =>
          have hb'P : b'.node < cfg.proposers := hprom' b' hp'
          cases ha' : n'.accepted with
          | none => simp [mapPacket, mapMsg, mapNode, hp', ha', mapBallot_fix hπ hb, mapAcc,
              mapBallot_fix hπ hb'P]
          | some a =>
            obtain ⟨b2, v2⟩ := a
            have hb2P : b2.node < cfg.proposers := hacc' b2 v2 ha'
            simp only [mapPacket, mapMsg, mapNode, hp', ha', mapBallot_fix hπ hb, mapAcc, Option.map_some,
              mapBallot_fix hπ hb'P, mapBallot_fix hπ hb2P]
      | some a3 =>
        obtain ⟨b3, v3⟩ := a3
        have hb3P : b3.node < cfg.proposers := haccq b3 v3 rfl
        cases hp' : n'.promised with
        | none =>
          cases ha' : n'.accepted with
          | none => simp [mapPacket, mapMsg, mapNode, hp', ha', mapBallot_fix hπ hb, mapAcc,
              mapBallot_fix hπ hb3P]
          | some a =>
            obtain ⟨b2, v2⟩ := a
            have hb2P : b2.node < cfg.proposers := hacc' b2 v2 ha'
            simp [mapPacket, mapMsg, mapNode, hp', ha', mapBallot_fix hπ hb, mapAcc,
              mapBallot_fix hπ hb3P, mapBallot_fix hπ hb2P]
        | some b' =>
          have hb'P : b'.node < cfg.proposers := hprom' b' hp'
          cases ha' : n'.accepted with
          | none => simp [mapPacket, mapMsg, mapNode, hp', ha', mapBallot_fix hπ hb, mapAcc,
              mapBallot_fix hπ hb3P, mapBallot_fix hπ hb'P]
          | some a =>
            obtain ⟨b2, v2⟩ := a
            have hb2P : b2.node < cfg.proposers := hacc' b2 v2 ha'
            simp only [mapPacket, mapMsg, mapNode, hp', ha', mapBallot_fix hπ hb, mapAcc, Option.map_some,
              mapBallot_fix hπ hb3P, mapBallot_fix hπ hb'P, mapBallot_fix hπ hb2P]
    | prepare b => simp [mapPacket, mapMsg]
    | nack b q0 => simp [mapPacket, mapMsg]
    | accept b v => simp [mapPacket, mapMsg]
    | accepted b => simp [mapPacket, mapMsg]
    | decided v => simp [mapPacket, mapMsg]
  have hbinds : (out'.all (fun q => match q.msg with
        | .promise b acc => (mapNode π n').promised == some b &&
            (mapNode π n').accepted == acc
        | _ => true)) =
      (out.all (fun q => match q.msg with
        | .promise b acc => n'.promised == some b && n'.accepted == acc
        | _ => true)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro h q hq
      have hmem : mapPacket π q ∈ out' :=
        hperm.mem_iff.mpr (List.mem_map.2 ⟨q, hq, rfl⟩)
      have h1 := h (mapPacket π q) hmem
      rwa [hcheck q (hout q hq)] at h1
    · intro h q' hq'
      have hmem : q' ∈ out.map (mapPacket π) := hperm.mem_iff.mp hq'
      simp only [List.mem_map] at hmem
      obtain ⟨q, hq, rfl⟩ := hmem
      rw [hcheck q (hout q hq)]
      exact h q hq
  have hbeqBallot : ∀ a b : Ballot, (mapBallot π a == mapBallot π b) = (a == b) := by
    intro a b
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun hh => mapBallot_injective hπ hh, fun hh => by rw [hh]⟩
  have hc1 : (match (mapNode π n).promised with
        | none => []
        | some p => match (mapNode π n').promised with
          | some p' => if p.le p' then [] else ["promiseMonotone"]
          | none => ["promiseMonotone"]) =
      (match n.promised with
        | none => []
        | some p => match n'.promised with
          | some p' => if p.le p' then [] else ["promiseMonotone"]
          | none => ["promiseMonotone"]) := by
    cases hp : n.promised <;> cases hp' : n'.promised <;>
      simp_all [mapNode, mapBallot_fix hπ]
  have hc2 : (if acceptedWithin (mapNode π n) && !acceptedWithin (mapNode π n') then
        ["acceptRespectsPromise"] else []) =
      (if acceptedWithin n && !acceptedWithin n' then ["acceptRespectsPromise"] else []) := by
    rw [haccW, haccW']
  have hc3 : (if out'.all (fun q => match q.msg with
        | .promise b acc => (mapNode π n').promised == some b &&
            (mapNode π n').accepted == acc
        | _ => true) then [] else ["promiseBinds"]) =
      (if out.all (fun q => match q.msg with
        | .promise b acc => n'.promised == some b && n'.accepted == acc
        | _ => true) then [] else ["promiseBinds"]) := by
    rw [hbinds]
  have hc4 : (match (mapNode π n).phase, (mapNode π n').phase with
        | .accepting _, .accepting _ => []
        | _, .accepting v =>
          if pickHighestOk ((mapNode π n').proposal.getD "") v (mapNode π n').promises then []
          else ["pickValueHighest"]
        | _, _ => []) =
      (match n.phase, n'.phase with
        | .accepting _, .accepting _ => []
        | _, .accepting v =>
          if pickHighestOk (n'.proposal.getD "") v n'.promises then []
          else ["pickValueHighest"]
        | _, _ => []) := by
    cases hph : n.phase <;> cases hph' : n'.phase <;> simp [show (mapNode π n).phase = n.phase from rfl, show (mapNode π n').phase = n'.phase from rfl, hph, hph', hpick]
  have hc5 : (match (mapNode π n).chosen, (mapNode π n').chosen with
        | none, some v =>
          let byDecided := match mapProtoEv π e with
            | .recv p => match p.msg with | .decided w => w == v | _ => false
            | _ => false
          let byQuorum := match (mapNode π n).phase with
            | .accepting w => w == v && quorum (mapNode π n) ≤ (mapNode π n').acks.length
            | _ => false
          if byDecided || byQuorum then [] else ["chosenFromQuorum"]
        | some v, w => if w == some v then [] else ["chosenStable"]
        | _, _ => []) =
      (match n.chosen, n'.chosen with
        | none, some v =>
          let byDecided := match e with
            | .recv p => match p.msg with | .decided w => w == v | _ => false
            | _ => false
          let byQuorum := match n.phase with
            | .accepting w => w == v && quorum n ≤ n'.acks.length
            | _ => false
          if byDecided || byQuorum then [] else ["chosenFromQuorum"]
        | some v, w => if w == some v then [] else ["chosenStable"]
        | _, _ => []) := by
    cases hc : n.chosen <;> cases hc' : n'.chosen <;> cases hph : n.phase <;> cases e with
    | propose v => simp [mapNode, hc, hc', hph, quorum, mapProtoEv, decide_eq_true_eq] <;> split <;> simp_all
    | timeout => simp [mapNode, hc, hc', hph, quorum, mapProtoEv, decide_eq_true_eq] <;> split <;> simp_all
    | recv p =>
      cases p with | mk src dst msg =>
      cases msg <;> simp [mapNode, hc, hc', hph, quorum, mapPacket, mapMsg, mapProtoEv, decide_eq_true_eq] <;> split <;> simp_all
  have hc6 : (if (mapNode π n).ballot.node == (mapNode π n).id then
        let fresh := (mapNode π n').id == (mapNode π n).id &&
            (mapNode π n').ballot.node == (mapNode π n).id &&
            (mapNode π n).ballot.round ≤ (mapNode π n').ballot.round &&
            ((mapNode π n').ballot == (mapNode π n).ballot ||
              (mapNode π n).ballot.round < (mapNode π n').ballot.round)
        if fresh then [] else ["ballotsFresh"] else []) =
      (if n.ballot.node == n.id then
        let fresh := n'.id == n.id && n'.ballot.node == n.id &&
            n.ballot.round ≤ n'.ballot.round &&
            (n'.ballot == n.ballot || n.ballot.round < n'.ballot.round)
        if fresh then [] else ["ballotsFresh"] else []) := by
    simp [mapNode, beq_img_eq hπ, hbeqBallot,
      show ∀ b : Ballot, (mapBallot π b).round = b.round from fun b => rfl,
      show ∀ b : Ballot, (mapBallot π b).node = img π b.node from fun b => rfl]
  unfold lapsesOf
  repeat (first
    | exact hc1
    | exact hc2
    | exact hc3
    | exact hc4
    | exact hc5
    | exact hc6
    | congr 1)

/-! ## The input alphabet -/

def ballotBound (cfg : Cfg) (b : Ballot) : Prop :=
  b.node < cfg.proposers ∧ 1 ≤ b.round ∧ b.round ≤ cfg.timeouts + 1

def msgAlpha (cfg : Cfg) : Msg → Prop
  | .prepare b => ballotBound cfg b
  | .promise b acc => ballotBound cfg b ∧ (acc = none ∨
      ∃ b' v, acc = some (b', v) ∧ ballotBound cfg b' ∧ ∃ i < cfg.proposers, v = ownValue i)
  | .nack b q => ballotBound cfg b ∧ ballotBound cfg q
  | .accept b v => ballotBound cfg b ∧ ∃ i < cfg.proposers, v = ownValue i
  | .accepted b => ballotBound cfg b
  | .decided v => ∃ i < cfg.proposers, v = ownValue i

def packetAlpha (cfg : Cfg) (p : Packet) : Prop :=
  p.src < cfg.nodes ∧ p.dst < cfg.nodes ∧ msgAlpha cfg p.msg

theorem mem_ballots_iff {cfg : Cfg} {b : Ballot} :
    b ∈ ballots cfg ↔ ballotBound cfg b := by
  simp only [ballots, List.mem_flatMap, List.mem_map, List.mem_range, ballotBound]
  constructor
  · rintro ⟨r, ⟨r0, hr0, rfl⟩, i, hi, rfl⟩
    exact ⟨hi, by show 1 ≤ r0 + 1; omega, by show r0 + 1 ≤ cfg.timeouts + 1; omega⟩
  · rintro ⟨hnode, h1, h2⟩
    exact ⟨b.round, ⟨b.round - 1, by omega, by omega⟩, b.node, hnode, rfl⟩

theorem mem_acceptedReports_iff {cfg : Cfg} {acc : Option (Ballot × Value)} :
    acc ∈ acceptedReports cfg ↔ acc = none ∨
      ∃ b' v, acc = some (b', v) ∧ ballotBound cfg b' ∧
        ∃ i < cfg.proposers, v = ownValue i := by
  simp only [acceptedReports, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro (rfl | ⟨b, hb, i, hi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨b, ownValue i, rfl, mem_ballots_iff.mp hb, i, hi, rfl⟩
  · rintro (rfl | ⟨b', v, rfl, hb', i, hi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨b', mem_ballots_iff.mpr hb', i, hi, rfl⟩

theorem mem_alphabet_iff {cfg : Cfg} {p : Packet} :
    p ∈ alphabet cfg ↔ packetAlpha cfg p := by
  obtain ⟨src, dst, msg⟩ := p
  simp only [alphabet, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_append,
    packetAlpha]
  cases msg with
  | prepare b =>
    simp only [msgAlpha, ballotBound]
    constructor
    · rintro ⟨a, ha, b', hb', ((((h | h) | h) | h) | h) | h⟩
      · obtain ⟨t, ht, hpeq⟩ := h
        simp at hpeq
        obtain ⟨rfl, rfl, rfl⟩ := hpeq
        exact ⟨ha, hb', mem_ballots_iff.mp ht⟩
      · simp at h
      · simp at h
      · simp at h
      · simp at h
      · simp at h
    · rintro ⟨hsrc, hdst, hb⟩
      exact ⟨src, hsrc, dst, hdst,
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨b, mem_ballots_iff.mpr hb, rfl⟩))))⟩
  | promise b acc =>
    simp only [msgAlpha, ballotBound]
    constructor
    · rintro ⟨a, ha, b', hb', ((((h | h) | h) | h) | h) | h⟩
      · simp at h
      · obtain ⟨t, ht, acc', hacc', hpeq⟩ := h
        simp at hpeq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hpeq
        exact ⟨ha, hb', mem_ballots_iff.mp ht, mem_acceptedReports_iff.mp hacc'⟩
      · simp at h
      · simp at h
      · simp at h
      · simp at h
    · rintro ⟨hsrc, hdst, hb, hacc⟩
      exact ⟨src, hsrc, dst, hdst, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨b, mem_ballots_iff.mpr hb, acc, mem_acceptedReports_iff.mpr hacc, rfl⟩))))⟩
  | nack b q =>
    simp only [msgAlpha, ballotBound]
    constructor
    · rintro ⟨a, ha, b', hb', ((((h | h) | h) | h) | h) | h⟩
      · simp at h
      · simp at h
      · obtain ⟨t, ht, q', hq', hpeq⟩ := h
        simp at hpeq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hpeq
        exact ⟨ha, hb', mem_ballots_iff.mp ht, mem_ballots_iff.mp hq'⟩
      · simp at h
      · simp at h
      · simp at h
    · rintro ⟨hsrc, hdst, hb, hq⟩
      exact ⟨src, hsrc, dst, hdst, Or.inl (Or.inl (Or.inl (Or.inr
        ⟨b, mem_ballots_iff.mpr hb, q, mem_ballots_iff.mpr hq, rfl⟩)))⟩
  | accept b v =>
    simp only [msgAlpha, ballotBound]
    constructor
    · rintro ⟨a, ha, b', hb', ((((h | h) | h) | h) | h) | h⟩
      · simp at h
      · simp at h
      · simp at h
      · obtain ⟨t, ht, w, hw, hpeq⟩ := h
        obtain ⟨i, hi, hwi⟩ := hw
        simp at hpeq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hpeq
        exact ⟨ha, hb', mem_ballots_iff.mp ht, i, hi, hwi.symm⟩
      · simp at h
      · simp at h
    · rintro ⟨hsrc, hdst, hb, i, hi, rfl⟩
      exact ⟨src, hsrc, dst, hdst, Or.inl (Or.inl (Or.inr
        ⟨b, mem_ballots_iff.mpr hb, ownValue i, by exact ⟨i, hi, rfl⟩, rfl⟩))⟩
  | accepted b =>
    simp only [msgAlpha, ballotBound]
    constructor
    · rintro ⟨a, ha, b', hb', ((((h | h) | h) | h) | h) | h⟩
      · simp at h
      · simp at h
      · simp at h
      · simp at h
      · obtain ⟨t, ht, hpeq⟩ := h
        simp at hpeq
        obtain ⟨rfl, rfl, rfl⟩ := hpeq
        exact ⟨ha, hb', mem_ballots_iff.mp ht⟩
      · simp at h
    · rintro ⟨hsrc, hdst, hb⟩
      exact ⟨src, hsrc, dst, hdst, Or.inl (Or.inr
        ⟨b, mem_ballots_iff.mpr hb, rfl⟩)⟩
  | decided v =>
    simp only [msgAlpha, ballotBound]
    constructor
    · rintro ⟨a, ha, b', hb', ((((h | h) | h) | h) | h) | h⟩
      · simp at h
      · simp at h
      · simp at h
      · simp at h
      · simp at h
      · obtain ⟨w, hw, hpeq⟩ := h
        obtain ⟨i, hi, hwi⟩ := hw
        simp at hpeq
        obtain ⟨rfl, rfl, rfl⟩ := hpeq
        exact ⟨ha, hb', i, hi, hwi.symm⟩
    · rintro ⟨hsrc, hdst, i, hi, rfl⟩
      exact ⟨src, hsrc, dst, hdst, Or.inr ⟨ownValue i, by exact ⟨i, hi, rfl⟩, rfl⟩⟩

theorem packetAlpha_packetWF {cfg : Cfg} {p : Packet} (h : packetAlpha cfg p) :
    packetWF cfg p := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  cases p with | mk src dst msg =>
  cases msg with
  | prepare b => exact h3.1
  | promise b acc =>
    obtain ⟨hb, hacc⟩ := h3
    refine ⟨hb.1, ?_⟩
    intro b' v hb'
    cases hacc with
    | inl hh =>
      subst hh
      simp at hb'
    | inr hh =>
      obtain ⟨b0, v0, hh0, hb0, -⟩ := hh
      rw [hh0] at hb'
      simp at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact hb0.1
  | nack b q => exact ⟨h3.1.1, h3.2.1⟩
  | accept b v => exact h3.1.1
  | accepted b => exact h3.1
  | decided v => trivial

theorem alphabet_packetWF {cfg : Cfg} {p : Packet} (hp : p ∈ alphabet cfg) :
    packetWF cfg p :=
  packetAlpha_packetWF (mem_alphabet_iff.mp hp)

theorem alphabet_mapPacket {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    {p : Packet} (hp : p ∈ alphabet cfg) : mapPacket π p ∈ alphabet cfg := by
  rw [mem_alphabet_iff] at hp ⊢
  obtain ⟨hsrc, hdst, hmsg⟩ := hp
  refine ⟨hπ.img_lt hsrc, hπ.img_lt hdst, ?_⟩
  cases p with | mk src dst msg =>
  cases msg with
  | prepare b =>
    obtain ⟨hb, hb1, hb2⟩ := hmsg
    simp only [mapPacket, mapMsg, mapBallot_fix hπ hb, msgAlpha, ballotBound]
    exact ⟨hb, hb1, hb2⟩
  | promise b acc =>
    obtain ⟨⟨hb, hb1, hb2⟩, hacc⟩ := hmsg
    cases acc with
    | none =>
      simp only [mapPacket, mapMsg, mapBallot_fix hπ hb, mapAcc, msgAlpha, ballotBound]
      exact ⟨⟨hb, hb1, hb2⟩, Or.inl trivial⟩
    | some a =>
      obtain ⟨b', v⟩ := a
      cases hacc with
      | inl hh => simp at hh
      | inr hh =>
        obtain ⟨b0, v0, hh0, hb0, hv0⟩ := hh
        simp at hh0
        obtain ⟨rfl, rfl⟩ := hh0
        have hb'P : b'.node < cfg.proposers := hb0.1
        simp only [mapPacket, mapMsg, mapBallot_fix hπ hb, mapAcc,
          mapBallot_fix hπ hb'P, msgAlpha, ballotBound]
        exact ⟨⟨hb, hb1, hb2⟩, Or.inr ⟨b', v, rfl, hb0, hv0⟩⟩
  | nack b q =>
    obtain ⟨⟨hb, hb1, hb2⟩, ⟨hq, hq1, hq2⟩⟩ := hmsg
    simp only [mapPacket, mapMsg, mapBallot_fix hπ hb, mapBallot_fix hπ hq, msgAlpha,
      ballotBound]
    exact ⟨⟨hb, hb1, hb2⟩, ⟨hq, hq1, hq2⟩⟩
  | accept b v =>
    obtain ⟨⟨hb, hb1, hb2⟩, hv⟩ := hmsg
    simp only [mapPacket, mapMsg, mapBallot_fix hπ hb, msgAlpha, ballotBound]
    exact ⟨⟨hb, hb1, hb2⟩, hv⟩
  | accepted b =>
    obtain ⟨hb, hb1, hb2⟩ := hmsg
    simp only [mapPacket, mapMsg, mapBallot_fix hπ hb, msgAlpha, ballotBound]
    exact ⟨hb, hb1, hb2⟩
  | decided v =>
    exact hmsg

/-- The node of `mapSt π s` at a proposer position is the mapped node
there (proposers are fixed pointwise). -/
theorem mapSt_nodes_getElem?_proposer {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    (hPN : cfg.proposers ≤ cfg.nodes) {s : St} (hs : WF cfg s) {i : Nat}
    (hi : i < cfg.proposers) :
    (mapSt π s).nodes[i]? = some (mapNode π (s.nodes[i]'(by
      rw [hs.1]
      exact Nat.lt_of_lt_of_le hi hPN))) := by
  have hlen : i < (mapSt π s).nodes.length := by
    rw [mapSt_nodes_eq]
    simp [hs.1, Nat.lt_of_lt_of_le hi hPN]
  rw [List.getElem?_eq_getElem hlen, getElem_eq_getD hlen (Node.init 0 []),
    mapSt_nodes_getD hs (Nat.lt_of_lt_of_le hi hPN) (Node.init 0 [])]
  have hidx : π.idxOf i = i := by
    have h1 := hπ.idxOf_img (Nat.lt_of_lt_of_le hi hPN)
    rwa [hπ.2 i hi] at h1
  rw [hidx, ← getElem_eq_getD (show i < s.nodes.length by have := hs.1; omega)]

theorem mem_inputs_propose {cfg : Cfg} {i : NodeId}
    (h : Ev.propose i ∈ inputs cfg) : i < cfg.proposers := by
  simp only [inputs, List.mem_append, List.mem_map, List.mem_range] at h
  obtain ((⟨k, hk, hkeq⟩ | ⟨k, hk, hkeq⟩) | ⟨p, hp, hpeq⟩) := h
  · injection hkeq with hh
    subst hh
    exact hk
  · injection hkeq
  · injection hpeq

theorem mem_inputs_timeout {cfg : Cfg} {i : NodeId}
    (h : Ev.timeout i ∈ inputs cfg) : i < cfg.nodes := by
  simp only [inputs, List.mem_append, List.mem_map, List.mem_range] at h
  obtain ((⟨k, hk, hkeq⟩ | ⟨k, hk, hkeq⟩) | ⟨p, hp, hpeq⟩) := h
  · injection hkeq
  · injection hkeq with hh
    subst hh
    exact hk
  · injection hpeq

theorem mem_inputs_deliver {cfg : Cfg} {p : Packet}
    (h : Ev.deliver p ∈ inputs cfg) : p ∈ alphabet cfg := by
  simp only [inputs, List.mem_append, List.mem_map, List.mem_range] at h
  obtain ((⟨k, hk, hkeq⟩ | ⟨k, hk, hkeq⟩) | ⟨p', hp', hpeq⟩) := h
  · injection hkeq
  · injection hkeq
  · injection hpeq with hh
    subst hh
    exact hp'

/-- `enabled` commutes with `mapSt π`/`mapEv π` on well-formed states
and inputs in the alphabet. -/
theorem enabled_mapSt {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    (hPN : cfg.proposers ≤ cfg.nodes) {s : St} (hs : WF cfg s) {e : Ev}
    (he : e ∈ inputs cfg) :
    enabled cfg (toExplore (mapSt π s)) (mapEv π e) = enabled cfg (toExplore s) e := by
  have hlen : s.nodes.length = cfg.nodes := hs.1
  cases e with
  | propose i =>
    have hi : i < cfg.proposers := mem_inputs_propose he
    simp [enabled, mapEv, toExplore, mapSt_nodes_getElem?_proposer hπ hPN hs hi,
      List.getElem?_eq_getElem (show i < s.nodes.length by rw [hlen]; exact Nat.lt_of_lt_of_le hi hPN), mapNode, hi]
  | timeout i =>
    have hi : i < cfg.nodes := mem_inputs_timeout he
    have hnodeM : (mapSt π s).nodes[img π i]? =
        some (mapNode π (s.nodes[i]'(by rw [hlen]; exact hi))) := by
      have h1 : (mapSt π s).nodes.getD (img π i) (Node.init 0 []) =
          mapNode π (s.nodes.getD (π.idxOf (img π i)) (Node.init 0 [])) :=
        mapSt_nodes_getD hs (hπ.img_lt hi) (Node.init 0 [])
      have hlenM : img π i < (mapSt π s).nodes.length := by
        rw [mapSt_nodes_eq]
        simp [hlen, hπ.img_lt hi]
      rw [List.getElem?_eq_getElem hlenM, getElem_eq_getD hlenM (Node.init 0 []), h1,
        hπ.idxOf_img hi, ← getElem_eq_getD (show i < s.nodes.length by rw [hlen]; exact hi)]
    have htime : (mapSt π s).timeouts = s.timeouts := rfl
    simp [enabled, mapEv, toExplore, htime, hnodeM,
      List.getElem?_eq_getElem (show i < s.nodes.length by rw [hlen]; exact hi), mapNode]
    try rfl
  | deliver p =>
    have hp' : p ∈ alphabet cfg := mem_inputs_deliver he
    simp [enabled, mapEv, toExplore, mapSt_sent_eq]
    simp only [canonPackets_mem, List.mem_map]
    constructor
    · rintro ⟨q, hq, hqq⟩
      have hqp : q = p := mapPacket_injective hπ hqq
      rwa [hqp] at hq
    · intro hp
      exact ⟨p, hp, rfl⟩

theorem Array_toList_set! {α : Type} (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).toList = a.toList.set i v := by
  simp [Array.set!_eq_setIfInBounds]

theorem getD_set_of_ne {α : Type} {l : List α} {i j : Nat} {v d : α} (h : j ≠ i) :
    (l.set i v).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, show i ≠ j from fun hh => h hh.symm]

theorem getD_set_self {α : Type} {l : List α} {i : Nat} {v d : α} (h : i < l.length) :
    (l.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, h]

/-- What `State.apply` does, when the node exists: nodes, sent, timeouts. -/
theorem Explore_apply_nodes {stepFn : Node → Event → Node × List Packet}
    {s : State} {i : NodeId} {e : Event} {n : Node} (hn : s.nodes[i]? = some n) :
    (s.apply stepFn i e).nodes = s.nodes.set! i (stepFn n e).1 ∧
    (∀ x, x ∈ (s.apply stepFn i e).sent ↔ x ∈ s.sent ∨ x ∈ (stepFn n e).2) ∧
    (s.apply stepFn i e).timeouts = s.timeouts := by
  have h1 := Examples.PaxosMachine.foldl_send_nodes (stepFn n e).2 { s with nodes := s.nodes.set! i (stepFn n e).1, nodesHash := s.nodesHash - nodeHash i n + nodeHash i (stepFn n e).1 }
  have h2 : ∀ x, x ∈ ((stepFn n e).2.foldl State.send { s with nodes := s.nodes.set! i (stepFn n e).1, nodesHash := s.nodesHash - nodeHash i n + nodeHash i (stepFn n e).1 }).sent ↔
      x ∈ s.sent ∨ x ∈ (stepFn n e).2 := by
    intro x
    rw [Examples.PaxosMachine.mem_foldl_send]
  have happly : s.apply stepFn i e = (stepFn n e).2.foldl State.send { s with nodes := s.nodes.set! i (stepFn n e).1, nodesHash := s.nodesHash - nodeHash i n + nodeHash i (stepFn n e).1 } := by
    simp [State.apply, hn]
  rw [happly]
  exact ⟨h1.1, h2, h1.2.2⟩

theorem Explore_step_nodes {stepFn : Node → Event → Node × List Packet}
    {s : State} {e : Ev} {i : NodeId} {pe : Event} {n : Node}
    (he : Examples.Explore.Paxos.step stepFn s e = s.apply stepFn i pe)
    (hn : s.nodes[i]? = some n) :
    (Examples.Explore.Paxos.step stepFn s e).nodes = s.nodes.set! i (stepFn n pe).1 ∧
    (∀ x, x ∈ (Examples.Explore.Paxos.step stepFn s e).sent ↔
      x ∈ s.sent ∨ x ∈ (stepFn n pe).2) := by
  rw [he]
  exact ⟨(Explore_apply_nodes hn).1, (Explore_apply_nodes hn).2.1⟩

theorem Array_getElem?_set!_self {α : Type} {a : Array α} {i : Nat} {v : α}
    (h : i < a.size) : (a.set! i v)[i]? = some v := by
  simp [Array.set!_eq_setIfInBounds, h]

theorem Array_getElem?_toArray {α : Type} {l : List α} (i : Nat) :
    l.toArray[i]? = l[i]? := by
  simp

/-- The machine step commutes with `mapSt π`/`mapEv π` on well-formed
states and inputs, for the real protocol step. -/
theorem stepSt_mapSt {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    (hPN : cfg.proposers ≤ cfg.nodes) {s : St} (hs : WF cfg s) {e : Ev}
    (he : e ∈ inputs cfg) :
    stepSt cfg Examples.Paxos.step (mapSt π s) (mapEv π e) =
    (stepSt cfg Examples.Paxos.step s e).map (mapSt π) := by
  have hlen : s.nodes.length = cfg.nodes := hs.1
  have henabled := enabled_mapSt hπ hPN hs he
  by_cases hdis : enabled cfg (toExplore s) e = true
  · simp only [stepSt, henabled, hdis, Bool.not_true, Bool.false_eq_true, if_false,
      ↓reduceIte, Option.map_some, Option.some.injEq]
    cases e with
  | propose i =>
    have hiP : i < cfg.proposers := mem_inputs_propose he
    obtain ⟨n, hn⟩ : ∃ n, s.nodes[i]? = some n :=
      ⟨s.nodes[i]'(by rw [hlen]; exact Nat.lt_of_lt_of_le hiP hPN),
        List.getElem?_eq_getElem _⟩
    have hnOrigT : (toExplore s).nodes[i]? = some n := by simpa [toExplore] using hn
    have hidxN : i < cfg.nodes := Nat.lt_of_lt_of_le hiP hPN
    have hidxMN : i < cfg.nodes := hidxN
    have hidxM : i = img π i := (hπ.2 i hiP).symm
    have hidxOf : π.idxOf i = i := by
      have h1 := hπ.idxOf_img hidxN
      rwa [hπ.2 i hiP] at h1
    have hnMapList : (mapSt π s).nodes[i]? = some (mapNode π n) := by
      have h1 : (mapSt π s).nodes.getD i (Node.init 0 []) =
          mapNode π (s.nodes.getD (π.idxOf i) (Node.init 0 [])) :=
        mapSt_nodes_getD hs hidxMN (Node.init 0 [])
      rw [hidxOf] at h1
      have hlenM : i < (mapSt π s).nodes.length := by
        rw [mapSt_nodes_eq]
        simp [hlen, hidxMN]
      have hnEq : n = s.nodes[i]'(show i < s.nodes.length by rw [hlen]; exact hidxN) :=
        Option.some.inj (hn.symm.trans (List.getElem?_eq_getElem _))
      rw [List.getElem?_eq_getElem hlenM, getElem_eq_getD hlenM (Node.init 0 []), h1,
        ← getElem_eq_getD (show i < s.nodes.length by rw [hlen]; exact hidxN), ← hnEq]
    have hnMapT : (toExplore (mapSt π s)).nodes[i]? = some (mapNode π n) := by
      simpa [toExplore] using hnMapList
    have hev : ∀ p, Event.propose (ownValue i) = .recv p → packetWF cfg p := by
      intro p hh
      simp at hh
    have hpropEv : ∀ v, Event.propose (ownValue i) = .propose v → i < cfg.proposers :=
      fun v _ => hiP
    have hcoreNodes : (Examples.Explore.Paxos.step step (toExplore s) (.propose i)).nodes =
        (toExplore s).nodes.set! i (step n (.propose (ownValue i))).1 :=
      (Explore_apply_nodes hnOrigT).1
    have hcoreSent : ∀ x, x ∈ (Examples.Explore.Paxos.step step (toExplore s) (.propose i)).sent ↔
        x ∈ s.sent ∨ x ∈ (step n (.propose (ownValue i))).2 :=
      (Explore_apply_nodes hnOrigT).2.1
    have hcoreNodesM : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.propose i)).nodes =
        (toExplore (mapSt π s)).nodes.set! i (step (mapNode π n) (.propose (ownValue i))).1 :=
      (Explore_apply_nodes hnMapT).1
    have hcoreSentM : ∀ x, x ∈ (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.propose i)).sent ↔
        x ∈ (mapSt π s).sent ∨ x ∈ (step (mapNode π n) (.propose (ownValue i))).2 :=
      (Explore_apply_nodes hnMapT).2.1
    have htimeEq : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.propose i)).timeouts =
        (Examples.Explore.Paxos.step step (toExplore s) (.propose i)).timeouts := by
      rw [show (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.propose i)).timeouts =
          s.timeouts from (Explore_apply_nodes hnMapT).2.2,
        show (Examples.Explore.Paxos.step step (toExplore s) (.propose i)).timeouts =
          s.timeouts from (Explore_apply_nodes hnOrigT).2.2]
    have hlookupOrig : (Examples.Explore.Paxos.step step (toExplore s) (.propose i)).nodes[i]? =
        some (step n (.propose (ownValue i))).1 := by
      rw [hcoreNodes]
      exact Array_getElem?_set!_self (by simp [toExplore, hlen]; exact Nat.lt_of_lt_of_le hiP hPN)
    have hlookupMap : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.propose i)).nodes[i]? =
        some (step (mapNode π n) (.propose (ownValue i))).1 := by
      rw [hcoreNodesM]
      exact Array_getElem?_set!_self (by simp [toExplore, mapSt_nodes_eq, hlen]; exact Nat.lt_of_lt_of_le hiP hPN)

    have hwfnode : nodeWF cfg i n := hs.2.1 i n hn
    have hstepNode : (Examples.Paxos.step (mapNode π n) (Event.propose (ownValue i))).1 =
        mapNode π (Examples.Paxos.step n (Event.propose (ownValue i))).1 ∧
        (Examples.Paxos.step (mapNode π n) (Event.propose (ownValue i))).2.Perm
          ((Examples.Paxos.step n (Event.propose (ownValue i))).2.map (mapPacket π)) :=
      step_mapNode hπ hidxN hwfnode hev
    have hstepWF := step_nodeWF hidxN hwfnode hev hpropEv
    have hwfnode' : nodeWF cfg i (Examples.Paxos.step n (Event.propose (ownValue i))).1 := hstepWF.1
    have hlapsesOf : lapsesOf (mapNode π n) (mapNode π (Examples.Paxos.step n (Event.propose (ownValue i))).1) (Event.propose (ownValue i))
        (Examples.Paxos.step (mapNode π n) (Event.propose (ownValue i))).2 =
        lapsesOf n (Examples.Paxos.step n (Event.propose (ownValue i))).1 (Event.propose (ownValue i)) (Examples.Paxos.step n (Event.propose (ownValue i))).2 :=
      lapsesOf_mapNode hπ hidxN hwfnode hwfnode' hev hstepWF.2 hstepNode.2
    have hsize : (Examples.Explore.Paxos.step step (toExplore s) (.propose i)).nodes.size = cfg.nodes := by
      rw [hcoreNodes]
      simp [toExplore, hlen]
    have hsizeM : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.propose i)).nodes.size = cfg.nodes := by
      rw [hcoreNodesM]
      simp [toExplore, mapSt_nodes_eq, hlen]
    have hcoreNodesList : (Examples.Explore.Paxos.step step (toExplore s) (.propose i)).nodes.toList =
        s.nodes.set i (Examples.Paxos.step n (Event.propose (ownValue i))).1 := by
      rw [hcoreNodes, Array_toList_set!, show (toExplore s).nodes.toList = s.nodes from by simp [toExplore]]
    have hcoreNodesMList : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.propose i)).nodes.toList =
        (mapSt π s).nodes.set i (Examples.Paxos.step (mapNode π n) (Event.propose (ownValue i))).1 := by
      rw [hcoreNodesM, Array_toList_set!, show (toExplore (mapSt π s)).nodes.toList = (mapSt π s).nodes from by simp [toExplore]]
    have hnodesEq : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.propose i)).nodes.toList =
        (mapSt π (ofExplore (Examples.Explore.Paxos.step step (toExplore s) (.propose i)) [])).nodes := by
      rw [mapSt_nodes_eq]
      have hlen' : (ofExplore (Examples.Explore.Paxos.step step (toExplore s) (.propose i)) []).nodes.length = cfg.nodes := by
        simp [ofExplore, mkSt, hsize]
      apply List.ext_getElem (by simp [hsizeM, hlen'])
      intro j hj1 hj2
      have hj : j < cfg.nodes := by
        have h1 := hj1
        simp [hsizeM] at h1
        exact h1
      rw [getElem_eq_getD hj1 (Node.init 0 []), getElem_eq_getD hj2 (Node.init 0 [])]
      by_cases hji : j = i
      · rw [hji]
        rw [hcoreNodesMList,
          getD_set_self (show i < (mapSt π s).nodes.length by
            rw [mapSt_nodes_eq]; simp [hlen, hidxMN]),
          getD_map_range, if_pos (by rw [hlen']; exact hidxMN),
          show (ofExplore (Examples.Explore.Paxos.step step (toExplore s) (.propose i)) []).nodes = (Examples.Explore.Paxos.step step (toExplore s) (.propose i)).nodes.toList from rfl,
          hidxOf, hcoreNodesList,
          getD_set_self (show i < s.nodes.length by rw [hlen]; exact hidxN),
          hstepNode.1]
      · rw [hcoreNodesMList, getD_set_of_ne hji, mapSt_nodes_getD hs hj,
          getD_map_range, if_pos (by rw [hlen']; exact hj),
          show (ofExplore (Examples.Explore.Paxos.step step (toExplore s) (.propose i)) []).nodes = (Examples.Explore.Paxos.step step (toExplore s) (.propose i)).nodes.toList from rfl]
        have hne : π.idxOf j ≠ i := by
          intro hh
          apply hji
          have h1 : j = img π i := by
            rw [← hπ.img_idxOf hj, hh]
          rw [h1]
          exact hidxM.symm
        rw [hcoreNodesList, getD_set_of_ne hne]
    have hsentEq : canonPackets (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.propose i)).sent =
        canonPackets ((canonPackets (Examples.Explore.Paxos.step step (toExplore s) (.propose i)).sent).map (mapPacket π)) := by
      apply canonPackets_eq_of_mem
      intro x
      simp only [canonPackets_mem, hcoreSentM, List.mem_map, mapSt_sent_eq, hcoreSent]
      constructor
      · rintro (hx | hx)
        · obtain ⟨q, hq, hqq⟩ := hx
          exact ⟨q, Or.inl hq, hqq⟩
        · have hx2 : x ∈ (Examples.Paxos.step n (Event.propose (ownValue i))).2.map (mapPacket π) :=
            hstepNode.2.mem_iff.mp hx
          simp only [List.mem_map] at hx2
          obtain ⟨q, hq, hqq⟩ := hx2
          exact ⟨q, Or.inr hq, hqq⟩
      · rintro ⟨q, (hq | hq), hqq⟩
        · left
          exact ⟨q, hq, hqq⟩
        · right
          exact hstepNode.2.mem_iff.mpr (List.mem_map.2 ⟨q, hq, hqq⟩)
    apply eq_of_canonSt_of_components (canonSt_mkSt _ _ _ _) (canonSt_mapSt π _)
    · exact hnodesEq
    · exact hsentEq
    · exact htimeEq
    · simp [atEvent, mapEv, mapPacket, hnMapT, hlookupMap, hnOrigT, hlookupOrig,
        hlapsesOf, hstepNode.1, ofExplore, mkSt, show ∀ t : St, (mapSt π t).lapses = t.lapses from fun t => rfl]
  | timeout i =>
    have hiN : i < cfg.nodes := mem_inputs_timeout he
    obtain ⟨n, hn⟩ : ∃ n, s.nodes[i]? = some n :=
      ⟨s.nodes[i]'(by rw [hlen]; exact hiN), List.getElem?_eq_getElem _⟩
    have hnOrigT : (toExplore s).nodes[i]? = some n := by simpa [toExplore] using hn
    have hidxN : i < cfg.nodes := hiN
    have hidxMN : img π i < cfg.nodes := hπ.img_lt hiN
    have hidxM : img π i = img π i := rfl
    have hidxOf : π.idxOf (img π i) = i := hπ.idxOf_img hidxN
    have hnMapList : (mapSt π s).nodes[img π i]? = some (mapNode π n) := by
      have h1 : (mapSt π s).nodes.getD (img π i) (Node.init 0 []) =
          mapNode π (s.nodes.getD (π.idxOf (img π i)) (Node.init 0 [])) :=
        mapSt_nodes_getD hs hidxMN (Node.init 0 [])
      rw [hidxOf] at h1
      have hlenM : img π i < (mapSt π s).nodes.length := by
        rw [mapSt_nodes_eq]
        simp [hlen, hidxMN]
      have hnEq : n = s.nodes[i]'(show i < s.nodes.length by rw [hlen]; exact hidxN) :=
        Option.some.inj (hn.symm.trans (List.getElem?_eq_getElem _))
      rw [List.getElem?_eq_getElem hlenM, getElem_eq_getD hlenM (Node.init 0 []), h1,
        ← getElem_eq_getD (show i < s.nodes.length by rw [hlen]; exact hidxN), ← hnEq]
    have hnMapT : (toExplore (mapSt π s)).nodes[img π i]? = some (mapNode π n) := by
      simpa [toExplore] using hnMapList
    have hev : ∀ p, Event.timeout = .recv p → packetWF cfg p := by
      intro p hh
      simp at hh
    have hpropEv : ∀ v, Event.timeout = .propose v → i < cfg.proposers := by
      intro v hh
      simp at hh
    have hcoreNodes : (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)).nodes =
        (toExplore s).nodes.set! i (step n .timeout).1 := by
      simp [Examples.Explore.Paxos.step, (Explore_apply_nodes hnOrigT).1]
    have hcoreSent : ∀ x, x ∈ (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)).sent ↔
        x ∈ s.sent ∨ x ∈ (step n .timeout).2 := by
      intro x
      simp [Examples.Explore.Paxos.step, show (toExplore s).sent = s.sent from rfl, (Explore_apply_nodes hnOrigT).2.1]
    have hcoreNodesM : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.timeout (img π i))).nodes =
        (toExplore (mapSt π s)).nodes.set! (img π i) (step (mapNode π n) .timeout).1 := by
      simp [Examples.Explore.Paxos.step, (Explore_apply_nodes hnMapT).1]
    have hcoreSentM : ∀ x, x ∈ (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.timeout (img π i))).sent ↔
        x ∈ (mapSt π s).sent ∨ x ∈ (step (mapNode π n) .timeout).2 := by
      intro x
      simp [Examples.Explore.Paxos.step, show (toExplore (mapSt π s)).sent = (mapSt π s).sent from rfl, (Explore_apply_nodes hnMapT).2.1]
    have htimeEq : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.timeout (img π i))).timeouts =
        (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)).timeouts := by
      have h1 : (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)).timeouts =
          s.timeouts + 1 := by
        simp [Examples.Explore.Paxos.step, show (toExplore s).timeouts = s.timeouts from rfl, (Explore_apply_nodes hnOrigT).2.2]
      have h2 : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.timeout (img π i))).timeouts =
          s.timeouts + 1 := by
        simp [Examples.Explore.Paxos.step, show (toExplore (mapSt π s)).timeouts = s.timeouts from rfl, (Explore_apply_nodes hnMapT).2.2]
      rw [h1, h2]
    have hlookupOrig : (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)).nodes[i]? =
        some (step n .timeout).1 := by
      rw [hcoreNodes]
      exact Array_getElem?_set!_self (by simp [toExplore, hlen, hiN])
    have hlookupMap : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.timeout (img π i))).nodes[img π i]? =
        some (step (mapNode π n) .timeout).1 := by
      rw [hcoreNodesM]
      exact Array_getElem?_set!_self (by simp [toExplore, mapSt_nodes_eq, hlen, hπ.img_lt hiN])

    have hwfnode : nodeWF cfg i n := hs.2.1 i n hn
    have hstepNode : (Examples.Paxos.step (mapNode π n) Event.timeout).1 =
        mapNode π (Examples.Paxos.step n Event.timeout).1 ∧
        (Examples.Paxos.step (mapNode π n) Event.timeout).2.Perm
          ((Examples.Paxos.step n Event.timeout).2.map (mapPacket π)) :=
      step_mapNode hπ hidxN hwfnode hev
    have hstepWF := step_nodeWF hidxN hwfnode hev hpropEv
    have hwfnode' : nodeWF cfg i (Examples.Paxos.step n Event.timeout).1 := hstepWF.1
    have hlapsesOf : lapsesOf (mapNode π n) (mapNode π (Examples.Paxos.step n Event.timeout).1) Event.timeout
        (Examples.Paxos.step (mapNode π n) Event.timeout).2 =
        lapsesOf n (Examples.Paxos.step n Event.timeout).1 Event.timeout (Examples.Paxos.step n Event.timeout).2 :=
      lapsesOf_mapNode hπ hidxN hwfnode hwfnode' hev hstepWF.2 hstepNode.2
    have hsize : (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)).nodes.size = cfg.nodes := by
      rw [hcoreNodes]
      simp [toExplore, hlen]
    have hsizeM : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.timeout (img π i))).nodes.size = cfg.nodes := by
      rw [hcoreNodesM]
      simp [toExplore, mapSt_nodes_eq, hlen]
    have hcoreNodesList : (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)).nodes.toList =
        s.nodes.set i (Examples.Paxos.step n Event.timeout).1 := by
      rw [hcoreNodes, Array_toList_set!, show (toExplore s).nodes.toList = s.nodes from by simp [toExplore]]
    have hcoreNodesMList : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.timeout (img π i))).nodes.toList =
        (mapSt π s).nodes.set (img π i) (Examples.Paxos.step (mapNode π n) Event.timeout).1 := by
      rw [hcoreNodesM, Array_toList_set!, show (toExplore (mapSt π s)).nodes.toList = (mapSt π s).nodes from by simp [toExplore]]
    have hnodesEq : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.timeout (img π i))).nodes.toList =
        (mapSt π (ofExplore (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)) [])).nodes := by
      rw [mapSt_nodes_eq]
      have hlen' : (ofExplore (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)) []).nodes.length = cfg.nodes := by
        simp [ofExplore, mkSt, hsize]
      apply List.ext_getElem (by simp [hsizeM, hlen'])
      intro j hj1 hj2
      have hj : j < cfg.nodes := by
        have h1 := hj1
        simp [hsizeM] at h1
        exact h1
      rw [getElem_eq_getD hj1 (Node.init 0 []), getElem_eq_getD hj2 (Node.init 0 [])]
      by_cases hji : j = img π i
      · rw [hji]
        rw [hcoreNodesMList,
          getD_set_self (show img π i < (mapSt π s).nodes.length by
            rw [mapSt_nodes_eq]; simp [hlen, hidxMN]),
          getD_map_range, if_pos (by rw [hlen']; exact hidxMN),
          show (ofExplore (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)) []).nodes = (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)).nodes.toList from rfl,
          hidxOf, hcoreNodesList,
          getD_set_self (show i < s.nodes.length by rw [hlen]; exact hidxN),
          hstepNode.1]
      · rw [hcoreNodesMList, getD_set_of_ne hji, mapSt_nodes_getD hs hj,
          getD_map_range, if_pos (by rw [hlen']; exact hj),
          show (ofExplore (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)) []).nodes = (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)).nodes.toList from rfl]
        have hne : π.idxOf j ≠ i := by
          intro hh
          apply hji
          have h1 : j = img π i := by
            rw [← hπ.img_idxOf hj, hh]
          rw [h1]
        rw [hcoreNodesList, getD_set_of_ne hne]
    have hsentEq : canonPackets (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.timeout (img π i))).sent =
        canonPackets ((canonPackets (Examples.Explore.Paxos.step step (toExplore s) (.timeout i)).sent).map (mapPacket π)) := by
      apply canonPackets_eq_of_mem
      intro x
      simp only [canonPackets_mem, hcoreSentM, List.mem_map, mapSt_sent_eq, hcoreSent]
      constructor
      · rintro (hx | hx)
        · obtain ⟨q, hq, hqq⟩ := hx
          exact ⟨q, Or.inl hq, hqq⟩
        · have hx2 : x ∈ (Examples.Paxos.step n Event.timeout).2.map (mapPacket π) :=
            hstepNode.2.mem_iff.mp hx
          simp only [List.mem_map] at hx2
          obtain ⟨q, hq, hqq⟩ := hx2
          exact ⟨q, Or.inr hq, hqq⟩
      · rintro ⟨q, (hq | hq), hqq⟩
        · left
          exact ⟨q, hq, hqq⟩
        · right
          exact hstepNode.2.mem_iff.mpr (List.mem_map.2 ⟨q, hq, hqq⟩)
    apply eq_of_canonSt_of_components (canonSt_mkSt _ _ _ _) (canonSt_mapSt π _)
    · exact hnodesEq
    · exact hsentEq
    · exact htimeEq
    · simp [atEvent, mapEv, mapPacket, hnMapT, hlookupMap, hnOrigT, hlookupOrig,
        hlapsesOf, hstepNode.1, ofExplore, mkSt, show ∀ t : St, (mapSt π t).lapses = t.lapses from fun t => rfl]
  | deliver p =>
    have hpAlpha : p ∈ alphabet cfg := mem_inputs_deliver he
    have hpWF : packetWF cfg p := alphabet_packetWF hpAlpha
    have hdstN : p.dst < cfg.nodes := hpWF.2.1
    obtain ⟨n, hn⟩ : ∃ n, s.nodes[p.dst]? = some n :=
      ⟨s.nodes[p.dst]'(by rw [hlen]; exact hdstN), List.getElem?_eq_getElem _⟩
    have hnOrigT : (toExplore s).nodes[p.dst]? = some n := by simpa [toExplore] using hn
    have hidxN : p.dst < cfg.nodes := hdstN
    have hidxMN : img π p.dst < cfg.nodes := hπ.img_lt hdstN
    have hidxM : img π p.dst = img π p.dst := rfl
    have hidxOf : π.idxOf (img π p.dst) = p.dst := hπ.idxOf_img hidxN
    have hnMapList : (mapSt π s).nodes[img π p.dst]? = some (mapNode π n) := by
      have h1 : (mapSt π s).nodes.getD (img π p.dst) (Node.init 0 []) =
          mapNode π (s.nodes.getD (π.idxOf (img π p.dst)) (Node.init 0 [])) :=
        mapSt_nodes_getD hs hidxMN (Node.init 0 [])
      rw [hidxOf] at h1
      have hlenM : img π p.dst < (mapSt π s).nodes.length := by
        rw [mapSt_nodes_eq]
        simp [hlen, hidxMN]
      have hnEq : n = s.nodes[p.dst]'(show p.dst < s.nodes.length by rw [hlen]; exact hidxN) :=
        Option.some.inj (hn.symm.trans (List.getElem?_eq_getElem _))
      rw [List.getElem?_eq_getElem hlenM, getElem_eq_getD hlenM (Node.init 0 []), h1,
        ← getElem_eq_getD (show p.dst < s.nodes.length by rw [hlen]; exact hidxN), ← hnEq]
    have hnMapT : (toExplore (mapSt π s)).nodes[img π p.dst]? = some (mapNode π n) := by
      simpa [toExplore] using hnMapList
    have hev : ∀ q, Event.recv p = .recv q → packetWF cfg q := by
      intro q hh
      injection hh with hh2
      subst hh2
      exact hpWF
    have hpropEv : ∀ v, Event.recv p = .propose v → p.dst < cfg.proposers := by
      intro v hh
      simp at hh
    have hcoreNodes : (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)).nodes =
        (toExplore s).nodes.set! p.dst (step n (.recv p)).1 :=
      (Explore_apply_nodes hnOrigT).1
    have hcoreSent : ∀ x, x ∈ (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)).sent ↔
        x ∈ s.sent ∨ x ∈ (step n (.recv p)).2 :=
      (Explore_apply_nodes hnOrigT).2.1
    have hcoreNodesM : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.deliver ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).nodes =
        (toExplore (mapSt π s)).nodes.set! (img π p.dst) (step (mapNode π n) (.recv ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).1 :=
      (Explore_apply_nodes hnMapT).1
    have hcoreSentM : ∀ x, x ∈ (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.deliver ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).sent ↔
        x ∈ (mapSt π s).sent ∨ x ∈ (step (mapNode π n) (.recv ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).2 :=
      (Explore_apply_nodes hnMapT).2.1
    have htimeEq : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.deliver ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).timeouts =
        (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)).timeouts := by
      rw [show (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.deliver ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).timeouts =
          s.timeouts from (Explore_apply_nodes hnMapT).2.2,
        show (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)).timeouts =
          s.timeouts from (Explore_apply_nodes hnOrigT).2.2]
    have hlookupOrig : (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)).nodes[p.dst]? =
        some (step n (.recv p)).1 := by
      rw [hcoreNodes]
      exact Array_getElem?_set!_self (by simp [toExplore, hlen, hdstN])
    have hlookupMap : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.deliver ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).nodes[img π p.dst]? =
        some (step (mapNode π n) (.recv ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).1 := by
      rw [hcoreNodesM]
      exact Array_getElem?_set!_self (by simp [toExplore, mapSt_nodes_eq, hlen, hπ.img_lt hdstN])

    have hwfnode : nodeWF cfg p.dst n := hs.2.1 p.dst n hn
    have hstepNode : (Examples.Paxos.step (mapNode π n) (Event.recv ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).1 =
        mapNode π (Examples.Paxos.step n (Event.recv p)).1 ∧
        (Examples.Paxos.step (mapNode π n) (Event.recv ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).2.Perm
          ((Examples.Paxos.step n (Event.recv p)).2.map (mapPacket π)) :=
      step_mapNode hπ hidxN hwfnode hev
    have hstepWF := step_nodeWF hidxN hwfnode hev hpropEv
    have hwfnode' : nodeWF cfg p.dst (Examples.Paxos.step n (Event.recv p)).1 := hstepWF.1
    have hlapsesOf : lapsesOf (mapNode π n) (mapNode π (Examples.Paxos.step n (Event.recv p)).1) (Event.recv ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)
        (Examples.Paxos.step (mapNode π n) (Event.recv ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).2 =
        lapsesOf n (Examples.Paxos.step n (Event.recv p)).1 (Event.recv p) (Examples.Paxos.step n (Event.recv p)).2 :=
      lapsesOf_mapNode hπ hidxN hwfnode hwfnode' hev hstepWF.2 hstepNode.2
    have hsize : (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)).nodes.size = cfg.nodes := by
      rw [hcoreNodes]
      simp [toExplore, hlen]
    have hsizeM : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.deliver ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).nodes.size = cfg.nodes := by
      rw [hcoreNodesM]
      simp [toExplore, mapSt_nodes_eq, hlen]
    have hcoreNodesList : (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)).nodes.toList =
        s.nodes.set p.dst (Examples.Paxos.step n (Event.recv p)).1 := by
      rw [hcoreNodes, Array_toList_set!, show (toExplore s).nodes.toList = s.nodes from by simp [toExplore]]
    have hcoreNodesMList : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.deliver ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).nodes.toList =
        (mapSt π s).nodes.set (img π p.dst) (Examples.Paxos.step (mapNode π n) (Event.recv ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).1 := by
      rw [hcoreNodesM, Array_toList_set!, show (toExplore (mapSt π s)).nodes.toList = (mapSt π s).nodes from by simp [toExplore]]
    have hnodesEq : (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.deliver ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).nodes.toList =
        (mapSt π (ofExplore (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)) [])).nodes := by
      rw [mapSt_nodes_eq]
      have hlen' : (ofExplore (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)) []).nodes.length = cfg.nodes := by
        simp [ofExplore, mkSt, hsize]
      apply List.ext_getElem (by simp [hsizeM, hlen'])
      intro j hj1 hj2
      have hj : j < cfg.nodes := by
        have h1 := hj1
        simp [hsizeM] at h1
        exact h1
      rw [getElem_eq_getD hj1 (Node.init 0 []), getElem_eq_getD hj2 (Node.init 0 [])]
      by_cases hji : j = img π p.dst
      · rw [hji]
        rw [hcoreNodesMList,
          getD_set_self (show img π p.dst < (mapSt π s).nodes.length by
            rw [mapSt_nodes_eq]; simp [hlen, hidxMN]),
          getD_map_range, if_pos (by rw [hlen']; exact hidxMN),
          show (ofExplore (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)) []).nodes = (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)).nodes.toList from rfl,
          hidxOf, hcoreNodesList,
          getD_set_self (show p.dst < s.nodes.length by rw [hlen]; exact hidxN),
          hstepNode.1]
      · rw [hcoreNodesMList, getD_set_of_ne hji, mapSt_nodes_getD hs hj,
          getD_map_range, if_pos (by rw [hlen']; exact hj),
          show (ofExplore (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)) []).nodes = (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)).nodes.toList from rfl]
        have hne : π.idxOf j ≠ p.dst := by
          intro hh
          apply hji
          have h1 : j = img π p.dst := by
            rw [← hπ.img_idxOf hj, hh]
          rw [h1]
        rw [hcoreNodesList, getD_set_of_ne hne]
    have hsentEq : canonPackets (Examples.Explore.Paxos.step step (toExplore (mapSt π s)) (.deliver ⟨img π p.src, img π p.dst, mapMsg π p.msg⟩)).sent =
        canonPackets ((canonPackets (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)).sent).map (mapPacket π)) := by
      apply canonPackets_eq_of_mem
      intro x
      simp only [canonPackets_mem, hcoreSentM, List.mem_map, mapSt_sent_eq, hcoreSent]
      constructor
      · rintro (hx | hx)
        · obtain ⟨q, hq, hqq⟩ := hx
          exact ⟨q, Or.inl hq, hqq⟩
        · have hx2 : x ∈ (Examples.Paxos.step n (Event.recv p)).2.map (mapPacket π) :=
            hstepNode.2.mem_iff.mp hx
          simp only [List.mem_map] at hx2
          obtain ⟨q, hq, hqq⟩ := hx2
          exact ⟨q, Or.inr hq, hqq⟩
      · rintro ⟨q, (hq | hq), hqq⟩
        · left
          exact ⟨q, hq, hqq⟩
        · right
          exact hstepNode.2.mem_iff.mpr (List.mem_map.2 ⟨q, hq, hqq⟩)
    apply eq_of_canonSt_of_components (canonSt_mkSt _ _ _ _) (canonSt_mapSt π _)
    · exact hnodesEq
    · exact hsentEq
    · exact htimeEq
    · simp [atEvent, mapEv, mapPacket, hnMapT, hlookupMap, hnOrigT, hlookupOrig,
        hlapsesOf, hstepNode.1, ofExplore, mkSt, show ∀ t : St, (mapSt π t).lapses = t.lapses from fun t => rfl]
  · have hdisF : enabled cfg (toExplore s) e = false := by
      cases hh : enabled cfg (toExplore s) e with
      | false => rfl
      | true => exact absurd hh hdis
    simp [stepSt, henabled, hdisF]

/-- Well-formedness is preserved by the machine step. -/
theorem WF_stepSt {cfg : Cfg} (hPN : cfg.proposers ≤ cfg.nodes) {s : St} (hs : WF cfg s) {e : Ev}
    (he : e ∈ inputs cfg) {s' : St}
    (hstep : stepSt cfg Examples.Paxos.step s e = some s') : WF cfg s' := by
  have hlen : s.nodes.length = cfg.nodes := hs.1
  have henabled : enabled cfg (toExplore s) e = true := by
    by_cases hh : enabled cfg (toExplore s) e = true
    · exact hh
    · exfalso
      have hhF : enabled cfg (toExplore s) e = false := by
        cases h2 : enabled cfg (toExplore s) e with
        | false => rfl
        | true => exact absurd h2 hh
      simp [stepSt, hhF] at hstep
  have hs'eq : s' = ofExplore (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) e)
      (s.lapses ++ (match (toExplore s).nodes[(atEvent e).1]?,
          (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) e).nodes[(atEvent e).1]? with
        | some n, some n' => lapsesOf n n' (atEvent e).2 (Examples.Paxos.step n (atEvent e).2).2
        | _, _ => []).filter (!s.lapses.contains ·)) := by
    have h1 : stepSt cfg Examples.Paxos.step s e =
        some (ofExplore (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) e)
          (s.lapses ++ (match (toExplore s).nodes[(atEvent e).1]?,
              (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) e).nodes[(atEvent e).1]? with
            | some n, some n' => lapsesOf n n' (atEvent e).2 (Examples.Paxos.step n (atEvent e).2).2
            | _, _ => []).filter (!s.lapses.contains ·))) := by
      simp only [stepSt, henabled, Bool.not_true, Bool.false_eq_true, if_false, ↓reduceIte, Option.some.injEq]
      rfl
    rw [h1] at hstep
    exact (Option.some.inj hstep).symm
  cases e with
  | propose i =>
    have hiP : i < cfg.proposers := mem_inputs_propose he
    obtain ⟨n, hn⟩ : ∃ n, s.nodes[i]? = some n :=
      ⟨s.nodes[i]'(by rw [hlen]; exact Nat.lt_of_lt_of_le hiP hPN), List.getElem?_eq_getElem _⟩
    have hnOrigT : (toExplore s).nodes[i]? = some n := by simpa [toExplore] using hn
    have hwfnode : nodeWF cfg i n := hs.2.1 i n hn
    have hev : ∀ p, Event.propose (ownValue i) = .recv p → packetWF cfg p := by
      intro p hh
      simp at hh
    have hpropEv : ∀ v, Event.propose (ownValue i) = .propose v → i < cfg.proposers :=
      fun v _ => hiP
    have hstepWF := step_nodeWF (Nat.lt_of_lt_of_le hiP hPN) hwfnode hev hpropEv
    have hcoreNodes : (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) (.propose i)).nodes =
        (toExplore s).nodes.set! i (Examples.Paxos.step n (.propose (ownValue i))).1 :=
      (Explore_apply_nodes hnOrigT).1
    have hcoreSent : ∀ x, x ∈ (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) (.propose i)).sent ↔
        x ∈ s.sent ∨ x ∈ (Examples.Paxos.step n (.propose (ownValue i))).2 :=
      (Explore_apply_nodes hnOrigT).2.1
    have hsize : (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) (.propose i)).nodes.size =
        cfg.nodes := by
      rw [hcoreNodes]
      simp [toExplore, hlen]
    have hcoreNodesList : (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) (.propose i)).nodes.toList =
        s.nodes.set i (Examples.Paxos.step n (.propose (ownValue i))).1 := by
      rw [hcoreNodes, Array_toList_set!, show (toExplore s).nodes.toList = s.nodes from by simp [toExplore]]
    rw [hs'eq]
    refine ⟨?_, ?_, ?_, canonSt_mkSt _ _ _ _, ?_⟩
    · simp [ofExplore, mkSt, hsize]
    · intro j n_ hget
      simp only [ofExplore, mkSt] at hget
      rw [hcoreNodesList] at hget
      by_cases hji : j = i
      · rw [hji] at hget ⊢
        simp [List.getElem?_set, show i < s.nodes.length by rw [hlen]; exact Nat.lt_of_lt_of_le hiP hPN] at hget
        subst hget
        exact hstepWF.1
      · have hget2 : s.nodes[j]? = some n_ := by
          simpa [List.getElem?_set, hji, Ne.symm hji] using hget
        exact hs.2.1 j n_ hget2
    · intro p hp
      simp only [ofExplore, mkSt] at hp
      rw [canonPackets_mem] at hp
      cases (hcoreSent p).mp hp with
      | inl hh => exact hs.2.2.1 p hh
      | inr hh => exact hstepWF.2 p hh
    · exact (canonPackets_idem _).symm
  | timeout i =>
    have hiN : i < cfg.nodes := mem_inputs_timeout he
    obtain ⟨n, hn⟩ : ∃ n, s.nodes[i]? = some n :=
      ⟨s.nodes[i]'(by rw [hlen]; exact hiN), List.getElem?_eq_getElem _⟩
    have hnOrigT : (toExplore s).nodes[i]? = some n := by simpa [toExplore] using hn
    have hwfnode : nodeWF cfg i n := hs.2.1 i n hn
    have hev : ∀ p, Event.timeout = .recv p → packetWF cfg p := by
      intro p hh
      simp at hh
    have hpropEv : ∀ v, Event.timeout = .propose v → i < cfg.proposers := by
      intro v hh
      simp at hh
    have hstepWF := step_nodeWF hiN hwfnode hev hpropEv
    have hcoreNodes : (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) (.timeout i)).nodes =
        (toExplore s).nodes.set! i (Examples.Paxos.step n .timeout).1 := by
      simp [Examples.Explore.Paxos.step, (Explore_apply_nodes hnOrigT).1]
    have hcoreSent : ∀ x, x ∈ (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) (.timeout i)).sent ↔
        x ∈ s.sent ∨ x ∈ (Examples.Paxos.step n .timeout).2 := by
      intro x
      simp [Examples.Explore.Paxos.step, show (toExplore s).sent = s.sent from rfl,
        (Explore_apply_nodes hnOrigT).2.1]
    have hsize : (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) (.timeout i)).nodes.size =
        cfg.nodes := by
      rw [hcoreNodes]
      simp [toExplore, hlen]
    have hcoreNodesList : (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) (.timeout i)).nodes.toList =
        s.nodes.set i (Examples.Paxos.step n .timeout).1 := by
      rw [hcoreNodes, Array_toList_set!, show (toExplore s).nodes.toList = s.nodes from by simp [toExplore]]
    rw [hs'eq]
    refine ⟨?_, ?_, ?_, canonSt_mkSt _ _ _ _, ?_⟩
    · simp [ofExplore, mkSt, hsize]
    · intro j n_ hget
      simp only [ofExplore, mkSt] at hget
      rw [hcoreNodesList] at hget
      by_cases hji : j = i
      · rw [hji] at hget ⊢
        simp [List.getElem?_set, show i < s.nodes.length by rw [hlen]; exact hiN] at hget
        subst hget
        exact hstepWF.1
      · have hget2 : s.nodes[j]? = some n_ := by
          simpa [List.getElem?_set, hji, Ne.symm hji] using hget
        exact hs.2.1 j n_ hget2
    · intro p hp
      simp only [ofExplore, mkSt] at hp
      rw [canonPackets_mem] at hp
      cases (hcoreSent p).mp hp with
      | inl hh => exact hs.2.2.1 p hh
      | inr hh => exact hstepWF.2 p hh
    · exact (canonPackets_idem _).symm
  | deliver p =>
    have hpAlpha : p ∈ alphabet cfg := mem_inputs_deliver he
    have hpWF : packetWF cfg p := alphabet_packetWF hpAlpha
    have hdstN : p.dst < cfg.nodes := hpWF.2.1
    obtain ⟨n, hn⟩ : ∃ n, s.nodes[p.dst]? = some n :=
      ⟨s.nodes[p.dst]'(by rw [hlen]; exact hdstN), List.getElem?_eq_getElem _⟩
    have hnOrigT : (toExplore s).nodes[p.dst]? = some n := by simpa [toExplore] using hn
    have hwfnode : nodeWF cfg p.dst n := hs.2.1 p.dst n hn
    have hev : ∀ q, Event.recv p = .recv q → packetWF cfg q := by
      intro q hh
      injection hh with hh2
      subst hh2
      exact hpWF
    have hpropEv : ∀ v, Event.recv p = .propose v → p.dst < cfg.proposers := by
      intro v hh
      simp at hh
    have hstepWF := step_nodeWF hdstN hwfnode hev hpropEv
    have hcoreNodes : (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) (.deliver p)).nodes =
        (toExplore s).nodes.set! p.dst (Examples.Paxos.step n (.recv p)).1 :=
      (Explore_apply_nodes hnOrigT).1
    have hcoreSent : ∀ x, x ∈ (Examples.Explore.Paxos.step step (toExplore s) (.deliver p)).sent ↔
        x ∈ s.sent ∨ x ∈ (Examples.Paxos.step n (.recv p)).2 :=
      (Explore_apply_nodes hnOrigT).2.1
    have hsize : (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) (.deliver p)).nodes.size =
        cfg.nodes := by
      rw [hcoreNodes]
      simp [toExplore, hlen]
    have hcoreNodesList : (Examples.Explore.Paxos.step Examples.Paxos.step (toExplore s) (.deliver p)).nodes.toList =
        s.nodes.set p.dst (Examples.Paxos.step n (.recv p)).1 := by
      rw [hcoreNodes, Array_toList_set!, show (toExplore s).nodes.toList = s.nodes from by simp [toExplore]]
    rw [hs'eq]
    refine ⟨?_, ?_, ?_, canonSt_mkSt _ _ _ _, ?_⟩
    · simp [ofExplore, mkSt, hsize]
    · intro j n_ hget
      simp only [ofExplore, mkSt] at hget
      rw [hcoreNodesList] at hget
      by_cases hji : j = p.dst
      · rw [hji] at hget ⊢
        simp [List.getElem?_set, show p.dst < s.nodes.length by rw [hlen]; exact hdstN] at hget
        subst hget
        exact hstepWF.1
      · have hget2 : s.nodes[j]? = some n_ := by
          simpa [List.getElem?_set, hji, Ne.symm hji] using hget
        exact hs.2.1 j n_ hget2
    · intro p' hp
      simp only [ofExplore, mkSt] at hp
      rw [canonPackets_mem] at hp
      cases (hcoreSent p').mp hp with
      | inl hh => exact hs.2.2.1 p' hh
      | inr hh => exact hstepWF.2 p' hh
    · exact (canonPackets_idem _).symm

theorem mapPacket_invList_mapPacket {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    (hPN : cfg.proposers ≤ cfg.nodes) {p : Packet} (hp : packetWF cfg p) :
    mapPacket (invList cfg π) (mapPacket π p) = p := by
  rw [mapPacket_comp hPN (IsPerm_invList hPN hπ) hπ hp, compList_invList hπ]
  exact mapPacket_id_of hPN (fun i hi => img_range hi) hp

theorem agreement_mapSt {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π) {s : St}
    (hs : WF cfg s) :
    agreement (toExplore (mapSt π s)) = agreement (toExplore s) := by
  have hmem : ∀ {x : Node}, x ∈ (mapSt π s).nodes ↔ ∃ n ∈ s.nodes, x = mapNode π n :=
    fun {x} => mem_mapSt_nodes hπ hs
  apply Bool.eq_iff_iff.mpr
  simp only [agreement, toExplore, ← Array.all_toList, Array.toArray_toList, List.all_eq_true]
  constructor
  · intro h a ha b hb
    have h1 := h (mapNode π a) ((hmem).2 ⟨a, ha, rfl⟩) (mapNode π b) ((hmem).2 ⟨b, hb, rfl⟩)
    simpa [mapNode] using h1
  · intro h a ha b hb
    obtain ⟨a0, ha0, rfl⟩ := (hmem).1 ha
    obtain ⟨b0, hb0, rfl⟩ := (hmem).1 hb
    have h1 := h a0 ha0 b0 hb0
    simpa [mapNode] using h1

theorem nodeWF_of_mem {cfg : Cfg} {s : St} (hs : WF cfg s) {n : Node}
    (hn : n ∈ s.nodes) : ∃ j, nodeWF cfg j n := by
  obtain ⟨j, hj, hjn⟩ := List.mem_iff_getElem.1 hn
  exact ⟨j, hs.2.1 j n (by rw [List.getElem?_eq_getElem hj, hjn])⟩

/-- Every invariant of `invariantsOf cfg` is preserved by `mapSt π`
on well-formed states. -/
theorem invariantsHold_mapSt {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    (hPN : cfg.proposers ≤ cfg.nodes) {s : St} (hs : WF cfg s) :
    (machineOf cfg Examples.Paxos.step (invariantsOf cfg) true).invariantsHold
        (mapSt π s) =
    (machineOf cfg Examples.Paxos.step (invariantsOf cfg) true).invariantsHold s := by
  have hnodeSrc : ∀ {k : Nat} (hk : k < cfg.nodes) {n : Node},
      s.nodes[k]? = some n → (mapSt π s).nodes[img π k]? = some (mapNode π n) := by
    intro k hk n hn
    have h1 : (mapSt π s).nodes.getD (img π k) (Node.init 0 []) =
        mapNode π (s.nodes.getD (π.idxOf (img π k)) (Node.init 0 [])) :=
      mapSt_nodes_getD hs (hπ.img_lt hk) (Node.init 0 [])
    rw [hπ.idxOf_img hk] at h1
    have hlenM : img π k < (mapSt π s).nodes.length := by
      rw [mapSt_nodes_eq]
      simp [hs.1, hπ.img_lt hk]
    have hlenk : k < s.nodes.length := by rw [hs.1]; exact hk
    have hnEq : s.nodes[k]'hlenk = n :=
(Option.some.inj (hn.symm.trans (List.getElem?_eq_getElem hlenk))).symm
    rw [List.getElem?_eq_getElem hlenM, getElem_eq_getD hlenM (Node.init 0 []), h1,
      ← getElem_eq_getD hlenk (Node.init 0 []), hnEq]
  have hcond : ∀ p ∈ s.sent,
      (match (mapPacket π p).msg, (mapSt π s).nodes[(mapPacket π p).src]? with
        | .promise b _, some sender =>
          match sender.promised with | some cur => b.le cur | none => false
        | _, _ => true) =
      (match p.msg, s.nodes[p.src]? with
        | .promise b _, some sender =>
          match sender.promised with | some cur => b.le cur | none => false
        | _, _ => true) := by
    intro p hp
    have hpWF : packetWF cfg p := hs.2.2.1 p hp
    obtain ⟨hpsrc, -, hpmsg⟩ := hpWF
    cases hmsg : p.msg with
    | promise b acc =>
      have hb : b.node < cfg.proposers := by
        have h1 := hpmsg
        rw [hmsg] at h1
        exact h1.1
      cases hsSrc : s.nodes[p.src]? with
      | none =>
        exfalso
        have h1 : s.nodes[p.src]? = some (s.nodes[p.src]'(by rw [hs.1]; exact hpsrc)) :=
          List.getElem?_eq_getElem _
        rw [hsSrc] at h1
        simp at h1
      | some sender =>
        have hwfSender : nodeWF cfg p.src sender := hs.2.1 p.src sender hsSrc
        have hpromSender := hwfSender.2.2.2.1
        have hnodeM := hnodeSrc hpsrc hsSrc
        cases hpromS : sender.promised with
        | none => simp [mapPacket, mapMsg, mapBallot_fix hπ hb, hnodeM, mapNode, hpromS, hsSrc, hmsg]
        | some cur =>
          have hcurP : cur.node < cfg.proposers := hpromSender cur hpromS
          simp [mapPacket, mapMsg, mapBallot_fix hπ hb, mapBallot_fix hπ hcurP, hnodeM,
            mapNode, hpromS, hsSrc, hmsg]
    | prepare b => simp [mapPacket, mapMsg, hmsg]
    | nack b q => simp [mapPacket, mapMsg, hmsg]
    | accept b v => simp [mapPacket, mapMsg, hmsg]
    | accepted b => simp [mapPacket, mapMsg, hmsg]
    | decided v => simp [mapPacket, mapMsg, hmsg]
  show (invariantsOf cfg).all (fun inv => inv.holds (mapSt π s)) =
    (invariantsOf cfg).all (fun inv => inv.holds s)
  apply all_congr_mem
  intro inv hinv
  simp [invariantsOf] at hinv
  obtain rfl | rfl | rfl | rfl | rfl | rfl := hinv
  · exact agreement_mapSt hπ hs
  · rfl
  · -- packetsInAlphabet
    show packetsInAlphabet (alphabet cfg) (mapSt π s) = packetsInAlphabet (alphabet cfg) s
    simp only [packetsInAlphabet, mapSt_sent_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, canonPackets_mem, List.mem_map, List.contains_iff_mem]
    constructor
    · intro h p hp
      have h1 : mapPacket π p ∈ alphabet cfg := h (mapPacket π p) ⟨p, hp, rfl⟩
      have h2 : mapPacket (invList cfg π) (mapPacket π p) ∈ alphabet cfg :=
        alphabet_mapPacket (IsPerm_invList hPN hπ) h1
      rwa [mapPacket_invList_mapPacket hπ hPN (hs.2.2.1 p hp)] at h2
    · intro h p hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact alphabet_mapPacket hπ (h q hq)
  · show acceptedWithinAll (mapSt π s) = acceptedWithinAll s
    simp only [acceptedWithinAll]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro h n hn
      obtain ⟨j, hj⟩ := nodeWF_of_mem hs hn
      have h1 : acceptedWithin (mapNode π n) = true :=
        h (mapNode π n) ((mem_mapSt_nodes hπ hs).2 ⟨n, hn, rfl⟩)
      rwa [acceptedWithin_mapNode hπ hj.2.2.2.1 hj.2.2.2.2.1] at h1
    · intro h n hn
      obtain ⟨n0, hn0, rfl⟩ := (mem_mapSt_nodes hπ hs).1 hn
      obtain ⟨j, hj⟩ := nodeWF_of_mem hs hn0
      rw [acceptedWithin_mapNode hπ hj.2.2.2.1 hj.2.2.2.2.1]
      exact h n0 hn0
  · show ballotsOwned (mapSt π s) = ballotsOwned s
    simp only [ballotsOwned]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro h n hn
      have h1 := h (mapNode π n) ((mem_mapSt_nodes hπ hs).2 ⟨n, hn, rfl⟩)
      simpa [mapNode, mapBallot, beq_img_eq hπ] using h1
    · intro h n hn
      obtain ⟨n0, hn0, rfl⟩ := (mem_mapSt_nodes hπ hs).1 hn
      have h1 := h n0 hn0
      simpa [mapNode, mapBallot, beq_img_eq hπ] using h1
  · show promisesRecorded (mapSt π s) = promisesRecorded s
    simp only [promisesRecorded]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, mapSt_sent_eq, canonPackets_mem, List.mem_map]
    constructor
    · intro h p hp
      have h1 := h (mapPacket π p) ⟨p, hp, rfl⟩
      have h1' : (match (mapPacket π p).msg, (mapSt π s).nodes[(mapPacket π p).src]? with
          | .promise b _, some sender =>
            match sender.promised with | some cur => b.le cur | none => false
          | _, _ => true) = true := h1
      rwa [hcond p hp] at h1'
    · intro h p hp
      obtain ⟨q, hq, rfl⟩ := hp
      show (match (mapPacket π q).msg, (mapSt π s).nodes[(mapPacket π q).src]? with
          | .promise b _, some sender =>
            match sender.promised with | some cur => b.le cur | none => false
          | _, _ => true) = true
      rw [hcond q hq]
      exact h q hq

theorem mapEv_mem_inputs {cfg : Cfg} {π : List Nat} (hπ : IsPerm cfg π)
    (hPN : cfg.proposers ≤ cfg.nodes) {e : Ev} (he : e ∈ inputs cfg) :
    mapEv π e ∈ inputs cfg := by
  cases e with
  | propose i =>
    have hi : i < cfg.proposers := mem_inputs_propose he
    simp [mapEv, inputs, hi]
  | timeout i =>
    have hi : i < cfg.nodes := mem_inputs_timeout he
    simp [mapEv, inputs, hπ.img_lt hi]
  | deliver p =>
    have hp : p ∈ alphabet cfg := mem_inputs_deliver he
    simp [mapEv, inputs, alphabet_mapPacket hπ hp]

/-- The general symmetry: for any bounds with `proposers ≤ nodes`,
`canonOf (group cfg)` is a symmetry of the Paxos machine on
well-formed states, permuting the non-proposing acceptors. -/
def paxosSym_symmetry (cfg : Cfg) (hPN : cfg.proposers ≤ cfg.nodes) :
    (machineOf cfg Examples.Paxos.step (invariantsOf cfg) true).IsSymmetryOn
      (WF cfg) (canonOf (group cfg)) where
  rel := fun s t => ∃ π, IsPerm cfg π ∧ t = mapSt π s ∧ WF cfg s
  good_rel := by
    rintro s t ⟨π, hπ, rfl, hs⟩
    exact ⟨hs, WF_mapSt hπ hs⟩
  rel_symm := by
    rintro s t ⟨π, hπ, rfl, hs⟩
    refine ⟨invList cfg π, IsPerm_invList hPN hπ, ?_, WF_mapSt hπ hs⟩
    rw [mapSt_comp hPN (IsPerm_invList hPN hπ) hπ hs, compList_invList hπ,
      mapSt_range_id hPN hs]
  canon_rel := by
    intro s hs
    cases canonOf_orbit (gs := group cfg) (s := s) with
    | inl hcanon =>
      refine ⟨List.range cfg.nodes, isPerm_range cfg hPN, ?_, hs⟩
      rw [hcanon, mapSt_range_id hPN hs]
    | inr horbit =>
      obtain ⟨π, hπmem, hπeq⟩ := horbit
      exact ⟨π, isPerm_of_mem_group hPN hπmem, hπeq.symm, hs⟩
  canon_eq := by
    rintro s t ⟨π, hπ, rfl, hs⟩
    apply canonOf_eq_of_mem_eq
    · intro hne
      obtain ⟨π0, hπ0⟩ := group_nonempty hPN
      rw [hne] at hπ0
      simp at hπ0
    · intro x
      simp only [List.mem_map]
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        have hτπ : IsPerm cfg τ := isPerm_of_mem_group hPN hτ
        have hinvπ : IsPerm cfg (invList cfg π) := IsPerm_invList hPN hπ
        have hcompEq : compList cfg (compList cfg τ (invList cfg π)) π = τ := by
          apply List.ext_getElem
          · simp [compList, hτπ.length_eq]
          · intro i hi1 hi2
            have hi : i < cfg.nodes := by
              have h1 := hi1
              simp [compList] at h1
              omega
            calc (compList cfg (compList cfg τ (invList cfg π)) π)[i]'hi1
                = img (compList cfg (compList cfg τ (invList cfg π)) π) i :=
                  (img_eq_getElem hi1).symm
              _ = img (compList cfg τ (invList cfg π)) (img π i) := img_compList hi
              _ = img τ (img (invList cfg π) (img π i)) :=
                  img_compList (hπ.img_lt hi)
              _ = img τ i := by
                  rw [img_invList (hπ.img_lt hi), hπ.idxOf_img hi]
              _ = τ[i]'hi2 := img_eq_getElem hi2
        refine ⟨compList cfg τ (invList cfg π),
          mem_group_of_isPerm hPN (IsPerm_compList hPN hτπ hinvπ), ?_⟩
        rw [mapSt_comp hPN (IsPerm_compList hPN hτπ hinvπ) hπ hs, hcompEq]
      · rintro ⟨σ, hσ, rfl⟩
        have hσπ : IsPerm cfg σ := isPerm_of_mem_group hPN hσ
        exact ⟨compList cfg σ π,
          mem_group_of_isPerm hPN (IsPerm_compList hPN hσπ hπ),
          (mapSt_comp hPN hσπ hπ hs).symm⟩
  inv_iff := by
    rintro s t ⟨π, hπ, rfl, hs⟩
    simp only [← Machine.invariantsHold_eq_true, invariantsHold_mapSt hπ hPN hs]
  settled_eq := by
    rintro s t ⟨π, hπ, rfl, hs⟩
    rfl
  sim := by
    rintro s t s' i ⟨π, hπ, rfl, hs⟩ hi hstep
    have hstep' : stepSt cfg Examples.Paxos.step s i = some s' := hstep
    have heq : stepSt cfg Examples.Paxos.step (mapSt π s) (mapEv π i) =
        some (mapSt π s') := by
      rw [stepSt_mapSt hπ hPN hs hi, hstep']
      rfl
    refine ⟨mapEv π i, mapEv_mem_inputs hπ hPN hi, mapSt π s', heq, π, hπ, rfl,
      WF_stepSt hPN hs hi hstep'⟩
  good_init := wf_init cfg
  good_step := by
    intro s s' i hs hi hstep
    exact WF_stepSt hPN hs hi hstep

/-! ## The analytic symmetry for `paxosSym31` and `paxosSym41`

`paxosSym_symmetry` above proves the symmetry for every table of bounds
on `WF cfg`. Instantiated at 3/1 it gives `paxosSym31_symmetry` below,
replacing the enumeration over the plain machine's visited states (kept
above as `paxosSym31_symmetry_enum`, a cross-check). At 4/1 the same
proof applies (`paxosSym41_symmetry`); its quotient certificate is not
discharged by `native_decide` here - the compiled `leanto check` run
over the reduced machine is the check that scales to it. -/

/-- `canonOf (group cfg31)` is a symmetry of `paxosSym31` on
well-formed states (hence on reachable states), proved analytically
for general bounds -/
def paxosSym31_symmetry :
    paxosSym31.IsSymmetryOn (WF cfg31) (canonOf (group cfg31)) :=
  (paxosSym_symmetry cfg31 (by decide)).withProvedSymmetry
    (m := machineOf cfg31 Examples.Paxos.step (invariantsOf cfg31) true)
    (some "Examples.PaxosSymmetric.paxosSym31_symmetry")

/-- Every invariant holds on every reachable state of `paxosSym31`:
the quotient certificate plus the analytic symmetry, with no runtime
audit and no enumeration of the plain machine's states. -/
theorem paxosSym31_invariants {s : St} (hr : paxosSym31.Reachable s) :
    paxosSym31.AllInvariants s :=
  paxosSym31.invariant_of_certifiedBy_on paxosSym31_symmetry paxosSym31_certifiedBy hr

/-- `canonOf (group cfg41)` is a symmetry of `paxosSym41` on
well-formed states, by the same general proof. -/
def paxosSym41_symmetry :
    paxosSym41.IsSymmetryOn (WF cfg41) (canonOf (group cfg41)) :=
  (paxosSym_symmetry cfg41 (by decide)).withProvedSymmetry
    (m := machineOf cfg41 Examples.Paxos.step (invariantsOf cfg41) true)
    (some "Examples.PaxosSymmetric.paxosSym41_symmetry")

/-- Every invariant holds on every reachable state of `paxosSym41`'s
bounded model, from the quotient certificate plus the analytic
symmetry. The certificate itself is not discharged here by
`native_decide` over the reduced visited set: that enumeration is
what the compiled `leanto check` is for (see the module doc). -/
theorem paxosSym41_invariants {s : St} (hr : paxosSym41.Reachable s)
    (hcert : paxosSym41.certifiedBy (canonOf (group cfg41)) = true) :
    paxosSym41.AllInvariants s :=
  paxosSym41.invariant_of_certifiedBy_on paxosSym41_symmetry hcert hr


end Examples.PaxosSymmetric
