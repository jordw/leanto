import Leanto
import Examples.PaxosSymmetric
import Examples.PaxosMachineFaithful

/-!
Analytic symmetry proof for Paxos (development file; merged into
`Examples/PaxosSymmetric.lean`).
-/

namespace Examples.PaxosSymmetric
open Leanto
open Examples.Paxos
open Examples.Explore.Paxos
open Examples.PaxosMachine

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
def beforeG (a b : St) : Bool :=
  if hash a != hash b then hash a < hash b else lexLt (eSt a) (eSt b)

theorem beforeG_irrefl (a : St) : beforeG a a = false := by
  simp [beforeG, lexLt_irrefl]

theorem beforeG_of_hash_lt {a b : St} (h : hash a < hash b) : beforeG a b = true := by
  have hne : hash a ≠ hash b := by
    intro hh
    rw [hh] at h
    simp at h
  simp [beforeG, hne, h]

theorem hash_lt_of_beforeG {a b : St} (hne : hash a ≠ hash b) (h : beforeG a b = true) :
    hash a < hash b := by
  simp [beforeG, hne] at h
  exact h

theorem beforeG_of_hash_eq {a b : St} (heq : hash a = hash b) :
    beforeG a b = lexLt (eSt a) (eSt b) := by
  simp [beforeG, heq]

theorem hash_lt_trichotomy (a b : St) :
    hash a < hash b ∨ hash a = hash b ∨ hash b < hash a := by
  rcases Nat.lt_trichotomy (hash a).toNat (hash b).toNat with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
  · exact Or.inr (Or.inr h)

theorem beforeG_trichotomy {a b : St} (ha : CanonSt a) (hb : CanonSt b) (h : a ≠ b) :
    beforeG a b = true ∨ beforeG b a = true := by
  by_cases heq : hash a = hash b
  · have henc : eSt a ≠ eSt b := fun hh => h (eSt_inj ha hb hh)
    obtain hor := lexLt_trichotomy henc
    rw [beforeG_of_hash_eq heq, beforeG_of_hash_eq heq.symm]
    exact hor
  · rcases hash_lt_trichotomy a b with hlt | heq2 | hgt
    · exact Or.inl (beforeG_of_hash_lt hlt)
    · exact absurd heq2 heq
    · exact Or.inr (beforeG_of_hash_lt hgt)

theorem beforeG_trans {a b c : St} (ha : CanonSt a) (hb : CanonSt b) (hc : CanonSt c)
    (h1 : beforeG a b = true) (h2 : beforeG b c = true) : beforeG a c = true := by
  by_cases hab : hash a = hash b
  · by_cases hbc : hash b = hash c
    · rw [beforeG_of_hash_eq hab] at h1
      rw [beforeG_of_hash_eq hbc] at h2
      rw [beforeG_of_hash_eq (hab.trans hbc)]
      exact lexLt_trans h1 h2
    · have hlt : hash b < hash c := hash_lt_of_beforeG hbc h2
      exact beforeG_of_hash_lt (hab ▸ hlt)
  · have hlt : hash a < hash b := hash_lt_of_beforeG hab h1
    by_cases hbc : hash b = hash c
    · exact beforeG_of_hash_lt (hbc ▸ hlt)
    · have hlt2 : hash b < hash c := hash_lt_of_beforeG hbc h2
      exact beforeG_of_hash_lt (Nat.lt_trans hlt hlt2)

/-- `canonOf` with `beforeG` (the definition `PaxosSymmetric.canonOf` will
take once merged: same fold, provable tie-break). -/
def canonOfG (gs : List (List Nat)) (s : St) : St :=
  match gs.map (mapSt · s) with
  | [] => s
  | c :: rest => rest.foldl (fun b x => if beforeG x b then x else b) c

theorem canonSt_mapSt (π : List Nat) (s : St) : CanonSt (mapSt π s) := by
  unfold mapSt
  exact canonSt_mkSt _ _ _ _

/-- The fold in `canonOfG` returns a canonical member of the list, minimal
in `beforeG` among the initial element and the list. -/
theorem foldl_beforeG_spec {init : St} (hinit : CanonSt init) {l : List St}
    (hl : ∀ x ∈ l, CanonSt x) :
    CanonSt (l.foldl (fun b x => if beforeG x b then x else b) init) ∧
    (l.foldl (fun b x => if beforeG x b then x else b) init = init ∨
      l.foldl (fun b x => if beforeG x b then x else b) init ∈ l) ∧
    (∀ y ∈ init :: l,
      beforeG y (l.foldl (fun b x => if beforeG x b then x else b) init) = false) := by
  induction l generalizing init with
  | nil =>
    refine ⟨hinit, Or.inl rfl, ?_⟩
    intro y hy
    simp only [List.mem_singleton] at hy
    rw [hy]
    exact beforeG_irrefl init
  | cons x xs ih =>
    have hx : CanonSt x := hl x (List.mem_cons_self)
    have hxs : ∀ y ∈ xs, CanonSt y := fun y hy => hl y (List.mem_cons_of_mem x hy)
    simp only [List.foldl_cons]
    by_cases hch : beforeG x init = true
    · -- the new initial element is `x`
      have hsel : (if beforeG x init then x else init) = x := by simp [hch]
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
          cases hbv : beforeG init (xs.foldl (fun b x => if beforeG x b then x else b) x) with
          | false => rfl
          | true =>
            have hxres := hmin x (List.mem_cons_self)
            have htrans := beforeG_trans hx hinit hcan hch hbv
            rw [hxres] at htrans
            simp at htrans
        | inr hyx => exact hmin y hyx
    · -- the new initial element stays `init`
      have hchf : beforeG x init = false := by
        cases hbv : beforeG x init with
        | false => rfl
        | true => exact absurd hbv hch
      have hsel : (if beforeG x init then x else init) = init := by simp [hchf]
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
            cases hbv : beforeG x (xs.foldl (fun b x => if beforeG x b then x else b) init) with
            | false => rfl
            | true =>
              by_cases heq : init = x
              · have h1 := hmin init (List.mem_cons_self)
                rw [← heq] at hbv
                rw [h1] at hbv
                simp at hbv
              · obtain hor := beforeG_trichotomy hinit hx heq
                cases hor with
                | inl hh =>
                  have htrans := beforeG_trans hinit hx hcan hh hbv
                  have h1 := hmin init (List.mem_cons_self)
                  rw [h1] at htrans
                  simp at htrans
                | inr hh =>
                  rw [hchf] at hh
                  simp at hh
          | inr hyxs => exact hmin y (List.mem_cons_of_mem init hyxs)

theorem canonOfG_spec {gs : List (List Nat)} {s : St} (hl : gs.map (mapSt · s) ≠ []) :
    canonOfG gs s ∈ gs.map (mapSt · s) ∧ CanonSt (canonOfG gs s) ∧
    (∀ y ∈ gs.map (mapSt · s), beforeG y (canonOfG gs s) = false) := by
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
  have hfold := foldl_beforeG_spec hcan0 hcan
  unfold canonOfG
  rw [hlist]
  obtain ⟨hcanR, hmemR, hminR⟩ := hfold
  refine ⟨?_, hcanR, ?_⟩
  · change (rest.foldl (fun b x => if beforeG x b then x else b) c) ∈ c :: rest
    cases hmemR with
    | inl hh => exact hh.symm ▸ List.mem_cons_self
    | inr hh => exact List.mem_cons_of_mem c hh
  · intro y hy
    exact hminR y hy

theorem canonOfG_eq_of_mem_eq {gs : List (List Nat)} {s t : St} (hgs : gs ≠ [])
    (hmem : ∀ x, x ∈ gs.map (mapSt · s) ↔ x ∈ gs.map (mapSt · t)) :
    canonOfG gs s = canonOfG gs t := by
  have hne1 : gs.map (mapSt · s) ≠ [] := by
    simp [List.map_eq_nil_iff, hgs]
  have hne2 : gs.map (mapSt · t) ≠ [] := by
    simp [List.map_eq_nil_iff, hgs]
  obtain ⟨hmem1, hcan1, hmin1⟩ := canonOfG_spec hne1
  obtain ⟨hmem2, hcan2, hmin2⟩ := canonOfG_spec hne2
  by_cases heq : canonOfG gs s = canonOfG gs t
  · exact heq
  exfalso
  obtain hor := beforeG_trichotomy hcan1 hcan2 heq
  cases hor with
  | inl hh =>
    have h1 := hmin2 _ ((hmem _).mp hmem1)
    rw [hh] at h1
    simp at h1
  | inr hh =>
    have h2 := hmin1 _ ((hmem _).mpr hmem2)
    rw [hh] at h2
    simp at h2

theorem canonOfG_orbit {gs : List (List Nat)} {s : St} :
    canonOfG gs s = s ∨ ∃ π ∈ gs, mapSt π s = canonOfG gs s := by
  cases h : gs.map (mapSt · s) with
  | nil =>
    have hs : canonOfG gs s = s := by
      unfold canonOfG
      rw [h]
    exact Or.inl hs
  | cons c rest =>
    have hspec := canonOfG_spec (gs := gs) (s := s) (by rw [h]; simp)
    have hmem : canonOfG gs s ∈ gs.map (mapSt · s) := hspec.1
    simp only [List.mem_map] at hmem
    obtain ⟨π, hπ, hπeq⟩ := hmem
    exact Or.inr ⟨π, hπ, hπeq⟩

theorem canonOfG_canonSt {gs : List (List Nat)} {s : St} (h : ∃ π, π ∈ gs) :
    CanonSt (canonOfG gs s) := by
  obtain ⟨π, hπ⟩ := h
  have hl : gs.map (mapSt · s) ≠ [] := by
    have : mapSt π s ∈ gs.map (mapSt · s) := List.mem_map.2 ⟨π, hπ, rfl⟩
    cases h2 : gs.map (mapSt · s) with
    | nil => rw [h2] at this; simp at this
    | cons c rest => simp
  exact (canonOfG_spec hl).2.1
