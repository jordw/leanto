import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.Machine.Chunks
import Leanto.Machine.Definition

namespace Leanto

namespace Machine

variable {σ ι : Type} (m : Machine σ ι)

/-! ## The certificate: a decidable check, one soundness theorem -/

/-- The certificate check on a claimed visited set: it contains `init`,
every state in it satisfies every invariant, and it is closed under
`step` for every input in the list. Decidable and cheap; the search
below returns a set this accepts, and per-machine theorems discharge it
with `native_decide` (which trusts the compiler — see the module doc). -/
def checkCertificate [BEq σ] (visited : List σ) : Bool :=
  visited.contains m.init &&
  visited.all m.invariantsHold &&
  visited.all fun s => m.inputs.all fun i => (m.step s i).all (visited.contains ·)

/-- `checkCertificate` with the visited set as a hash set: the same check
(membership is a hash lookup instead of a linear scan of the visited
list, which is quadratic in the number of states). Equal to
`checkCertificate` under a lawful hash (`checkCertificateFast_eq`); the
list version above is the one the soundness theorem is stated about. -/
def checkCertificateFast [BEq σ] [Hashable σ] (visited : List σ) : Bool :=
  let set := Std.HashSet.ofList visited
  set.contains m.init &&
  visited.all m.invariantsHold &&
  visited.all fun s => m.inputs.all fun i => (m.step s i).all (set.contains ·)

theorem checkCertificateFast_eq [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ]
    (visited : List σ) :
    m.checkCertificateFast visited = m.checkCertificate visited := by
  simp only [checkCertificateFast, checkCertificate, Std.HashSet.contains_ofList]

/-- The heart of the feature: if the certificate check passes, every
invariant holds on every reachable state (of the bounded model).
Induction on reachability; the search itself is never proved. -/
theorem checkCertificate_sound [BEq σ] [LawfulBEq σ] {visited : List σ}
    (h : m.checkCertificate visited = true) :
    ∀ {s : σ}, m.Reachable s → s ∈ visited ∧ m.AllInvariants s := by
  simp only [checkCertificate, Bool.and_eq_true] at h
  obtain ⟨⟨hinit, hinv⟩, hclosed⟩ := h
  have hinv' : ∀ s ∈ visited, m.AllInvariants s := fun s hs =>
    (m.invariantsHold_eq_true).mp ((List.all_eq_true.mp hinv) s hs)
  intro s hr
  induction hr with
  | init =>
    exact ⟨(List.contains_iff_mem).mp hinit, hinv' _ ((List.contains_iff_mem).mp hinit)⟩
  | @step s s' i _ hi hstep ih =>
    have hmem : s' ∈ visited := by
      have hall := (List.all_eq_true.mp hclosed) s ih.1
      have hi' := (List.all_eq_true.mp hall) i hi
      rw [hstep] at hi'
      exact (List.contains_iff_mem).mp (by simpa using hi')
    exact ⟨hmem, hinv' s' hmem⟩

/-! ## No stuck states: a ranking certificate and its theorem -/

/-- The distance a ranking assigns to `s`, if any. -/
def distOf [BEq σ] (dist : List (σ × Nat)) (s : σ) : Option Nat :=
  (dist.find? (·.1 == s)).map (·.2)

/-- One state's ranking obligation: settled at distance 0, or an input in
the list stepping to a state of strictly smaller distance. -/
def settleStepOk [BEq σ] (dist : List (σ × Nat)) (s : σ) : Bool :=
  match distOf dist s with
  | none => false
  | some d => (m.settled s && decide (d = 0)) ||
      m.inputs.any fun i => (m.step s i).any fun s' => (distOf dist s').any (· < d)

/-- The liveness certificate: every state of `visited` has a ranking
(stepping down to a settled state). -/
def checkSettleCertificate [BEq σ] (visited : List σ) (dist : List (σ × Nat)) : Bool :=
  visited.all (m.settleStepOk dist)

/-- `dist` as a hash map, the first entry for a state winning (as in
`distOf`'s `find?`). -/
def distMapOf [BEq σ] [Hashable σ] : List (σ × Nat) → Std.HashMap σ Nat
  | [] => {}
  | (s, d) :: l => (distMapOf l).insert s d

theorem getElem?_distMapOf [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ]
    (dist : List (σ × Nat)) (s : σ) :
    (distMapOf dist)[s]? = distOf dist s := by
  induction dist with
  | nil => simp [distMapOf, distOf]
  | cons a l ih =>
    obtain ⟨k, d⟩ := a
    by_cases h : (k == s) = true
    · have hins : ((distMapOf l).insert k d)[s]? = some d := by
        rw [Std.HashMap.getElem?_insert]; simp [h]
      show ((distMapOf l).insert k d)[s]? = distOf ((k, d) :: l) s
      rw [hins]
      simp [distOf, h]
    · have hins : ((distMapOf l).insert k d)[s]? = (distMapOf l)[s]? := by
        rw [Std.HashMap.getElem?_insert]; simp [h]
      show ((distMapOf l).insert k d)[s]? = distOf ((k, d) :: l) s
      rw [hins, ih]
      simp [distOf, h]

/-- `settleStepOk` with distances looked up in a hash map (a hash lookup
instead of a linear scan of the distance list). -/
def settleStepOkFast [BEq σ] [Hashable σ] (dist : Std.HashMap σ Nat) (s : σ) : Bool :=
  match dist[s]? with
  | none => false
  | some d => (m.settled s && decide (d = 0)) ||
      m.inputs.any fun i => (m.step s i).any fun s' => (dist[s']?).any (· < d)

/-- The liveness certificate, with distances in a hash map. -/
def checkSettleCertificateFast [BEq σ] [Hashable σ] (visited : List σ) (dist : List (σ × Nat)) : Bool :=
  visited.all (m.settleStepOkFast (distMapOf dist))

theorem settleStepOkFast_eq [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ]
    (dist : List (σ × Nat)) (s : σ) :
    m.settleStepOkFast (distMapOf dist) s = m.settleStepOk dist s := by
  simp only [settleStepOkFast, settleStepOk, getElem?_distMapOf]

theorem checkSettleCertificateFast_eq [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ]
    (visited : List σ) (dist : List (σ × Nat)) :
    m.checkSettleCertificateFast visited dist = m.checkSettleCertificate visited dist := by
  induction visited with
  | nil => rfl
  | cons a l ih =>
    have ih' : l.all (m.settleStepOkFast (distMapOf dist)) =
        l.all (m.settleStepOk dist) := ih
    simp only [checkSettleCertificateFast, checkSettleCertificate, List.all_cons,
      settleStepOkFast_eq, ih']

/-- From the two certificates, a settled state is reachable from every
reachable state (of the bounded model). Strong induction on the ranking:
each non-settled state steps to a strictly smaller one. -/
theorem settled_of_certificates [BEq σ] [LawfulBEq σ] {visited : List σ} {dist : List (σ × Nat)}
    (hcert : m.checkCertificate visited = true)
    (hsettle : m.checkSettleCertificate visited dist = true) :
    ∀ {s : σ}, m.Reachable s → m.ReachesSettled s := by
  have key : ∀ d : Nat, ∀ s : σ, distOf dist s = some d → m.Reachable s → m.ReachesSettled s := by
    -- strong induction on the distance, via an explicit bound `N`
    have keyN : ∀ N d : Nat, d < N → ∀ s : σ, distOf dist s = some d →
        m.Reachable s → m.ReachesSettled s := by
      intro N
      induction N with
      | zero => intro d hd; omega
      | succ N ih =>
        intro d _hlt s hd hr
        have ih' : ∀ d' : Nat, d' < d → ∀ s : σ, distOf dist s = some d' →
            m.Reachable s → m.ReachesSettled s := fun d' hlt => ih d' (by omega)
        -- the body below is the step for distance `d`, using `ih'` below it
        have hmem : s ∈ visited := (m.checkCertificate_sound hcert hr).1
        have hok := (List.all_eq_true.mp hsettle) s hmem
        unfold settleStepOk at hok
        rw [hd] at hok
        cases Bool.or_eq_true _ _ |>.mp hok with
        | inl hset =>
          obtain ⟨hs, hd0⟩ := (Bool.and_eq_true _ _).mp hset
          exact ⟨s, StepsTo.refl, by simpa using hs⟩
        | inr hstep =>
          obtain ⟨i, hi, hi'⟩ := List.any_eq_true.mp hstep
          cases hsi : m.step s i with
          | none => simp [hsi] at hi'
          | some s' =>
            rw [hsi] at hi'
            simp only [Option.any_some] at hi'
            cases hd' : distOf dist s' with
            | none => simp [hd'] at hi'
            | some d' =>
              rw [hd'] at hi'
              have hlt : d' < d := by simpa using hi'
              obtain ⟨t, hsteps, ht⟩ := ih' d' hlt s' hd' (.step hr hi hsi)
              exact ⟨t, StepsTo.step hi hsi hsteps, ht⟩
    exact fun d s hd hr => keyN (d + 1) d (by omega) s hd hr
  intro s hr
  have hmem : s ∈ visited := (m.checkCertificate_sound hcert hr).1
  have hok := (List.all_eq_true.mp hsettle) s hmem
  unfold settleStepOk at hok
  cases hd : distOf dist s with
  | none => simp [hd] at hok
  | some d => exact key d s hd hr


end Machine

end Leanto
