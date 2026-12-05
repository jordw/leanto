import Proofs.Raft

/-!
# Proof: the Raft kit declares what the spec assumes

`Examples.RaftKit.Faults.spec` claims to be the environment that
`Specs/Raft.lean`'s `Step` describes. Here that claim is checked both ways
against the relational environment `Examples.RaftEnv.EnvStep` (Specs/Raft.lean):

* `reachable_of_env`: under any fault set at most as weak as `Faults.spec`
  (`f.le Faults.spec`), every reachable world's system is reachable in the
  spec, so `electionSafety_under` follows from the spec's proof; it proves
  `Spec.electionSafetyUnderKit`. A host that
  commits only those faults is covered by the proof.
* `env_of_reachable`: every system the spec reaches is reached under
  `Faults.spec`: the declaration allows no less than the spec.

Which of the faults outside `Faults.spec` the proof actually needs is not a
theorem here: the explorer shows, for each one, a shortest run that breaks
a property once it is allowed (`leanto-kit raft report`).
-/

namespace Examples.RaftKit.Proof
open Examples.Raft Examples.Raft.Spec Examples.RaftKit Examples.RaftEnv

/-- What `f.le Faults.spec` says, field by field. -/
theorem le_spec {f : Faults} (h : f.le Faults.spec = true) :
    f.misdelivery = false ∧ f.forgery = false ∧ f.loseTerm = false ∧ f.loseVote = false ∧
      f.loseLog = false ∧ f.sendBeforeSync = false := by
  simp [Faults.le, Fault.all, Faults.allows, Faults.spec, Faults.none] at h
  exact h

theorem persistent_ext {ps : Persistent} {n : Node} (ht : ps.currentTerm = n.currentTerm)
    (hv : ps.votedFor = n.votedFor) (hl : ps.log = n.log) : ps = n.persistent := by
  cases ps; simp_all [Node.persistent]

theorem step_of_env {f : Faults} {size : Nat} {w w' : World} (hf : f.le Faults.spec = true)
    (h : EnvStep f size w w') : Step size w.sys w'.sys := by
  obtain ⟨hmis, hforge, hterm, hvote, hlog, hsync⟩ := le_spec hf
  cases h with
  | electionTimeout i hi => exact .electionTimeout _ i hi
  | heartbeat i hi => exact .heartbeat _ i hi
  | clientRequest i cmd hi => exact .clientRequest _ i cmd hi
  | deliver k p j hd hj =>
    have hp : p ∈ w.sys.sent := List.mem_of_getElem? hd.1
    rcases hj with rfl | ⟨hm, _⟩
    · exact .deliver _ p hp
    · simp [hmis] at hm
  | forge p j hf' _ => simp [hforge] at hf'
  | restart i ps _ hi hr =>
    rcases hr with ⟨hs, _⟩ | ⟨ht, hv, hl⟩
    · simp [hsync] at hs
    · simp only [hterm, hvote, hlog, Bool.false_eq_true, or_false] at ht hv hl
      have := persistent_ext ht hv hl
      subst this
      rw [recover_persistent]
      exact .restart _ i hi

/-- Under fault sets no weaker than `Faults.spec`, the environment's runs
are runs of the spec. -/
theorem reachable_of_env {f : Faults} {size : Nat} {w : World} (hf : f.le Faults.spec = true)
    (h : EnvReachable f size w) : Reachable size w.sys := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact .step ih (step_of_env hf hs)

/-- Election safety holds in every environment that commits no fault outside
`Faults.spec`: with no crashes, a FIFO network, exactly-once delivery... -/
theorem electionSafety_under {f : Faults} (hf : f.le Faults.spec = true) :
    ∀ size w, EnvReachable f size w → ∀ t i j, (t, i) ∈ w.sys.elected → (t, j) ∈ w.sys.elected → i = j :=
  fun size _ hw => Examples.Raft.electionSafety size _ (reachable_of_env hf hw)

/-- Every system the spec reaches is reached by the environment `Faults.spec`
describes. -/
theorem env_of_reachable {size : Nat} {s : System} (h : Reachable size s) :
    ∃ w, EnvReachable Faults.spec size w ∧ w.sys = s := by
  induction h with
  | init => exact ⟨World.init size, .init, rfl⟩
  | step _ hs ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    cases hs with
    | electionTimeout i hi => exact ⟨_, .step hw (.electionTimeout w i hi), rfl⟩
    | heartbeat i hi => exact ⟨_, .step hw (.heartbeat w i hi), rfl⟩
    | clientRequest i cmd hi => exact ⟨_, .step hw (.clientRequest w i cmd hi), rfl⟩
    | deliver p hp =>
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
      have hd : Deliverable Faults.spec w k p :=
        ⟨hk, .inl rfl, .inl rfl, .inl rfl⟩
      exact ⟨_, .step hw (.deliver w k p p.dst hd (.inl rfl)), rfl⟩
    | restart i hi =>
      have hr : Restorable Faults.spec (w.sys.nodes i) (w.previous i) (w.sys.nodes i).persistent :=
        .inr ⟨.inl rfl, .inl rfl, .inl rfl⟩
      refine ⟨_, .step hw (.restart w i _ rfl hi hr), ?_⟩
      simp only [recover_persistent]

end Examples.RaftKit.Proof

open Examples.RaftKit.Proof in
theorem Examples.Raft.electionSafetyUnderKit : Examples.Raft.Spec.electionSafetyUnderKit :=
  fun _ hf => electionSafety_under hf
