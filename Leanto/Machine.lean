import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.MachineChunks

/-!
# Machines: TLA+-style state-machine checking (0.9)

A `Leanto.Machine σ ι` is a state machine in the TLA+ style: one initial
state, a guarded step (`none`: the input is not enabled in that state), a
finite list of inputs, and named boolean invariants.

```lean
structure Counter where n : Nat deriving BEq, Hashable, Repr, Leanto.EncodeJson, Leanto.DecodeJson

def counter : Leanto.Machine Counter Input where
  init := ⟨0⟩
  step s i := if s.n < 4 then some ⟨s.n + 1⟩ else none
  inputs := [.inc]
  invariants := [⟨"atMostFour", fun s => s.n ≤ 4⟩]
  settled s := s.n == 4
```

Tag the machine `@[leanto_machine]` and `leanto check <Module>` runs it
(`Leanto.Cli`): a compiled breadth-first search over the reachable states.
On a broken invariant it prints the *shortest* input sequence reaching the
bad state, as a JSON trace in the shape `leanto replay` uses for workflows
(`EncodeJson`: `{"machine": …, "steps":[{"state": …, "input": …}, …]}`,
the first step's `input` being `null`: it is the initial state).

## What a result means, and what it trusts

The inputs are a **bound**: every result — proved or searched — is a
theorem (or a claim) about the bounded model whose transitions use only
`i ∈ inputs`, never about inputs outside the list. Say so wherever you
state one. If your input type is finite and you can prove
`∀ i, i ∈ m.inputs` (`Machine.Complete`), `Machine.invariant_of_complete`
lifts a bounded result to every input.

Soundness is by certificate, not by proving the search. The search returns
its visited set; `Machine.checkCertificate` is a decidable check that the
set contains `init`, is closed under `step` for every input in the list,
and satisfies every invariant. `Machine.checkCertificate_sound` (induction
on `Machine.Reachable`) says the check implies every invariant on every
reachable state. Per machine you discharge the check once:

```lean
theorem counter_ok : counter.certified = true := by native_decide
theorem counter_invariants : ∀ s, counter.Reachable s → counter.AllInvariants s :=
  counter.invariant_of_certified counter_ok
```

`native_decide` **trusts the Lean compiler** (it adds the
`…._native.native_decide.ax_…` axiom on this toolchain): it is not one of leanto's kernel-checked
proofs. `#print axioms counter_ok` shows that trust. The same warning
applies to `leanto check`'s search itself: it re-checks its own
certificate before reporting success, but the run is evidence, not a
kernel proof, until the theorem above is in your tree.

"No stuck states" is checked too: from every reachable state a `settled`
state must be reachable. A backward search from the settled states gives
each reachable state a distance; `Machine.checkSettleCertificate` checks
that ranking (a settled state, or an input stepping to a strictly smaller
distance), and `Machine.settled_of_certificates` proves reachability of a
settled state from the two certificates. A state with no ranking is
reported with the shortest trace reaching it.

Liveness (`live`, under weak `fair` and strong `strong` fairness) is checked
by a search too, and a pass has a certificate: `Machine.liveCertified` is
discharged by `native_decide` like the safety one, and
`Machine.live_of_certified` says every fair run of the bounded model
satisfies the property (definitions and proof: "Fair runs, and a
certificate for a liveness pass" below).

The step function is an ordinary Lean function: keep it (and the state and
input types) in leanto's provable subset — no loops, no generics, no
first-class functions — tag it `@[leanto]`, and `leanto gen` compiles the
same step the checker runs. `Leanto.Workflow` is a machine leanto already
ships: `Machine.ofWorkflow` views a workflow started on a fixed input as
one (states are workflow steps, inputs are responses).
-/

namespace Leanto

/-- A named boolean invariant of a machine's states. -/
structure MachineInvariant (σ : Type) where
  name : String
  holds : σ → Bool

/-- A fairness class: a named family of inputs (`member`). Listed in a
machine's `fair`, a run must be weakly fair for it: if some input of the
family is enabled at every state from some point on, an input of the family
is taken infinitely often. Listed in `strong`, strongly fair: if some input
of the family is enabled infinitely often, one is taken infinitely often. -/
structure FairAction (ι : Type) where
  name : String
  member : ι → Bool

/-- A liveness property of a machine's runs. `trigger := none` is `◇goal`
from the initial state; `some p` is the leads-to `□(p → ◇goal)`. -/
structure Liveness (σ : Type) where
  name : String
  goal : σ → Bool
  trigger : Option (σ → Bool) := none

/-- One symmetry (e.g. a permutation of interchangeable nodes), as the maps
it induces on states and on inputs. Only used by `Machine.symAudit`. -/
structure SymAction (σ ι : Type) where
  state : σ → σ
  input : ι → ι

/-- A TLA+-style state machine over states `σ` and inputs `ι`, bounded to
`inputs`. `step s i = none` means input `i` is not enabled in `s`. -/
structure Machine (σ ι : Type) where
  init : σ
  step : σ → ι → Option σ
  /-- The bounded input alphabet: the only inputs any run (or theorem
  about this machine) ever takes. -/
  inputs : List ι
  invariants : List (MachineInvariant σ) := []
  /-- States the machine may legitimately rest in; every reachable state
  must be able to reach one (no stuck states). -/
  settled : σ → Bool := fun _ => true
  /-- Weak-fairness classes assumed of every run (none: any run goes). -/
  fair : List (FairAction ι) := []
  /-- Strong-fairness classes assumed of every run (TLA+ `SF`): a family
  enabled infinitely often is taken infinitely often. For a family that is
  enabled only intermittently, where weak fairness assumes nothing. -/
  strong : List (FairAction ι) := []
  /-- Liveness properties checked on the fair runs (none: not checked). -/
  live : List (Liveness σ) := []
  /-- The explicit, per-property escape from the vacuous-trigger rule:
  a liveness property whose trigger holds in no visited state FAILs by
  default (`trigger never reached: vacuous`), because it then says
  nothing. Listing `(property name, reason)` here documents, in the
  Lean, why a never-reached trigger is intended for that one property
  and lets it pass (with a printed note, and in the verdict line); a reason
  needs real content (`vacuousReasonOk`: 3 words, 12 characters) and each
  property may be listed once.
  Kept off `Liveness` itself so existing `⟨name, goal, trigger⟩`
  constructions keep compiling. -/
  vacuousAllowed : List (String × String) := []
  /-- States that exist only because of a bound (e.g. the self-loop a
  clamped counter `min (n + 1) bound` gets at `bound`, which the real
  system lacks). A liveness lasso whose cycle lies wholly in such states
  is not a bug and not a pass: it prints `INCONCLUSIVE (bound)` and
  `leanto check` exits 3. Defaulted to `fun _ => false`, so machines that
  do not set it behave exactly as before. -/
  atBound : σ → Bool := fun _ => false
  /-- Optional symmetry reduction: a canonical representative of each state's
  orbit under the machine's symmetries (e.g. node permutations). With it,
  `leanto check` searches the quotient (`Machine.quotientBy`): states are
  deduplicated by `canon`, so a class of symmetric states is visited once.
  What `canon` must satisfy for the result to be about the whole machine is
  `Machine.IsSymmetry` (invariants and `settled` symmetric, the step
  commuting with the symmetry); the lifting theorems are
  `Machine.invariant_of_symmetric_certificate` and
  `Machine.reachesSettled_of_symmetric_certificates`. `none` (the default):
  no reduction, the machine behaves and prints exactly as before. Liveness
  (`fair`/`strong`/`live`) is refused for a machine that declares it. -/
  canon : Option (σ → σ) := none
  /-- Audit of the symmetry, required with `canon` (`leanto check` refuses a
  `canon` with an empty `symAudit`): the maps of the symmetries `canon` is
  the orbit representative for (the whole group, identity included, closed
  under inverse). Inputs are compared by their JSON.
  `leanto check` verifies on every visited state and input that each one
  commutes with the step, preserves the invariants and `settled`, and
  that `canon` is unchanged by it; and that `canon` maps `init`, every
  visited state and every step result from one into its own orbit (so a
  `canon` that is not an orbit representative, e.g. a constant, fails).
  This is a runtime sanity check of the `IsSymmetry` obligations on the
  visited states, not part of the theorem. -/
  symAudit : List (SymAction σ ι) := []
  /-- The name of a proved symmetry theorem for this machine's `canon`:
  a declaration whose type is exactly `m.IsSymmetryOn Good canon` for
  some `Good`, with standard axioms only. `leanto check` validates that
  (type and axioms, in the environment it imported) before trusting it;
  with a validated name the runtime `symAudit` audit is skipped and the
  OK text says `symmetry proved: <name>` instead. The soundness
  statement relied on is the end-to-end theorem
  `Machine.symmetric_certificate_sound_on_fast` (the quotient
  certificates plus an `IsSymmetryOn` proof give every invariant, and
  reachability of a settled state, on the unreduced machine);
  counterexample lifting and replay in `checkReduced` are unchanged.
  A bare string is not a proof: `Machine.check` trusts the name only as
  the CLI validated it, and a machine whose name does not validate is
  refused by the CLI rather than audited-or-skipped on trust. `none`
  (the default): the audit above runs as before. -/
  provedSymmetry : Option String := none

namespace Machine

variable {σ ι : Type} (m : Machine σ ι)

/-- A machine from a total step function (every input always enabled). -/
def total (init : σ) (step : σ → ι → σ) (inputs : List ι)
    (invariants : List (MachineInvariant σ) := []) (settled : σ → Bool := fun _ => true) :
    Machine σ ι :=
  { init, step := fun s i => some (step s i), inputs, invariants, settled }

/-- Every input of the type is in the bounded list: only then does a
bounded result speak about inputs outside the list (there are none). -/
def Complete : Prop := ∀ i, i ∈ m.inputs

/-- Reachability in the bounded model: `init`, or one enabled step on an
input *from the list* (the membership is part of the step case). -/
inductive Reachable : σ → Prop where
  | init : Reachable m.init
  | step {s s' : σ} {i : ι} : Reachable s → i ∈ m.inputs → m.step s i = some s' → Reachable s'

/-- Every invariant holds of `s`, as a proposition. -/
def AllInvariants (s : σ) : Prop := ∀ inv ∈ m.invariants, inv.holds s = true

/-- Every invariant holds of `s`, decidably. -/
def invariantsHold (s : σ) : Bool := m.invariants.all fun inv => inv.holds s

theorem invariantsHold_eq_true {s : σ} : m.invariantsHold s = true ↔ m.AllInvariants s := by
  simp [invariantsHold, AllInvariants, List.all_eq_true]

/-- One or more steps on inputs from the list, from `s` to `t`. -/
inductive StepsTo : σ → σ → Prop where
  | refl {s : σ} : StepsTo s s
  | step {s s' t : σ} {i : ι} : i ∈ m.inputs → m.step s i = some s' → StepsTo s' t → StepsTo s t

/-- A settled state is reachable from `s` (in the bounded model). -/
def ReachesSettled (s : σ) : Prop := ∃ t, m.StepsTo s t ∧ m.settled t = true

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

/-! ## The compiled breadth-first search -/

/-- One step of a machine trace, in `leanto replay`'s trace shape: the
state reached, and the input that reached it (`none` for the initial
state). -/
structure TraceEntry (σ ι : Type) where
  state : σ
  input : Option ι
  deriving Repr, BEq, Leanto.EncodeJson, Leanto.DecodeJson

/-- A run of a machine, as JSON (`EncodeJson`): the machine's name and
every step with the input that produced it — the shape of a workflow
trace for `leanto replay`, with `machine` for `workflow` and `state`
for `step`. -/
structure Trace (σ ι : Type) where
  machine : String
  steps : List (TraceEntry σ ι)
  deriving Repr, BEq, Leanto.EncodeJson, Leanto.DecodeJson

/-- The trace of `inputs` run from `init` (`name`: the machine's name).
States after a disabled input are not produced: the run stops there. -/
def runTrace (name : String) (inputs : List ι) : Trace σ ι :=
  { machine := name, steps := go m.init inputs }
where
  go (s : σ) : List ι → List (TraceEntry σ ι)
    | [] => [{ state := s, input := none }]
    | i :: is =>
      { state := s, input := none } ::
        match m.step s i with
        | none => []
        | some s' => (go s' is).map fun e => if e.input.isNone then { e with input := some i } else e

/-- What the search found. `visited` is the certificate's set (as a list,
in discovery order, and as a `Std.HashSet`); on a broken invariant,
`failure` names it and `badState` is the first bad state found — breadth
first, so the trace to it is a shortest counterexample. -/
structure Result (σ ι : Type) [BEq σ] [Hashable σ] where
  visited : Std.HashSet σ
  visitedList : List σ
  transitions : Nat
  failure : Option (String × σ) := none
  /-- For each visited state but `init`: the state and input it was
  first reached from. -/
  parent : Std.HashMap σ (σ × ι) := {}

/-- Breadth-first search over the reachable states of the bounded model,
compiled code (`Std.HashSet` deduplication, a parent map for traces).
Stops at the first state breaking an invariant. -/
def bfs [BEq σ] [Hashable σ] : Result σ ι := Id.run do
  have : Inhabited σ := ⟨m.init⟩
  let mut visited : Std.HashSet σ := {}
  let mut order : Array σ := #[]
  let mut queue : Array σ := #[m.init]
  let mut parent : Std.HashMap σ (σ × ι) := {}
  let mut transitions := 0
  let mut failure : Option (String × σ) := none
  visited := visited.insert m.init
  order := order.push m.init
  if !m.invariantsHold m.init then
    failure := some ((m.invariants.find? (!·.holds m.init)).map (·.name) |>.getD "?", m.init)
  let mut qi := 0
  while qi < queue.size && failure.isNone do
    let s := queue[qi]!
    qi := qi + 1
    for i in m.inputs do
      if failure.isSome then break
      transitions := transitions + 1
      let some s' := m.step s i | continue
      if visited.contains s' then continue
      visited := visited.insert s'
      order := order.push s'
      parent := parent.insert s' (s, i)
      queue := queue.push s'
      if !m.invariantsHold s' then
        failure := some ((m.invariants.find? (!·.holds s')).map (·.name) |>.getD "?", s')
  return { visited, visitedList := order.toList, transitions, failure, parent }

/-- The visited set the compiled search returns for `m` (below), checked
with the hash-set certificate check (`checkCertificateFast`: linear in the
number of states; the theorem below states it for the list check, which
the two agree on, `certified_eq`). -/
def certified [BEq σ] [Hashable σ] : Bool := m.checkCertificateFast (m.bfs.visitedList)

theorem certified_eq [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ] :
    m.certified = m.checkCertificate (m.bfs.visitedList) :=
  m.checkCertificateFast_eq _

/-- Invariants on every reachable state, from a discharged certificate
(`by native_decide`: compiler-trusted, not kernel-checked). -/
theorem invariant_of_certified [BEq σ] [LawfulBEq σ] [Hashable σ]
    (h : m.certified = true) : ∀ {s : σ}, m.Reachable s → m.AllInvariants s :=
  fun hr => (m.checkCertificate_sound (by rw [← m.certified_eq]; exact h) hr).2

/-- Reachability with *arbitrary* inputs (not just the bounded list). -/
inductive ReachableAny : σ → Prop where
  | init : ReachableAny m.init
  | step {s s' : σ} {i : ι} : ReachableAny s → m.step s i = some s' → ReachableAny s'

theorem reachable_of_any (hc : m.Complete) : ∀ {s : σ}, m.ReachableAny s → m.Reachable s := by
  intro s hr
  induction hr with
  | init => exact Reachable.init
  | step _ hstep ih => exact Reachable.step ih (hc _) hstep

/-- With a complete input list, the bounded result is about every input:
a run using an arbitrary input is a bounded run. -/
theorem invariant_of_complete [BEq σ] [LawfulBEq σ] [Hashable σ]
    (h : m.certified = true) (hc : m.Complete) :
    ∀ {s : σ}, m.ReachableAny s → m.AllInvariants s :=
  fun hr => m.invariant_of_certified h (m.reachable_of_any hc hr)


/-! ## Symmetry reduction: the quotient machine and its lifting theorems

A machine may declare `canon`, a canonical representative per class of
symmetric states. The search then runs on the *quotient machine*
`quotientBy canon`: its initial state is `canon init`, its step is
`canon ∘ step`. Nothing here is proved about the search; the certificate
checks of the quotient are the ones above, and the theorems below lift their
verdicts to the original machine under `IsSymmetry`, whose fields are the
obligations of the declaration (never checked by leanto itself, only
sanity-audited, see `symAudit`). -/

/-- The machine over canonical representatives: `canon` applied to the
initial state and after every step. Same inputs, invariants and `settled`;
no liveness, no further reduction. -/
def quotientBy (c : σ → σ) : Machine σ ι :=
  { m with init := c m.init, step := fun s i => (m.step s i).map c,
           fair := [], strong := [], live := [], canon := none, symAudit := [],
           provedSymmetry := none }

/-- What a declared `canon` (here `c`) must satisfy. `rel s t` says `t` is
a symmetric image of `s` (an equivalence, `rel_symm` aside). `c` picks the
same representative for related states and a related one for each state;
invariants and `settled` do not tell related states apart; and the step
is simulated across related states (for permutations of nodes: the step at
a permuted state on the permuted input is the permuted step). -/
structure IsSymmetry (c : σ → σ) where
  rel : σ → σ → Prop
  rel_symm : ∀ {s t}, rel s t → rel t s
  canon_rel : ∀ s, rel s (c s)
  canon_eq : ∀ {s t}, rel s t → c s = c t
  inv_iff : ∀ {s t}, rel s t → (m.AllInvariants s ↔ m.AllInvariants t)
  settled_eq : ∀ {s t}, rel s t → m.settled s = m.settled t
  sim : ∀ {s t s' i}, rel s t → i ∈ m.inputs → m.step s i = some s' →
    ∃ j, j ∈ m.inputs ∧ ∃ t', m.step t j = some t' ∧ rel s' t'

/-- The usual way to get `IsSymmetry`: a group of symmetries acting on states
and inputs (`act`, `actI`; `inv g` the inverse of `g`), under which the inputs
list, the invariants and `settled` are closed, the step commutes, and `c`
picks a point of each orbit, the same one for every point of it. -/
structure GroupSymmetry (c : σ → σ) where
  G : Type
  act : G → σ → σ
  actI : G → ι → ι
  inv : G → G
  inv_act : ∀ g s, act (inv g) (act g s) = s
  inputs_closed : ∀ g i, i ∈ m.inputs → actI g i ∈ m.inputs
  step_comm : ∀ g s i, m.step (act g s) (actI g i) = (m.step s i).map (act g)
  invariants_symm : ∀ g s, m.AllInvariants (act g s) ↔ m.AllInvariants s
  settled_symm : ∀ g s, m.settled (act g s) = m.settled s
  canon_orbit : ∀ s, ∃ g, c s = act g s
  canon_inv : ∀ g s, c (act g s) = c s

/-- A group symmetry is a symmetry (`rel s t`: `t` is `s` acted on by some `g`). -/
def GroupSymmetry.isSymmetry {c : σ → σ} (S : m.GroupSymmetry c) : m.IsSymmetry c where
  rel s t := ∃ g, t = S.act g s
  rel_symm := by
    rintro s t ⟨g, rfl⟩
    exact ⟨S.inv g, (S.inv_act g s).symm⟩
  canon_rel s := S.canon_orbit s
  canon_eq := by
    rintro s t ⟨g, rfl⟩
    exact (S.canon_inv g s).symm
  inv_iff := by
    rintro s t ⟨g, rfl⟩
    exact (S.invariants_symm g s).symm
  settled_eq := by
    rintro s t ⟨g, rfl⟩
    exact (S.settled_symm g s).symm
  sim := by
    rintro s t s' i ⟨g, rfl⟩ hi hstep
    refine ⟨S.actI g i, S.inputs_closed g i hi, S.act g s', ?_, g, rfl⟩
    rw [S.step_comm, hstep]; rfl

/-- Every reachable state's canonical form is reachable in the quotient. -/
theorem reachable_canon {c : σ → σ} (S : m.IsSymmetry c) :
    ∀ {s : σ}, m.Reachable s → (m.quotientBy c).Reachable (c s) := by
  intro s hr
  induction hr with
  | init => exact Reachable.init
  | @step s s' i _ hi hstep ih =>
    obtain ⟨j, hj, t', ht', hrel⟩ := S.sim (S.canon_rel s) hi hstep
    rw [S.canon_eq hrel]
    exact Reachable.step ih hj (by simp [quotientBy, ht'])

/-- The lifting theorem for invariants. If the quotient machine's visited
set passes the certificate check, then for every reachable state of the
*original* machine: its canonical form is in the visited set, and every
invariant holds of it. -/
theorem invariant_of_symmetric_certificate [BEq σ] [LawfulBEq σ] {c : σ → σ}
    (S : m.IsSymmetry c) {visited : List σ}
    (h : (m.quotientBy c).checkCertificate visited = true) :
    ∀ {s : σ}, m.Reachable s → c s ∈ visited ∧ m.AllInvariants s := by
  intro s hr
  have h1 := (m.quotientBy c).checkCertificate_sound h (m.reachable_canon S hr)
  exact ⟨h1.1, (S.inv_iff (S.canon_rel s)).mpr h1.2⟩

/-- A settled state reachable in the quotient from `x` is reachable in the
original machine from every state related to `x`. -/
theorem reachesSettled_of_quotient {c : σ → σ} (S : m.IsSymmetry c) {x u : σ}
    (h : (m.quotientBy c).StepsTo x u) (hu : m.settled u = true) :
    ∀ {s : σ}, S.rel s x → m.ReachesSettled s := by
  induction h with
  | refl =>
    intro s hs
    exact ⟨s, StepsTo.refl, by rw [S.settled_eq hs]; exact hu⟩
  | @step x x' u i hi hstep _ ih =>
    intro s hs
    have hstep' : (m.step x i).map c = some x' := hstep
    cases hy : m.step x i with
    | none => simp [hy] at hstep'
    | some y =>
      rw [hy] at hstep'
      have hx' : c y = x' := Option.some.inj hstep'
      obtain ⟨j, hj, t', ht', hrel⟩ := S.sim (S.rel_symm hs) hi hy
      have : S.rel t' x' := by rw [← hx', S.canon_eq hrel]; exact S.canon_rel t'
      obtain ⟨w, hw, hws⟩ := ih hu this
      exact ⟨w, StepsTo.step hj ht' hw, hws⟩

/-- The lifting theorem for "no stuck states": from the two certificates of
the quotient, a settled state is reachable from every reachable state of the
original machine. -/
theorem reachesSettled_of_symmetric_certificates [BEq σ] [LawfulBEq σ] {c : σ → σ}
    (S : m.IsSymmetry c) {visited : List σ} {dist : List (σ × Nat)}
    (hcert : (m.quotientBy c).checkCertificate visited = true)
    (hsettle : (m.quotientBy c).checkSettleCertificate visited dist = true) :
    ∀ {s : σ}, m.Reachable s → m.ReachesSettled s := by
  intro s hr
  obtain ⟨u, hsteps, hu⟩ :=
    (m.quotientBy c).settled_of_certificates hcert hsettle (m.reachable_canon S hr)
  exact m.reachesSettled_of_quotient S hsteps hu (S.canon_rel s)

/-- What the symmetry-reduced certificate proves, in one statement: if the
visited set passes the quotient's certificate and `canon` is a symmetry,
every reachable state of the original machine has its canonical form
visited, satisfies every invariant, and reaches a settled state (given the
ranking certificate). -/
theorem symmetric_certificate_sound [BEq σ] [LawfulBEq σ] {c : σ → σ}
    (S : m.IsSymmetry c) {visited : List σ} {dist : List (σ × Nat)}
    (hcert : (m.quotientBy c).checkCertificate visited = true)
    (hsettle : (m.quotientBy c).checkSettleCertificate visited dist = true) :
    ∀ {s : σ}, m.Reachable s →
      c s ∈ visited ∧ m.AllInvariants s ∧ m.ReachesSettled s :=
  fun hr => ⟨(m.invariant_of_symmetric_certificate S hcert hr).1,
    (m.invariant_of_symmetric_certificate S hcert hr).2,
    m.reachesSettled_of_symmetric_certificates S hcert hsettle hr⟩

/-- The visited set of the quotient's search, checked: the symmetric
analogue of `certified` (`by native_decide`, compiler-trusted). -/
def certifiedBy [BEq σ] [Hashable σ] (c : σ → σ) : Bool :=
  (m.quotientBy c).checkCertificate (m.quotientBy c).bfs.visitedList

/-- `symmetric_certificate_sound`'s invariant half, from `certifiedBy`. -/
theorem invariant_of_certifiedBy [BEq σ] [LawfulBEq σ] [Hashable σ] {c : σ → σ}
    (S : m.IsSymmetry c) (h : m.certifiedBy c = true) :
    ∀ {s : σ}, m.Reachable s → m.AllInvariants s :=
  fun hr => (m.invariant_of_symmetric_certificate S h hr).2

/-! ## Symmetry on well-formed states (`IsSymmetryOn`)

`IsSymmetry` quantifies over *every* state of the type, and a machine whose
state type admits ill-formed values (a worker list of the wrong length, a
ballot naming an acceptor) can make it simply false there, while every
obligation holds on the states the machine can actually reach. `IsSymmetryOn`
is the same structure with every obligation restricted to a predicate `Good`
(typically `Reachable`, or a well-formedness condition every reachable state
satisfies): `canon` must pick a related representative of each `Good` state
only, and the step must stay inside `Good`. The lifting theorems below are
the `IsSymmetry` ones with `Good` carried through, and are what a machine
whose raw `IsSymmetry` is false on ill-formed states proves instead. -/

/-- What a declared `canon` (here `c`) must satisfy on `Good` states. -/
structure IsSymmetryOn (Good : σ → Prop) (c : σ → σ) where
  rel : σ → σ → Prop
  good_rel : ∀ {s t}, rel s t → Good s ∧ Good t
  rel_symm : ∀ {s t}, rel s t → rel t s
  canon_rel : ∀ {s}, Good s → rel s (c s)
  canon_eq : ∀ {s t}, rel s t → c s = c t
  inv_iff : ∀ {s t}, rel s t → (m.AllInvariants s ↔ m.AllInvariants t)
  settled_eq : ∀ {s t}, rel s t → m.settled s = m.settled t
  sim : ∀ {s t s' i}, rel s t → i ∈ m.inputs → m.step s i = some s' →
    ∃ j, j ∈ m.inputs ∧ ∃ t', m.step t j = some t' ∧ rel s' t'
  good_init : Good m.init
  good_step : ∀ {s s' i}, Good s → i ∈ m.inputs → m.step s i = some s' → Good s'

/-- Naming a proved symmetry (`provedSymmetry`) does not change any
`IsSymmetryOn` obligation: the fields mention only `init`, `step`,
`inputs`, `invariants` and `settled` of the machine, all of which a
structure update of `provedSymmetry` leaves definitionally unchanged,
so the same proof terms serve the updated machine. This is what lets
a machine attach its proof's name (`Machine.provedSymmetry`) to a
machine value built by a generic constructor, without reproving the
symmetry for the updated value. -/
def IsSymmetryOn.withProvedSymmetry {Good : σ → Prop} {c : σ → σ}
    (S : m.IsSymmetryOn Good c) (ps : Option String) :
    ({ m with provedSymmetry := ps }).IsSymmetryOn Good c where
  rel := S.rel
  good_rel := S.good_rel
  rel_symm := S.rel_symm
  canon_rel := S.canon_rel
  canon_eq := S.canon_eq
  inv_iff := S.inv_iff
  settled_eq := S.settled_eq
  sim := S.sim
  good_init := S.good_init
  good_step := S.good_step

/-- Transport an `IsSymmetryOn` across two canonical-choice
functions that agree on `Good` states: only `canon_rel` and
`canon_eq` mention the choice function, and both follow from the
agreement (related states are `Good` by `good_rel`). This is how a
machine whose search uses a cheaper-but-equal-on-`Good` `canon`
(e.g. a fingerprint-first fold) reuses a proof written for the
direct one. -/
def IsSymmetryOn.of_canon_eq_on_good {Good : σ → Prop} {c₁ c₂ : σ → σ}
    (S : m.IsSymmetryOn Good c₁) (heq : ∀ s, Good s → c₂ s = c₁ s) :
    m.IsSymmetryOn Good c₂ where
  rel := S.rel
  good_rel := S.good_rel
  rel_symm := S.rel_symm
  canon_rel := by
    intro s hs
    rw [heq s hs]
    exact S.canon_rel hs
  canon_eq := by
    intro s t hr
    rw [heq s (S.good_rel hr).1, heq t (S.good_rel hr).2]
    exact S.canon_eq hr
  inv_iff := S.inv_iff
  settled_eq := S.settled_eq
  sim := S.sim
  good_init := S.good_init
  good_step := S.good_step

/-- Every reachable state is `Good`. -/
theorem reachable_good_on {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c) :
    ∀ {s : σ}, m.Reachable s → Good s := by
  intro s hr
  induction hr with
  | init => exact S.good_init
  | @step s s' i _ hi hstep ih => exact S.good_step ih hi hstep

/-- Every reachable state's canonical form is reachable in the quotient. -/
theorem reachable_canon_on {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c) :
    ∀ {s : σ}, m.Reachable s → (m.quotientBy c).Reachable (c s) := by
  intro s hr
  induction hr with
  | init => exact Reachable.init
  | @step s s' i hs hi hstep ih =>
    obtain ⟨j, hj, t', ht', hrel⟩ :=
      S.sim (S.canon_rel (m.reachable_good_on S hs)) hi hstep
    rw [S.canon_eq hrel]
    exact Reachable.step ih hj (by simp [quotientBy, ht'])

/-- The lifting theorem for invariants, on `Good` states. -/
theorem invariant_of_symmetric_certificate_on [BEq σ] [LawfulBEq σ]
    {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c) {visited : List σ}
    (h : (m.quotientBy c).checkCertificate visited = true) :
    ∀ {s : σ}, m.Reachable s → c s ∈ visited ∧ m.AllInvariants s := by
  intro s hr
  have h1 := (m.quotientBy c).checkCertificate_sound h (m.reachable_canon_on S hr)
  exact ⟨h1.1, (S.inv_iff (S.canon_rel (m.reachable_good_on S hr))).mpr h1.2⟩

/-- A settled state reachable in the quotient from `x` is reachable in the
original machine from every `Good` state related to `x`. -/
theorem reachesSettled_of_quotient_on {Good : σ → Prop} {c : σ → σ}
    (S : m.IsSymmetryOn Good c) {x u : σ}
    (h : (m.quotientBy c).StepsTo x u) (hu : m.settled u = true) :
    ∀ {s : σ}, S.rel s x → m.ReachesSettled s := by
  induction h with
  | refl =>
    intro s hs
    exact ⟨s, StepsTo.refl, by rw [S.settled_eq hs]; exact hu⟩
  | @step x x' u i hi hstep _ ih =>
    intro s hs
    have hstep' : (m.step x i).map c = some x' := hstep
    cases hy : m.step x i with
    | none => simp [hy] at hstep'
    | some y =>
      rw [hy] at hstep'
      have hx' : c y = x' := Option.some.inj hstep'
      obtain ⟨j, hj, t', ht', hrel⟩ := S.sim (S.rel_symm hs) hi hy
      have hrel' : S.rel t' x' := by
        rw [← hx', S.canon_eq hrel]
        exact S.canon_rel (S.good_rel hrel).2
      obtain ⟨w, hw, hws⟩ := ih hu hrel'
      exact ⟨w, StepsTo.step hj ht' hw, hws⟩

/-- The lifting theorem for "no stuck states", on `Good` states. -/
theorem reachesSettled_of_symmetric_certificates_on [BEq σ] [LawfulBEq σ]
    {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c) {visited : List σ}
    {dist : List (σ × Nat)}
    (hcert : (m.quotientBy c).checkCertificate visited = true)
    (hsettle : (m.quotientBy c).checkSettleCertificate visited dist = true) :
    ∀ {s : σ}, m.Reachable s → m.ReachesSettled s := by
  intro s hr
  obtain ⟨u, hsteps, hu⟩ :=
    (m.quotientBy c).settled_of_certificates hcert hsettle (m.reachable_canon_on S hr)
  exact m.reachesSettled_of_quotient_on S hsteps hu
    (S.canon_rel (m.reachable_good_on S hr))

/-- What the symmetry-reduced certificates prove, on `Good` states, in one
statement. -/
theorem symmetric_certificate_sound_on [BEq σ] [LawfulBEq σ]
    {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c) {visited : List σ}
    {dist : List (σ × Nat)}
    (hcert : (m.quotientBy c).checkCertificate visited = true)
    (hsettle : (m.quotientBy c).checkSettleCertificate visited dist = true) :
    ∀ {s : σ}, m.Reachable s →
      c s ∈ visited ∧ m.AllInvariants s ∧ m.ReachesSettled s :=
  fun hr => ⟨(m.invariant_of_symmetric_certificate_on S hcert hr).1,
    (m.invariant_of_symmetric_certificate_on S hcert hr).2,
    m.reachesSettled_of_symmetric_certificates_on S hcert hsettle hr⟩

/-- The end-to-end soundness statement for a machine whose symmetry is
proved (`provedSymmetry`, skipped runtime audit): the *fast* quotient
certificates `leanto check` re-checks (`checkCertificateFast` and
`checkSettleCertificateFast`, equal to the list certificates under a
lawful hash by `checkCertificateFast_eq` /
`checkSettleCertificateFast_eq`) plus a proof `S` of
`IsSymmetryOn Good c` give, for every reachable state of the
*unreduced* machine, that its canonical form was visited, every
invariant holds, and a settled state is reachable. This is the
statement the proved-symmetry fast path in `checkReduced` relies on:
the CLI checks that the named theorem has exactly the type
`m.IsSymmetryOn Good c` (for that machine and its `canon`) with
standard axioms only, and the certificate re-checks are the quotient
ones above. Counterexamples on the proved path are still lifted to
runs of the unreduced machine and replayed (`liftedTrace`). -/
theorem symmetric_certificate_sound_on_fast [BEq σ] [LawfulBEq σ] [Hashable σ]
    [EquivBEq σ] [LawfulHashable σ]
    {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c) {visited : List σ}
    {dist : List (σ × Nat)}
    (hcert : (m.quotientBy c).checkCertificateFast visited = true)
    (hsettle : (m.quotientBy c).checkSettleCertificateFast visited dist = true) :
    ∀ {s : σ}, m.Reachable s →
      c s ∈ visited ∧ m.AllInvariants s ∧ m.ReachesSettled s :=
  m.symmetric_certificate_sound_on S
    (by rwa [(m.quotientBy c).checkCertificateFast_eq] at hcert)
    (by rwa [(m.quotientBy c).checkSettleCertificateFast_eq] at hsettle)

/-- `symmetric_certificate_sound_on`'s invariant half, from `certifiedBy`. -/
theorem invariant_of_certifiedBy_on [BEq σ] [LawfulBEq σ] [Hashable σ]
    {Good : σ → Prop} {c : σ → σ} (S : m.IsSymmetryOn Good c)
    (h : m.certifiedBy c = true) :
    ∀ {s : σ}, m.Reachable s → m.AllInvariants s :=
  fun hr => (m.invariant_of_symmetric_certificate_on S h hr).2

/-- The shortest input sequence reaching `target` (rebuilt from the
search's parent map), with the states along it, `init` first. -/
def pathTo [BEq σ] [Hashable σ] (r : Result σ ι) (target : σ) : List ι × List σ := Id.run do
  let mut inputs : List ι := []
  let mut states : List σ := [target]
  let mut cur := target
  while cur != m.init do
    match r.parent[cur]? with
    | some (p, i) => inputs := i :: inputs; states := p :: states; cur := p
    | none => break
  return (inputs, states)

/-- The trace to `target`, in the replay shape. -/
def traceTo [BEq σ] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) (target : σ) : Trace σ ι :=
  let (inputs, states) := m.pathTo r target
  { machine := name,
    steps := states.zipIdx.map fun (s, k) =>
      { state := s, input := if k == 0 then none else inputs[k - 1]? } }

/-- The trace to `target` as JSON text. -/
def traceText [BEq σ] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) (target : σ) : String :=
  encodeJson (m.traceTo name r target)

/-- Distances to a settled state, by backward search from the settled
visited states over the bounded model's transitions. Passes repeat until
one ranks nothing new (more passes would repeat it); lookups go through a
hash map, the result is the list `checkSettleCertificate` reads. -/
def settleDistances [BEq σ] [Hashable σ] (visited : List σ) : List (σ × Nat) := Id.run do
  let mut dist : List (σ × Nat) := []
  let mut ranked : Std.HashMap σ Nat := {}
  for s in visited do
    if m.settled s then
      dist := (s, 0) :: dist
      ranked := ranked.insert s 0
  for _ in visited do
    let mut changed := false
    for s in visited do
      if ranked.contains s then continue
      for i in m.inputs do
        let some s' := m.step s i | continue
        if let some d := ranked[s']? then
          dist := (s, d + 1) :: dist
          ranked := ranked.insert s (d + 1)
          changed := true
          break
    if !changed then break
  return dist

/-! ## Liveness under weak fairness (prototype)

Runs are the infinite paths of the bounded model, plus the finite paths
that end in a state enabling no input (those stutter forever). A run is
*fair* if it is weakly fair for every class in `fair`. `◇goal` /
`□(trigger → ◇goal)` fails iff a fair run avoids `goal` from a reachable
trigger state on forever: a *lasso* (stem, then a cycle repeated forever,
or a stop). Found by strongly connected components of the `¬goal` graph:
a component is fair iff it has an edge and, for each class, a state where
the class is disabled or an internal edge taking it (a closed walk can
cover all of it). Design: proposals/machine-liveness.md. -/

/-- A liveness counterexample in JSON (`EncodeJson`): `stem` runs from the
initial state (first `input` is `null`) to the state where the cycle
starts; `cycle` is the steps from there back to it (empty: the machine
stops there). `triggerAt` is the stem position of the trigger state. -/
structure LassoTrace (σ ι : Type) where
  machine : String
  property : String
  triggerAt : Nat
  stem : List (TraceEntry σ ι)
  cycle : List (TraceEntry σ ι)
  deriving Repr, BEq, Leanto.EncodeJson, Leanto.DecodeJson

/-- Some input of the class is enabled in `s`. -/
def classEnabled (c : FairAction ι) (s : σ) : Bool :=
  m.inputs.any fun i => c.member i && (m.step s i).isSome

/-- Run the entries' steps from `s`; the state reached if every entry is
an enabled step, on an input of the machine's `inputs` list, to the state
it names. -/
def replayEntries [BEq σ] [BEq ι] (s : σ) : List (TraceEntry σ ι) → Option σ
  | [] => some s
  | e :: es => match e.input with
    | none => none
    | some i =>
      if m.inputs.contains i && m.step s i == some e.state then replayEntries e.state es else none

/-- Independent check of a liveness counterexample: a real run from
`init`, the trigger holding at `triggerAt`, `goal` false from there on,
a closing cycle (or a stop), weakly fair for every class. -/
def checkLasso [BEq σ] [BEq ι] (l : Liveness σ) (t : LassoTrace σ ι) : Bool :=
  match t.stem with
  | [] => false
  | e0 :: rest =>
    let last := (e0 :: rest).getLast?.map (·.state)
    e0.state == m.init && e0.input.isNone &&
    (m.replayEntries e0.state rest).isSome &&
    (match t.stem[t.triggerAt]? with
     | none => false
     | some e => match l.trigger with
       | none => t.triggerAt == 0
       | some f => f e.state) &&
    (t.stem.drop t.triggerAt).all (fun e => !l.goal e.state) &&
    (match last with
     | none => false
     | some tl =>
       (m.replayEntries tl t.cycle == some tl) &&
       t.cycle.all (fun e => !l.goal e.state) &&
       (!t.cycle.isEmpty || m.inputs.all fun i => (m.step tl i).isNone) &&
       (m.fair.all fun c =>
         (tl :: t.cycle.map (·.state)).any (fun s => !m.classEnabled c s) ||
         t.cycle.any (fun e => e.input.any c.member)) &&
       (m.strong.all fun c =>
         (tl :: t.cycle.map (·.state)).all (fun s => !m.classEnabled c s) ||
         t.cycle.any (fun e => e.input.any c.member)))

/-- What a node of the certificate's rank tree is (see `LiveCert`). -/
inductive CertKind where
  /-- A component with no edge inside it: a run leaves it at once. -/
  | trivial
  /-- Weak class `c` (an index into `fair`) is enabled at every state of
  the node and taken by no edge inside it. -/
  | wf (c : Nat)
  /-- Strong class `c` (an index into `strong`) is taken by no edge inside
  the node; the states enabling it are cut off and the rest is ranked
  further down. -/
  | sf (c : Nat)
  deriving BEq, Hashable, Repr

/-- A certificate that a liveness property holds under the machine's
fairness (`Machine.checkLiveCert`): the states `rank`ed, each with a rank
vector (its path in a tree of strongly connected components: one Nat per
level, an edge going to a lower index at the level where the two paths
part), and per tree node (a vector prefix) its `kind`. -/
structure LiveCert (σ : Type) where
  rank : List (σ × List Nat)
  kinds : List (List Nat × CertKind)

/-- The search graph of a completed search, for the liveness analysis:
node `k` is the `k`-th visited state; `adj[k]` lists its edges (target node,
index in `inputs`); `mem[c][j]` says whether input `j` is in fairness class
`c`. Classes `0 … nw - 1` are the machine's weak classes (`fair`), the rest
its strong ones (`strong`). -/
structure LiveGraph where
  n : Nat
  adj : Array (Array (Nat × Nat))
  mem : Array (Array Bool)
  nw : Nat

/-- The graph of the search `r` of `m`. -/
def liveGraph [BEq σ] [Hashable σ] (r : Result σ ι) : LiveGraph := Id.run do
  have : Inhabited σ := ⟨m.init⟩
  let states := r.visitedList.toArray
  let mut idx : Std.HashMap σ Nat := {}
  for k in [0:states.size] do idx := idx.insert states[k]! k
  let mut adj : Array (Array (Nat × Nat)) := #[]
  for s in states do
    let mut es : Array (Nat × Nat) := #[]
    for (i, j) in m.inputs.zipIdx do
      if let some s' := m.step s i then es := es.push (idx[s']!, j)
    adj := adj.push es
  let mem := (m.fair ++ m.strong).toArray.map fun c => (m.inputs.map c.member).toArray
  return { n := states.size, adj, mem, nw := m.fair.length }

/-- Some edge of node `k` is in class `c`: the class is enabled at `k`
(the same as `classEnabled`, on the graph). -/
def LiveGraph.enabled (g : LiveGraph) (c k : Nat) : Bool :=
  (g.adj[k]!).any fun (_, j) => (g.mem[c]!)[j]!

/-- Strongly connected components of the subgraph on the `act` nodes
(iterative Tarjan): each node's component number (`n` off `act`) and the
number of components. A component's number is above those of every
component it has an edge to. -/
def LiveGraph.sccs (g : LiveGraph) (act : Array Bool) : Array Nat × Nat := Id.run do
  let n := g.n
  let adj := g.adj
  let mut index : Array Nat := Array.replicate n n
  let mut low : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut comp : Array Nat := Array.replicate n n
  let mut ptr : Array Nat := Array.replicate n 0
  let mut counter := 0
  let mut ncomp := 0
  let mut stack : Array Nat := #[]
  for root in [0:n] do
    if !act[root]! || index[root]! != n then continue
    index := index.set! root counter; low := low.set! root counter; counter := counter + 1
    stack := stack.push root; onStack := onStack.set! root true
    let mut calls : Array Nat := #[root]
    while !calls.isEmpty do
      let v := calls.back!
      if ptr[v]! < (adj[v]!).size then
        let (w, _) := (adj[v]!)[ptr[v]!]!
        ptr := ptr.modify v (· + 1)
        if !act[w]! then continue
        if index[w]! == n then
          index := index.set! w counter; low := low.set! w counter; counter := counter + 1
          stack := stack.push w; onStack := onStack.set! w true
          calls := calls.push w
        else if onStack[w]! then
          low := low.set! v (min low[v]! index[w]!)
      else
        calls := calls.pop
        if low[v]! == index[v]! then
          let mut going := true
          while going do
            let w := stack.back!
            stack := stack.pop
            onStack := onStack.set! w false
            comp := comp.set! w ncomp
            if w == v then going := false
          ncomp := ncomp + 1
        if !calls.isEmpty then
          let p := calls.back!
          low := low.set! p (min low[p]! low[v]!)
  return (comp, ncomp)

/-- What the fairness-aware decomposition of the `¬goal` region found.
`fcomp[k]` numbers the *fair* strongly connected sub-components (see
`LiveGraph.decompose`), `n` for a node in none. Every other region node has
a rank vector `vec[k]` (its path in the decomposition tree), and `kinds`
says what each tree node is: the certificate's data. -/
structure Decomp where
  nfair : Nat
  fcomp : Array Nat
  vec : Array (List Nat)
  kinds : Array (List Nat × CertKind)

/-- Emerson–Lei decomposition of the subgraph on `region`. Work list of
(tree node, active nodes). The strongly connected components of the active
nodes are the children, numbered as `sccs` numbers them (an edge between two
children goes to the lower one). For a component `C`:
* no edge inside `C`: `trivial`;
* a weak class enabled at every state of `C`, taken by no edge inside `C`:
  `wf c` (no sub-run of `C` is weakly fair either: nothing to refine);
* a strong class enabled somewhere in `C`, taken by no edge inside `C`:
  `sf c`. A strongly fair run staying in `C` visits the states enabling `c`
  only finitely often, so those states are cut off (they keep the rank
  vector of `C`) and the rest of `C` is decomposed in turn;
* otherwise `C` is *fair*: a closed walk through all of it is fair.
Each cut removes the states enabling a class, so a class is cut at most
once on a path and the tree has depth at most `strong.length + 1`. With no
strong class nothing is cut: the fair components are the old weak-fairness
ones. -/
def LiveGraph.decompose (g : LiveGraph) (region : Array Bool) : Decomp := Id.run do
  let n := g.n
  let nc := g.mem.size
  let mut fcomp : Array Nat := Array.replicate n n
  let mut nfair := 0
  let mut vec : Array (List Nat) := Array.replicate n []
  let mut kinds : Array (List Nat × CertKind) := #[]
  let mut work : Array (List Nat × Array Bool) := #[([], region)]
  let mut wi := 0
  while wi < work.size do
    let (p, act) := work[wi]!
    wi := wi + 1
    let (comp, ncomp) := g.sccs act
    let mut members : Array (Array Nat) := Array.replicate ncomp #[]
    for k in [0:n] do
      if act[k]! then members := members.modify comp[k]! (·.push k)
    for ci in [0:ncomp] do
      let cs := members[ci]!
      let q := p ++ [ci]
      let mut hasEdge := false
      let mut taken : Array Bool := Array.replicate nc false
      for k in cs do
        for (w, j) in g.adj[k]! do
          if act[w]! && comp[w]! == ci then
            hasEdge := true
            for c in [0:nc] do
              if (g.mem[c]!)[j]! then taken := taken.set! c true
      let mut verdict : Option CertKind := none
      if !hasEdge then verdict := some .trivial
      else
        for c in [0:g.nw] do
          if verdict.isNone && !taken[c]! && cs.all (g.enabled c ·) then verdict := some (.wf c)
        for c in [g.nw:nc] do
          if verdict.isNone && !taken[c]! && cs.any (g.enabled c ·) then verdict := some (.sf (c - g.nw))
      match verdict with
      | none =>
        for k in cs do fcomp := fcomp.set! k nfair
        nfair := nfair + 1
      | some .trivial =>
        kinds := kinds.push (q, .trivial)
        for k in cs do vec := vec.set! k q
      | some (.wf c) =>
        kinds := kinds.push (q, .wf c)
        for k in cs do vec := vec.set! k q
      | some (.sf c) =>
        kinds := kinds.push (q, .sf c)
        let mut sub : Array Bool := Array.replicate n false
        for k in cs do
          if g.enabled (g.nw + c) k then vec := vec.set! k q
          else sub := sub.set! k true
        if cs.any (!g.enabled (g.nw + c) ·) then work := work.push (q, sub)
  return { nfair, fcomp, vec, kinds }

/-- A fair run violating `l`, as a lasso, if there is one (`none`: `l`
holds of the bounded model under the machine's fairness). `r` is the
completed search of `m`. With `realOnly`, only targets whose cycle need
not lie wholly in `atBound` states count: fair components with a
non-`atBound` member and non-`atBound` stops. A component that is not
wholly at the bound does contain a fair closed walk through one of its
non-bound states (strong connectivity: visit it, then the fairness
witnesses as usual), and the walk built below does visit one, so
`realOnly` misses no non-bound lasso — in particular the search never
stops at an at-bound lasso and overlooks a real one. Without
`realOnly` every fair target counts, as before. -/
def liveLassoMode [BEq σ] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) (l : Liveness σ) (realOnly : Bool) :
    Option (LassoTrace σ ι) := Id.run do
  have : Inhabited σ := ⟨m.init⟩
  let states := r.visitedList.toArray
  let g := m.liveGraph r
  let n := g.n
  let nc := g.mem.size
  let adj := g.adj
  let mem := g.mem
  let region : Array Bool := states.map fun s => !l.goal s
  let enabled := fun (c k : Nat) => g.enabled c k
  -- the fair strongly connected (sub-)components of the `¬goal` states
  let d := g.decompose region
  let fcomp := d.fcomp
  let boundState : Array Bool := states.map m.atBound
  let mut compNonBound : Array Bool := Array.replicate d.nfair false
  for k in [0:n] do
    if region[k]! && fcomp[k]! != n && !boundState[k]! then
      compNonBound := compNonBound.set! (fcomp[k]!) true
  -- targets: states from which a fair run can stay in `¬goal` forever;
  -- with `realOnly`, only those that can do so off the bound
  let target : Array Bool := (List.range n).toArray.map fun k =>
    region[k]! && (if realOnly then
      ((adj[k]!).isEmpty && !boundState[k]!) ||
        (fcomp[k]! != n && compNonBound[fcomp[k]!]!)
    else (adj[k]!).isEmpty || fcomp[k]! != n)
  let mut radj : Array (Array (Nat × Nat)) := Array.replicate n #[]
  for k in [0:n] do
    if !region[k]! then continue
    for (w, j) in adj[k]! do
      if region[w]! then radj := radj.modify w (·.push (k, j))
  let mut reach := target
  let mut nxt : Array (Option (Nat × Nat)) := Array.replicate n none
  let mut queue : Array Nat := (List.range n).toArray.filter (target[·]!)
  let mut qi := 0
  while qi < queue.size do
    let w := queue[qi]!
    qi := qi + 1
    for (v, j) in radj[w]! do
      if !reach[v]! then
        reach := reach.set! v true
        nxt := nxt.set! v (some (w, j))
        queue := queue.push v
  -- the first (breadth-first) reachable trigger state that can be trapped
  let some p := (List.range n).find? (fun k =>
      region[k]! && reach[k]! &&
      match l.trigger with
      | none => k == 0
      | some f => f states[k]!) | return none
  -- from the trigger state to a target
  let mut walk : Array (Nat × Nat) := #[]
  let mut cur := p
  while !target[cur]! do
    let some (w, j) := nxt[cur]! | break
    walk := walk.push (w, j)
    cur := w
  let t := cur
  -- the cycle: a closed walk from `t` meeting every class's witness
  let mut cyc : Array (Nat × Nat) := #[]
  if !(adj[t]!).isEmpty then
    let ct := fcomp[t]!
    let members := (List.range n).toArray.filter fun v => region[v]! && fcomp[v]! == ct
    let pathIn := fun (a b : Nat) => Id.run do
      let mut prev : Std.HashMap Nat (Nat × Nat) := {}
      let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert a
      let mut q : Array Nat := #[a]
      let mut qi := 0
      while qi < q.size && !seen.contains b do
        let v := q[qi]!
        qi := qi + 1
        for (w, j) in adj[v]! do
          if region[w]! && fcomp[w]! == ct && !seen.contains w then
            seen := seen.insert w
            prev := prev.insert w (v, j)
            q := q.push w
      let mut out : List (Nat × Nat) := []
      let mut c := b
      while c != a do
        let some (v, j) := prev[c]? | break
        out := (c, j) :: out
        c := v
      return out.toArray
    let internal := fun (c : Nat) => members.findSome? fun u =>
      (adj[u]!).findSome? fun (w, j) =>
        if region[w]! && fcomp[w]! == ct && (mem[c]!)[j]! then some (u, w, j) else none
    let anyEdge := members.findSome? fun u =>
      (adj[u]!).findSome? fun (w, j) =>
        if region[w]! && fcomp[w]! == ct then some (u, w, j) else none
    let mut pos := t
    if realOnly && boundState[t]! then
      if let some v := members.find? (fun v => !boundState[v]!) then
        cyc := cyc ++ pathIn pos v; pos := v
    for c in [0:nc] do
      if c < g.nw then
        -- weak: a state where the class is disabled, else an edge taking it
        match members.find? (!enabled c ·) with
        | some d => cyc := cyc ++ pathIn pos d; pos := d
        | none =>
          if let some (u, w, j) := internal c then
            cyc := cyc ++ pathIn pos u; cyc := cyc.push (w, j); pos := w
      else if members.any (enabled c ·) then
        -- strong: enabled somewhere in the component, so an edge taking it
        if let some (u, w, j) := internal c then
          cyc := cyc ++ pathIn pos u; cyc := cyc.push (w, j); pos := w
    if cyc.isEmpty then
      if let some (u, w, j) := anyEdge then
        cyc := cyc ++ pathIn pos u; cyc := cyc.push (w, j); pos := w
    cyc := cyc ++ pathIn pos t
  let entry := fun (w j : Nat) => ({ state := states[w]!, input := m.inputs[j]? } : TraceEntry σ ι)
  let head := (m.traceTo name r states[p]!).steps
  let lasso : LassoTrace σ ι :=
    { machine := name, property := l.name, triggerAt := head.length - 1,
      stem := head ++ walk.toList.map (fun (w, j) => entry w j),
      cycle := cyc.toList.map fun (w, j) => entry w j }
  return some lasso

/-- A fair run violating `l`, as a lasso, if there is one (`none`: `l`
holds of the bounded model under the machine's fairness), counting
at-bound lassos too. `r` is the completed search of `m`. -/
def liveLasso [BEq σ] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) (l : Liveness σ) : Option (LassoTrace σ ι) :=
  m.liveLassoMode name r l false

/-- A fair run violating `l` whose cycle is not wholly in `atBound`
states, if there is one. -/
def liveLassoReal [BEq σ] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) (l : Liveness σ) : Option (LassoTrace σ ι) :=
  m.liveLassoMode name r l true

/-- Whether a lasso's cycle lies wholly in `atBound` states: the state
the cycle starts from (the last stem state) and every cycle state. For
an empty cycle (a stop) that is just the stop state, where the run
stutters. -/
def lassoAtBound (t : LassoTrace σ ι) : Bool :=
  match t.stem.getLast? with
  | none => false
  | some e => (e.state :: t.cycle.map (·.state)).all m.atBound

/-- The fairness assumed, for messages. -/
def fairText : String :=
  if m.fair.isEmpty && m.strong.isEmpty then
    "no fairness beyond the implicit weak fairness of the whole machine (a run stutters only at a stop, where no input is enabled)"
  else " and ".intercalate
    ((if m.fair.isEmpty then [] else ["weak fairness of " ++ ", ".intercalate (m.fair.map (·.name))]) ++
     (if m.strong.isEmpty then [] else ["strong fairness of " ++ ", ".intercalate (m.strong.map (·.name))]))

/-! ## Fair runs, and a certificate for a liveness pass

What "a property holds under the machine's fairness" means, precisely, and
a decidable check whose acceptance implies it (`live_sound`), so a pass is
no longer only the search's word.

A **run** of the bounded model is an infinite sequence of states with the
input taken at each position (`Run`): position `n` is an enabled step on an
input *from the list*, or, only where no input in the list is enabled, a
stutter (`none`: the machine has stopped and stays). A finite run ending in
a stop is the run that stutters from its last state on (`FiniteRun.toRun`).
A run is *fair* if it is weakly fair for every class of `fair` and strongly
fair for every class of `strong`. The property `Holds` is `◇goal` from the
initial state (`trigger := none`) or `□(trigger → ◇goal)`.

The certificate (`LiveCert`) ranks the `¬goal` states reachable from a
trigger state inside `¬goal`. Each gets a vector of Nats (a path in a tree
of strongly connected components, `LiveGraph.decompose`) and each tree node
a kind. Its check, per ranked state `s` with vector `v`:
* `s` is not a stop, `v` is not empty and no longer than `strong.length + 1`;
* every proper non-empty prefix of `v` is a strong node (`sf`);
* the node `v` itself is `trivial`, or `wf c` with class `c` enabled at `s`,
  or `sf c` with class `c` enabled at `s`;
* for each enabled input `i` leading to `s'` outside `goal`: `s'` is ranked
  with vector `v'`, at the level where `v` and `v'` first differ `v'` is
  lower (a vector that is a prefix of the other differs nowhere), and for
  every non-empty prefix `p` common to `v` and `v'`: `p` is not `trivial`
  and `i` is not in the class `p` names.
And every reachable trigger state outside `goal` is ranked.
A fair run staying outside `goal` forever is then refuted by descending the
tree (`no_stay`): at each node either the run is at a cut-off state (the
node's own vector) infinitely often, which makes a strong class enabled
infinitely often yet never taken inside the node, or a weak class enabled
all along and never taken; or it eventually stays in one child. -/

/-- A run of the bounded model: the state and the input taken at each
position (`none`: a stutter at a stop). -/
structure Run (σ ι : Type) where
  st : Nat → σ
  inp : Nat → Option ι

/-- Position `n`'s transition: an enabled step on an input from the list,
or (`none`) a stutter, allowed only where no input in the list is enabled. -/
def StepAt (s : σ) (a : Option ι) (s' : σ) : Prop :=
  match a with
  | some i => i ∈ m.inputs ∧ m.step s i = some s'
  | none => (∀ i ∈ m.inputs, m.step s i = none) ∧ s' = s

/-- A run of `m`: from `init`, every position a step or a stop-stutter. -/
def IsRun (ρ : Run σ ι) : Prop :=
  ρ.st 0 = m.init ∧ ∀ n, m.StepAt (ρ.st n) (ρ.inp n) (ρ.st (n + 1))

/-- A run takes an input of the class at position `n`. -/
def Run.Taken (ρ : Run σ ι) (c : FairAction ι) (n : Nat) : Prop :=
  ∃ i, ρ.inp n = some i ∧ c.member i = true

/-- Weak fairness for `c`: enabled at every state from some point on
implies taken infinitely often. -/
def WeaklyFair (c : FairAction ι) (ρ : Run σ ι) : Prop :=
  (∃ N, ∀ n, N ≤ n → m.classEnabled c (ρ.st n) = true) → ∀ N, ∃ n, N ≤ n ∧ ρ.Taken c n

/-- Strong fairness for `c`: enabled infinitely often implies taken
infinitely often. -/
def StronglyFair (c : FairAction ι) (ρ : Run σ ι) : Prop :=
  (∀ N, ∃ n, N ≤ n ∧ m.classEnabled c (ρ.st n) = true) → ∀ N, ∃ n, N ≤ n ∧ ρ.Taken c n

/-- A fair run: weakly fair for every class of `fair`, strongly fair for
every class of `strong`. -/
def Fair (ρ : Run σ ι) : Prop :=
  (∀ c ∈ m.fair, m.WeaklyFair c ρ) ∧ (∀ c ∈ m.strong, m.StronglyFair c ρ)

/-- The trigger of `l` at position `n` in state `s`: for `◇goal` only the
initial position. -/
def Trig (l : Liveness σ) (n : Nat) (s : σ) : Prop :=
  match l.trigger with
  | none => n = 0
  | some f => f s = true

/-- The property on a run: after every trigger, a goal state follows
(possibly the trigger state itself). -/
def Holds (l : Liveness σ) (ρ : Run σ ι) : Prop :=
  ∀ k, Trig l k (ρ.st k) → ∃ j, k ≤ j ∧ l.goal (ρ.st j) = true

/-- A finite run: `len` steps on inputs from the list, ending in a state
where no input in the list is enabled. -/
structure FiniteRun (σ ι : Type) where
  len : Nat
  st : Nat → σ
  inp : Nat → ι

/-- A finite run of `m`. -/
def FiniteRun.Valid (f : FiniteRun σ ι) : Prop :=
  f.st 0 = m.init ∧
  (∀ k, k < f.len → f.inp k ∈ m.inputs ∧ m.step (f.st k) (f.inp k) = some (f.st (k + 1))) ∧
  ∀ i ∈ m.inputs, m.step (f.st f.len) i = none

/-- The infinite run a finite run stands for: it stutters at its stop. -/
def FiniteRun.toRun (f : FiniteRun σ ι) : Run σ ι :=
  ⟨fun k => f.st (min k f.len), fun k => if k < f.len then some (f.inp k) else none⟩

theorem FiniteRun.toRun_isRun {f : FiniteRun σ ι} (h : f.Valid m) : m.IsRun f.toRun := by
  obtain ⟨h0, hs, hend⟩ := h
  refine ⟨by simpa [FiniteRun.toRun] using h0, fun n => ?_⟩
  by_cases hn : n < f.len
  · have h1 : min n f.len = n := by omega
    have h2 : min (n + 1) f.len = n + 1 := by omega
    simp only [StepAt, FiniteRun.toRun, h1, h2, hn, ↓reduceIte]
    exact hs n hn
  · have h1 : min n f.len = f.len := by omega
    have h2 : min (n + 1) f.len = f.len := by omega
    simp only [StepAt, FiniteRun.toRun, h1, h2, hn, ↓reduceIte]
    exact ⟨hend, by first | rfl | trivial⟩

/-- Every state of a run is reachable. -/
theorem IsRun.reachable {ρ : Run σ ι} (h : m.IsRun ρ) : ∀ n, m.Reachable (ρ.st n) := by
  intro n
  induction n with
  | zero => rw [h.1]; exact Reachable.init
  | succ n ih =>
    have hs := h.2 n
    cases ha : ρ.inp n with
    | none => rw [ha] at hs; simp only [StepAt] at hs; rw [hs.2]; exact ih
    | some i => rw [ha] at hs; simp only [StepAt] at hs; exact Reachable.step ih hs.1 hs.2

/-- The first index at which two rank vectors part, and which one is lower:
a vector that is a prefix of the other differs nowhere. -/
def divOk : List Nat → List Nat → Bool
  | a :: as, b :: bs => if a == b then divOk as bs else decide (b < a)
  | _, _ => true

theorem divOk_append (p l l' : List Nat) : divOk (p ++ l) (p ++ l') = divOk l l' := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [divOk, ih]

/-- A non-empty prefix of `v` is `v.take (j + 1)` for some `j < v.length`. -/
theorem prefix_take {p v : List Nat} (hp : p ≠ []) (h : p <+: v) :
    ∃ j, j < v.length ∧ p = v.take (j + 1) := by
  refine ⟨p.length - 1, ?_, ?_⟩
  · have := h.length_le
    have : 0 < p.length := List.length_pos_iff.mpr hp
    omega
  · have hl : 0 < p.length := List.length_pos_iff.mpr hp
    have : p.length - 1 + 1 = p.length := by omega
    rw [this]
    exact List.prefix_iff_eq_take.mp h

/-- State obligations of the certificate check (see the section doc). -/
def certStateOk (kd : List Nat → Option CertKind) (s : σ) (v : List Nat) : Bool :=
  !v.isEmpty && decide (v.length ≤ m.strong.length + 1) &&
  m.inputs.any (fun i => (m.step s i).isSome) &&
  (List.range (v.length - 1)).all (fun j => match kd (v.take (j + 1)) with
    | some (.sf _) => true
    | _ => false) &&
  (match kd v with
   | some .trivial => true
   | some (.wf c) => (m.fair[c]?).any (m.classEnabled · s)
   | some (.sf c) => (m.strong[c]?).any (m.classEnabled · s)
   | none => false)

/-- Edge obligations: `v'` is lower where `v` and `v'` part, and on every
tree node common to both, the node is not `trivial` and the input is not
in its class. -/
def certEdgeOk (kd : List Nat → Option CertKind) (i : ι) (v v' : List Nat) : Bool :=
  divOk v v' && (List.range v.length).all fun j =>
    let p := v.take (j + 1)
    !p.isPrefixOf v' || (match kd p with
      | some .trivial => false
      | some (.wf c) => (m.fair[c]?).any (fun f => !f.member i)
      | some (.sf c) => (m.strong[c]?).any (fun f => !f.member i)
      | none => false)

/-- Every enabled step of `s` (rank `v`) either reaches `goal` or a ranked
state, by an edge `certEdgeOk` accepts. -/
def certEdgesOk (rk : σ → Option (List Nat)) (kd : List Nat → Option CertKind)
    (l : Liveness σ) (s : σ) (v : List Nat) : Bool :=
  m.inputs.all fun i => match m.step s i with
    | none => true
    | some s' => l.goal s' || (match rk s' with
      | none => false
      | some v' => m.certEdgeOk kd i v v')

/-- Every reachable trigger state outside `goal` is ranked. -/
def certTrigOk (rk : σ → Option (List Nat)) (l : Liveness σ) (visited : List σ) : Bool :=
  match l.trigger with
  | none => l.goal m.init || (rk m.init).isSome
  | some f => visited.all fun s => !f s || l.goal s || (rk s).isSome

/-- The certificate check, with the rank and the node kind as lookups. `ws`
lists the ranked states (soundness needs `rk s` to be `none` outside it). -/
def checkLiveCertWith (rk : σ → Option (List Nat)) (kd : List Nat → Option CertKind)
    (ws visited : List σ) (l : Liveness σ) : Bool :=
  ws.all (fun s => match rk s with
    | none => false
    | some v => m.certStateOk kd s v && m.certEdgesOk rk kd l s v) &&
  m.certTrigOk rk l visited

theorem certStateOk_spec {kd : List Nat → Option CertKind} {s : σ} {v : List Nat}
    (h : m.certStateOk kd s v = true) :
    v ≠ [] ∧ v.length ≤ m.strong.length + 1 ∧ (∃ i ∈ m.inputs, (m.step s i).isSome = true) ∧
    (∀ p, p ≠ [] → p <+: v → p ≠ v → ∃ c, kd p = some (.sf c)) ∧
    (kd v = some .trivial ∨
     (∃ c f, kd v = some (.wf c) ∧ m.fair[c]? = some f ∧ m.classEnabled f s = true) ∨
     (∃ c f, kd v = some (.sf c) ∧ m.strong[c]? = some f ∧ m.classEnabled f s = true)) := by
  unfold certStateOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨?_, by simpa using h2, ?_, ?_, ?_⟩
  · intro hv; subst hv; simp at h1
  · obtain ⟨i, hi, hs⟩ := List.any_eq_true.mp h3
    exact ⟨i, hi, hs⟩
  · intro p hp hpre hne
    obtain ⟨j, hj, hpj⟩ := prefix_take hp hpre
    have hlen : p.length < v.length := by
      have := hpre.length_le
      rcases Nat.lt_or_ge p.length v.length with h | h
      · exact h
      · exact absurd (hpre.eq_of_length (by omega)) hne
    have hjl : j < v.length - 1 := by
      have : p.length = j + 1 := by
        rw [hpj]; simp only [List.length_take]; omega
      omega
    have := List.all_eq_true.mp h4 j (List.mem_range.mpr hjl)
    rw [← hpj] at this
    cases hk : kd p with
    | none => rw [hk] at this; simp at this
    | some k =>
      cases k with
      | sf c => exact ⟨c, rfl⟩
      | trivial => rw [hk] at this; simp at this
      | wf c => rw [hk] at this; simp at this
  · cases hk : kd v with
    | none => simp [hk] at h5
    | some k =>
      cases k with
      | trivial => exact Or.inl rfl
      | wf c =>
        cases hf : m.fair[c]? with
        | none => simp [hk, hf] at h5
        | some f =>
          simp [hk, hf] at h5
          exact Or.inr (Or.inl ⟨c, f, rfl, hf, h5⟩)
      | sf c =>
        cases hf : m.strong[c]? with
        | none => simp [hk, hf] at h5
        | some f =>
          simp [hk, hf] at h5
          exact Or.inr (Or.inr ⟨c, f, rfl, hf, h5⟩)

theorem certEdgeOk_spec {kd : List Nat → Option CertKind} {i : ι} {v v' : List Nat}
    (h : m.certEdgeOk kd i v v' = true) :
    divOk v v' = true ∧ ∀ p, p ≠ [] → p <+: v → p <+: v' →
      (kd p ≠ some .trivial) ∧
      (∀ c f, kd p = some (.wf c) → m.fair[c]? = some f → f.member i = false) ∧
      (∀ c f, kd p = some (.sf c) → m.strong[c]? = some f → f.member i = false) := by
  unfold certEdgeOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hd, hall⟩ := h
  refine ⟨hd, fun p hp hpv hpv' => ?_⟩
  obtain ⟨j, hj, hpj⟩ := prefix_take hp hpv
  have := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
  simp only [← hpj] at this
  have hpre : p.isPrefixOf v' = true := List.isPrefixOf_iff_prefix.mpr hpv'
  rw [hpre] at this
  simp only [Bool.not_true, Bool.false_or] at this
  refine ⟨?_, ?_, ?_⟩
  · intro hk; simp [hk] at this
  · intro c f hk hf; simpa [hk, hf] using this
  · intro c f hk hf; simpa [hk, hf] using this

/-- Induction from `k` upward. -/
theorem nat_le_ind {k : Nat} {P : Nat → Prop} (base : P k)
    (step : ∀ n, k ≤ n → P n → P (n + 1)) : ∀ n, k ≤ n → P n := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact base
  | succ d ih => exact step _ (Nat.le_add_right _ _) (ih (Nat.le_add_right _ _))

/-- A nonincreasing sequence of Nats is eventually constant. -/
theorem eventually_const (x : Nat → Nat) (M : Nat) (h : ∀ n, M ≤ n → x (n + 1) ≤ x n) :
    ∃ N, M ≤ N ∧ ∀ n, N ≤ n → x n = x N := by
  have hle : ∀ N n, M ≤ N → N ≤ n → x n ≤ x N := by
    intro N n hN hn
    exact nat_le_ind (P := fun n => x n ≤ x N) (Nat.le_refl _)
      (fun n hn ih => Nat.le_trans (h n (Nat.le_trans hN hn)) ih) n hn
  have key : ∀ r N, M ≤ N → x N = r → ∃ N', M ≤ N' ∧ ∀ n, N' ≤ n → x n = x N' := by
    intro r
    induction r using Nat.strongRecOn with
    | _ r ih =>
      intro N hN hr
      by_cases hc : ∀ n, N ≤ n → x n = x N
      · exact ⟨N, hN, hc⟩
      · have : ∃ n, N ≤ n ∧ x n ≠ x N := by
          refine Classical.byContradiction fun hh => ?_
          exact hc fun n hn => by
            refine Classical.byContradiction fun h' => ?_
            exact hh ⟨n, hn, h'⟩
        obtain ⟨n, hn, hne⟩ := this
        have := hle N n hN hn
        exact ih (x n) (by omega) n (by omega) rfl
  exact key _ M (Nat.le_refl _) rfl

/-- The heart of the certificate: no fair run stays forever on ranked
states. `V n` is the rank vector at position `n` (for `n ≥ k`), the
hypotheses are what `certStateOk` and `certEdgeOk` give along the run. -/
theorem no_stay {ρ : Run σ ι} (hfair : m.Fair ρ) {kd : List Nat → Option CertKind}
    (V : Nat → List Nat) (k : Nat)
    (hne : ∀ n, k ≤ n → V n ≠ [])
    (hlen : ∀ n, k ≤ n → (V n).length ≤ m.strong.length + 1)
    (hprop : ∀ n, k ≤ n → ∀ p, p ≠ [] → p <+: V n → p ≠ V n → ∃ c, kd p = some (.sf c))
    (hleaf : ∀ n, k ≤ n → kd (V n) = some .trivial ∨
      (∃ c f, kd (V n) = some (.wf c) ∧ m.fair[c]? = some f ∧ m.classEnabled f (ρ.st n) = true) ∨
      (∃ c f, kd (V n) = some (.sf c) ∧ m.strong[c]? = some f ∧ m.classEnabled f (ρ.st n) = true))
    (hstep : ∀ n, k ≤ n → ∃ i, ρ.inp n = some i ∧ divOk (V n) (V (n + 1)) = true ∧
      ∀ p, p ≠ [] → p <+: V n → p <+: V (n + 1) →
        (kd p ≠ some .trivial) ∧
        (∀ c f, kd p = some (.wf c) → m.fair[c]? = some f → f.member i = false) ∧
        (∀ c f, kd p = some (.sf c) → m.strong[c]? = some f → f.member i = false)) :
    False := by
  have key : ∀ i : Nat, ∃ p N, p.length = i ∧ k ≤ N ∧ ∀ n, N ≤ n → p <+: V n := by
    intro i
    induction i with
    | zero => exact ⟨[], k, rfl, (Nat.le_refl _), fun n _ => List.nil_prefix⟩
    | succ i ih =>
      obtain ⟨p, N, hp, hN, hpre⟩ := ih
      by_cases hA : ∃ M, N ≤ M ∧ ∀ n, M ≤ n → V n ≠ p
      · obtain ⟨M, hM, hMne⟩ := hA
        have hdec : ∀ n, M ≤ n → ∃ x rest, V n = p ++ x :: rest := by
          intro n hn
          obtain ⟨t, ht⟩ := hpre n (by omega)
          cases t with
          | nil => exact absurd (by simpa using ht.symm) (hMne n hn)
          | cons x rest => exact ⟨x, rest, ht.symm⟩
        have hdec' : ∀ n, ∃ a : Nat × List Nat, M ≤ n → V n = p ++ a.1 :: a.2 := by
          intro n
          by_cases hn : M ≤ n
          · obtain ⟨x, r, h⟩ := hdec n hn
            exact ⟨(x, r), fun _ => h⟩
          · exact ⟨(0, []), fun h => absurd h hn⟩
        obtain ⟨fa, hfa⟩ := Classical.axiomOfChoice hdec'
        let x : Nat → Nat := fun n => (fa n).1
        let rest : Nat → List Nat := fun n => (fa n).2
        have hxr : ∀ n, M ≤ n → V n = p ++ x n :: rest n := fun n hn => hfa n hn
        have hmono : ∀ n, M ≤ n → x (n + 1) ≤ x n := by
          intro n hn
          obtain ⟨i0, _, hd, _⟩ := hstep n (by omega)
          rw [hxr n hn, hxr (n + 1) (by omega), divOk_append] at hd
          by_cases hxy : x n = x (n + 1)
          · omega
          · have : (x n == x (n + 1)) = false := by simpa using hxy
            simp [divOk, this] at hd
            omega
        obtain ⟨N', hN', hconst⟩ := eventually_const x M hmono
        refine ⟨p ++ [x N'], N', by simp [hp], by omega, fun n hn => ?_⟩
        refine ⟨rest n, ?_⟩
        rw [hxr n (by omega), hconst n hn]
        simp
      · exfalso
        have hB : ∀ M, N ≤ M → ∃ n, M ≤ n ∧ V n = p := by
          intro M hM
          refine Classical.byContradiction fun hc => ?_
          exact hA ⟨M, hM, fun n hn hv => hc ⟨n, hn, hv⟩⟩
        obtain ⟨n1, hn1, hV1⟩ := hB N (Nat.le_refl _)
        have hpne : p ≠ [] := fun h => hne n1 (by omega) (hV1.trans h)
        have hleaf1 := hleaf n1 (by omega)
        rw [hV1] at hleaf1
        have hself : ∀ n, N ≤ n → V n = p → p <+: V n := fun n _ hv => hv ▸ List.prefix_refl _
        rcases hleaf1 with ht | ⟨c, f, hk, hf, he⟩ | ⟨c, f, hk, hf, he⟩
        · obtain ⟨i0, _, _, hprops⟩ := hstep n1 (by omega)
          exact (hprops p hpne (hself n1 hn1 hV1) (hpre (n1 + 1) (by omega))).1 ht
        · -- a weak leaf: every position is at the node, the class enabled throughout
          have hall : ∀ n, N ≤ n → V n = p := by
            intro n hn
            refine Classical.byContradiction fun hne' => ?_
            obtain ⟨c', hc'⟩ := hprop n (by omega) p hpne (hpre n hn) (fun h => hne' h.symm)
            rw [hk] at hc'; cases hc'
          have hen : ∀ n, N ≤ n → m.classEnabled f (ρ.st n) = true := by
            intro n hn
            rcases hleaf n (by omega) with h1 | ⟨c', f', hk', hf', he'⟩ | ⟨c', f', hk', hf', he'⟩
            · rw [hall n hn, hk] at h1; cases h1
            · rw [hall n hn, hk] at hk'
              cases hk'
              rw [hf] at hf'; cases hf'; exact he'
            · rw [hall n hn, hk] at hk'; cases hk'
          obtain ⟨n, hn, i0, hinp, hmem⟩ :=
            hfair.1 f (List.mem_of_getElem? hf) ⟨N, hen⟩ N
          obtain ⟨i1, hi1, _, hprops⟩ := hstep n (by omega)
          have : i1 = i0 := by rw [hinp] at hi1; exact (Option.some.inj hi1).symm
          subst this
          have := (hprops p hpne (hall n hn ▸ List.prefix_refl _) (hpre (n + 1) (by omega))).2.1 c f hk hf
          rw [hmem] at this; cases this
        · -- a strong node: the class is enabled at the cut-off states, infinitely often
          have hinf : ∀ M, ∃ n, M ≤ n ∧ m.classEnabled f (ρ.st n) = true := by
            intro M
            obtain ⟨n, hn, hvn⟩ := hB (max M N) (by omega)
            refine ⟨n, by omega, ?_⟩
            rcases hleaf n (by omega) with h1 | ⟨c', f', hk', hf', he'⟩ | ⟨c', f', hk', hf', he'⟩
            · rw [hvn, hk] at h1; cases h1
            · rw [hvn, hk] at hk'; cases hk'
            · rw [hvn, hk] at hk'
              cases hk'
              rw [hf] at hf'; cases hf'; exact he'
          obtain ⟨n, hn, i0, hinp, hmem⟩ :=
            hfair.2 f (List.mem_of_getElem? hf) hinf N
          obtain ⟨i1, hi1, _, hprops⟩ := hstep n (by omega)
          have : i1 = i0 := by rw [hinp] at hi1; exact (Option.some.inj hi1).symm
          subst this
          have := (hprops p hpne (hpre n hn) (hpre (n + 1) (by omega))).2.2 c f hk hf
          rw [hmem] at this; cases this
  obtain ⟨p, N, hp, hN, hpre⟩ := key (m.strong.length + 2)
  have h1 := (hpre N (Nat.le_refl _)).length_le
  have h2 := hlen N hN
  omega

/-- Soundness of the certificate check. If `visited` passes the safety
certificate and the liveness certificate check (with rank lookup `rk`, node
kinds `kd`, ranked states `ws`) accepts, then every fair run of the bounded
model satisfies `l`: `◇goal` from `init`, or `□(trigger → ◇goal)`. -/
theorem live_sound [BEq σ] [LawfulBEq σ] {visited : List σ}
    (hv : m.checkCertificate visited = true) {rk : σ → Option (List Nat)}
    {kd : List Nat → Option CertKind} {ws : List σ} {l : Liveness σ}
    (hrk : ∀ s, (rk s).isSome = true → s ∈ ws)
    (h : m.checkLiveCertWith rk kd ws visited l = true) :
    ∀ ρ : Run σ ι, m.IsRun ρ → m.Fair ρ → Holds l ρ := by
  intro ρ hrun hfair k htrig
  refine Classical.byContradiction fun hno => ?_
  have hgoal : ∀ j, k ≤ j → l.goal (ρ.st j) = false := by
    intro j hj
    cases hg : l.goal (ρ.st j)
    · rfl
    · exact absurd ⟨j, hj, hg⟩ hno
  unfold checkLiveCertWith at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hws, htr⟩ := h
  have hmem : ∀ n, ρ.st n ∈ visited := fun n =>
    (m.checkCertificate_sound hv (IsRun.reachable m hrun n)).1
  -- the trigger state is ranked
  have hk0 : (rk (ρ.st k)).isSome = true := by
    unfold certTrigOk at htr
    unfold Trig at htrig
    cases hl : l.trigger with
    | none =>
      rw [hl] at htr htrig
      simp only at htrig htr
      subst htrig
      have hg := hgoal 0 (Nat.le_refl _)
      rw [hrun.1] at hg ⊢
      rw [hg] at htr
      simpa using htr
    | some f =>
      rw [hl] at htr htrig
      simp only at htrig
      have := List.all_eq_true.mp htr (ρ.st k) (hmem k)
      rw [hgoal k (Nat.le_refl _), htrig] at this
      simpa using this
  -- along the run, the ranks and the edges
  have hedge : ∀ n, k ≤ n → (rk (ρ.st n)).isSome = true →
      ∃ i, ρ.inp n = some i ∧ i ∈ m.inputs ∧ ∃ v v', rk (ρ.st n) = some v ∧
        rk (ρ.st (n + 1)) = some v' ∧ m.certStateOk kd (ρ.st n) v = true ∧
        m.certEdgeOk kd i v v' = true := by
    intro n hn hs
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hs
    have hw := List.all_eq_true.mp hws (ρ.st n) (hrk _ hs)
    rw [hv'] at hw
    simp only [Bool.and_eq_true] at hw
    obtain ⟨hst, hed⟩ := hw
    obtain ⟨_, _, ⟨i0, hi0, hi0s⟩, _, _⟩ := m.certStateOk_spec hst
    have hstp := hrun.2 n
    cases ha : ρ.inp n with
    | none =>
      rw [ha] at hstp
      simp only [StepAt] at hstp
      have := hstp.1 i0 hi0
      rw [this] at hi0s; simp at hi0s
    | some i =>
      rw [ha] at hstp
      simp only [StepAt] at hstp
      obtain ⟨hi, hst'⟩ := hstp
      have he := List.all_eq_true.mp hed i hi
      rw [hst'] at he
      simp only [Bool.or_eq_true] at he
      rcases he with hg | he
      · have := hgoal (n + 1) (by omega); rw [this] at hg; cases hg
      · cases hr' : rk (ρ.st (n + 1)) with
        | none => rw [hr'] at he; simp at he
        | some v' => rw [hr'] at he; exact ⟨i, rfl, hi, v, v', hv', rfl, hst, he⟩
  have hrank : ∀ n, k ≤ n → (rk (ρ.st n)).isSome = true := by
    intro n hn
    refine nat_le_ind (P := fun n => (rk (ρ.st n)).isSome = true) hk0 ?_ n hn
    intro n hn ih
    obtain ⟨_, _, _, v, v', _, hr', _, _⟩ := hedge n hn ih
    rw [hr']; rfl
  let V : Nat → List Nat := fun n => (rk (ρ.st n)).getD []
  have hV : ∀ n, k ≤ n → rk (ρ.st n) = some (V n) := by
    intro n hn
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp (hrank n hn)
    simp [V, hv']
  refine m.no_stay hfair (kd := kd) V k ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨i, _, _, v, v', h1, _, hs, _⟩ := hedge n hn (hrank n hn)
    have := hV n hn
    rw [h1] at this; cases this
    exact (m.certStateOk_spec hs).1
  · intro n hn
    obtain ⟨i, _, _, v, v', h1, _, hs, _⟩ := hedge n hn (hrank n hn)
    have := hV n hn
    rw [h1] at this; cases this
    exact (m.certStateOk_spec hs).2.1
  · intro n hn
    obtain ⟨i, _, _, v, v', h1, _, hs, _⟩ := hedge n hn (hrank n hn)
    have := hV n hn
    rw [h1] at this; cases this
    exact (m.certStateOk_spec hs).2.2.2.1
  · intro n hn
    obtain ⟨i, _, _, v, v', h1, _, hs, _⟩ := hedge n hn (hrank n hn)
    have := hV n hn
    rw [h1] at this; cases this
    exact (m.certStateOk_spec hs).2.2.2.2
  · intro n hn
    obtain ⟨i, hinp, _, v, v', h1, h2, _, he⟩ := hedge n hn (hrank n hn)
    have e1 := hV n hn
    have e2 := hV (n + 1) (by omega)
    rw [h1] at e1; rw [h2] at e2; cases e1; cases e2
    obtain ⟨hd, hp⟩ := m.certEdgeOk_spec he
    exact ⟨i, hinp, hd, hp⟩

/-! ### The certificate the search emits, and its theorems -/

/-- A list of pairs as a hash map, the first pair for a key winning (as
`List.find?` picks it). -/
def assocMap {κ β : Type} [BEq κ] [Hashable κ] : List (κ × β) → Std.HashMap κ β
  | [] => {}
  | (k, v) :: l => (assocMap l).insert k v

theorem getElem?_assocMap {κ β : Type} [BEq κ] [Hashable κ] [EquivBEq κ] [LawfulHashable κ]
    (l : List (κ × β)) (k : κ) :
    (assocMap l)[k]? = (l.find? (·.1 == k)).map (·.2) := by
  induction l with
  | nil => simp [assocMap]
  | cons a l ih =>
    obtain ⟨k', d⟩ := a
    by_cases h : (k' == k) = true
    · rw [assocMap, Std.HashMap.getElem?_insert]; simp [h]
    · rw [assocMap, Std.HashMap.getElem?_insert]; simp [h, ih]

/-- The rank of `s` in the certificate (a linear scan: the version the
theorems are about; `checkLiveCertFast` is the same with hash maps). -/
def LiveCert.rk [BEq σ] (c : LiveCert σ) (s : σ) : Option (List Nat) :=
  (c.rank.find? (·.1 == s)).map (·.2)

/-- The kind of tree node `p` in the certificate. -/
def LiveCert.kd {σ : Type} (c : LiveCert σ) (p : List Nat) : Option CertKind :=
  (c.kinds.find? (·.1 == p)).map (·.2)

/-- The liveness certificate check on a certificate for `l`, with the
visited set of the (safety-certified) search. -/
def checkLiveCert [BEq σ] (visited : List σ) (l : Liveness σ) (c : LiveCert σ) : Bool :=
  m.checkLiveCertWith c.rk c.kd (c.rank.map (·.1)) visited l

/-- `checkLiveCert` with the lookups in hash maps (no quadratic scans). -/
def checkLiveCertFast [BEq σ] [Hashable σ] (visited : List σ) (l : Liveness σ)
    (c : LiveCert σ) : Bool :=
  let rm := assocMap c.rank
  let km := assocMap c.kinds
  m.checkLiveCertWith (fun s => rm[s]?) (fun p => km[p]?) (c.rank.map (·.1)) visited l

theorem checkLiveCertFast_eq [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ]
    (visited : List σ) (l : Liveness σ) (c : LiveCert σ) :
    m.checkLiveCertFast visited l c = m.checkLiveCert visited l c := by
  have h1 : (fun s => (assocMap c.rank)[s]?) = c.rk := by
    funext s; simp [LiveCert.rk, getElem?_assocMap]
  have h2 : (fun p => (assocMap c.kinds)[p]?) = c.kd := by
    funext p; simp [LiveCert.kd, getElem?_assocMap]
  simp only [checkLiveCertFast, checkLiveCert, h1, h2]

theorem LiveCert.rk_mem [BEq σ] [LawfulBEq σ] (c : LiveCert σ) (s : σ)
    (h : (c.rk s).isSome = true) : s ∈ c.rank.map (·.1) := by
  unfold LiveCert.rk at h
  cases hf : c.rank.find? (·.1 == s) with
  | none => rw [hf] at h; simp at h
  | some e =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    have : e.1 = s := by simpa using h2
    exact List.mem_map.mpr ⟨e, h1, this⟩

/-- A certificate for `l` from the search `r`: the `¬goal` states reachable
inside `¬goal` from a trigger state, each with the rank vector of the
decomposition, and the kinds of the tree nodes they use. It is only a
claim: `checkLiveCert` decides whether it is one (the search is not
proved), and a property with a fair lasso gets a certificate that fails. -/
def liveCert [BEq σ] [Hashable σ] (r : Result σ ι) (l : Liveness σ) : LiveCert σ := Id.run do
  have : Inhabited σ := ⟨m.init⟩
  let states := r.visitedList.toArray
  let g := m.liveGraph r
  let n := g.n
  let region : Array Bool := states.map fun s => !l.goal s
  let d := g.decompose region
  let mut inW : Array Bool := Array.replicate n false
  let mut queue : Array Nat := #[]
  for k in [0:n] do
    if region[k]! && (match l.trigger with | none => k == 0 | some f => f states[k]!) then
      inW := inW.set! k true
      queue := queue.push k
  let mut qi := 0
  while qi < queue.size do
    let v := queue[qi]!
    qi := qi + 1
    for (w, _) in g.adj[v]! do
      if region[w]! && !inW[w]! then
        inW := inW.set! w true
        queue := queue.push w
  let mut rank : Array (σ × List Nat) := #[]
  let mut needed : Std.HashSet (List Nat) := {}
  for k in [0:n] do
    if inW[k]! then
      let v := d.vec[k]!
      rank := rank.push (states[k]!, v)
      for j in [1:v.length + 1] do needed := needed.insert (v.take j)
  return { rank := rank.toList, kinds := d.kinds.toList.filter fun (p, _) => needed.contains p }

/-- Every liveness property of `m` has a certificate (from the compiled
search) that passes the check, on top of the safety certificate. Discharge
it per machine with `native_decide`, which trusts the Lean compiler (see
the module doc). -/
def liveCertified [BEq σ] [Hashable σ] : Bool :=
  let r := m.bfs
  m.checkCertificateFast r.visitedList &&
    m.live.all fun l => m.checkLiveCertFast r.visitedList l (m.liveCert r l)

/-- Every fair run of the bounded model satisfies every liveness property
of the machine, from a discharged `liveCertified` (compiler-trusted, not
kernel-checked). The runs are `IsRun`: inputs from the list only; weakly
fair for `fair`, strongly fair for `strong`. -/
theorem live_of_certified [BEq σ] [LawfulBEq σ] [Hashable σ]
    (h : m.liveCertified = true) :
    ∀ l ∈ m.live, ∀ ρ : Run σ ι, m.IsRun ρ → m.Fair ρ → Holds l ρ := by
  unfold liveCertified at h
  simp only [Bool.and_eq_true, List.all_eq_true, checkCertificateFast_eq, checkLiveCertFast_eq] at h
  intro l hl
  exact m.live_sound (visited := m.bfs.visitedList) h.1 (fun s hs => LiveCert.rk_mem _ s hs) (h.2 l hl)

/-- One ranked state's obligations in `checkLiveCertFast` (the body of
`checkLiveCertWith`'s first `all`), with the rank/kind lookups as maps. -/
def liveCertElemOk [BEq σ] [Hashable σ] (rm : Std.HashMap σ (List Nat))
    (km : Std.HashMap (List Nat) CertKind) (l : Liveness σ) (s : σ) : Bool :=
  match rm[s]? with
  | none => false
  | some v => m.certStateOk (fun p => km[p]?) s v &&
      m.certEdgesOk (fun s => rm[s]?) (fun p => km[p]?) l s v

/-- The chunked liveness-certificate check over explicit chunkings of the
ranked states and of `visited`. -/
def checkLiveCertFastChunked [BEq σ] [Hashable σ] (visited : List σ) (l : Liveness σ)
    (c : LiveCert σ) (cssWs cssVis : List (List σ)) : Bool :=
  let rm := assocMap c.rank
  let km := assocMap c.kinds
  cssWs.all (fun chunk => chunk.all (m.liveCertElemOk rm km l)) &&
  (match l.trigger with
   | none => m.certTrigOk (fun s => rm[s]?) l visited
   | some f => cssVis.all (fun chunk => chunk.all fun s => !f s || l.goal s || (rm[s]?).isSome))

theorem checkLiveCertFastChunked_eq [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ]
    (visited : List σ) (l : Liveness σ) (c : LiveCert σ)
    (cssWs cssVis : List (List σ))
    (hWs : cssWs.flatten = c.rank.map (·.1)) (hVis : cssVis.flatten = visited) :
    m.checkLiveCertFastChunked visited l c cssWs cssVis =
      m.checkLiveCertFast visited l c := by
  have htrig : (match l.trigger with
        | none => m.certTrigOk (fun s => (assocMap c.rank)[s]?) l visited
        | some f => cssVis.all (fun chunk => chunk.all fun s =>
            !f s || l.goal s || ((assocMap c.rank)[s]?).isSome)) =
      m.certTrigOk (fun s => (assocMap c.rank)[s]?) l visited := by
    cases hl : l.trigger with
    | none => simp [certTrigOk, hl]
    | some f =>
      simp only [certTrigOk, hl]
      rw [← par_all_flatten, hVis]
  show (cssWs.all (fun chunk => chunk.all
        (m.liveCertElemOk (assocMap c.rank) (assocMap c.kinds) l)) &&
      (match l.trigger with
       | none => m.certTrigOk (fun s => (assocMap c.rank)[s]?) l visited
       | some f => cssVis.all (fun chunk => chunk.all fun s =>
           !f s || l.goal s || ((assocMap c.rank)[s]?).isSome))) =
    ((c.rank.map (·.1)).all (m.liveCertElemOk (assocMap c.rank) (assocMap c.kinds) l) &&
      m.certTrigOk (fun s => (assocMap c.rank)[s]?) l visited)
  rw [← par_all_flatten, hWs, htrig]

/-- `checkLiveCertFast` over parallel chunks (shared rank/kind maps, built
once and read by every worker). -/
def checkLiveCertFastPar [BEq σ] [Hashable σ] (visited : List σ) (l : Liveness σ)
    (c : LiveCert σ) : Bool :=
  if parWorkers ≤ 1 then m.checkLiveCertFast visited l c
  else
    let rm := assocMap c.rank
    let km := assocMap c.kinds
    parAllTasks (m.liveCertElemOk rm km l) (parChunksFor (c.rank.map (·.1))) &&
    (match l.trigger with
     | none => m.certTrigOk (fun s => rm[s]?) l visited
     | some f => parAllTasks (fun s => !f s || l.goal s || (rm[s]?).isSome)
         (parChunksFor visited))

/-- The verdict on a machine's liveness properties: every property
holds, the first failure text, or lines in which some property is
`INCONCLUSIVE (bound)` (and none really fails). -/
inductive LiveResult where
  | holds (text : String)
  | failed (text : String) (prop : String := "") (kind : String := "liveness")
  | inconclusive (text : String)

/-- The rule for a `vacuousAllowed` reason: at least 3 whitespace-separated
words and 12 characters once trimmed (a "." or "ok" is not a reason). -/
def vacuousReasonMinWords : Nat := 3
def vacuousReasonMinChars : Nat := 12
def vacuousReasonOk (reason : String) : Bool :=
  let t := reason.trimAscii.toString
  t.length ≥ vacuousReasonMinChars &&
    ((t.splitOn " ").filter (fun w => !w.trimAscii.isEmpty)).length ≥ vacuousReasonMinWords

/-- Check every liveness property. Per property, first search for a
fair lasso that is not wholly at the bound (`liveLassoReal`): one
exists iff the property really fails, so an at-bound lasso found
first can never hide it. Only if there is none, search for any fair
lasso: if that one lies wholly in `atBound` states the property is
inconclusive (reported with its lasso, and checking continues with the
next property, so a later real failure still fails — the failure text
is then preceded by the earlier inconclusive reports, so neither is
lost), otherwise it holds. A counterexample is re-checked by
`checkLasso` before it is reported. -/
def checkLive [BEq σ] [BEq ι] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (name : String) (r : Result σ ι) : LiveResult := Id.run do
  let bounded := "bounded model: inputs from the machine's list only"
  let mut out := ""
  let mut incOut := ""
  let mut sawInconclusive := false
  for l in m.live do
    let kind := if l.trigger.isNone then "eventually" else "leads-to"
    -- Vacuous trigger: a leads-to property whose trigger holds in no
    -- visited (reachable, bounded-model) state says nothing, so it
    -- fails rather than passing silently. The only escape is the
    -- explicit per-property entry in `vacuousAllowed` (see `Machine`).
    match l.trigger with
    | some trig =>
      if !r.visitedList.any trig then
        match (m.vacuousAllowed.find? (·.1 == l.name)).map (·.2) with
        | some reason =>
          if !vacuousReasonOk reason then
            return .failed (incOut ++ s!"{name}: FAIL liveness \"{l.name}\" ({kind}) under {m.fairText}: " ++
              s!"trigger never reached: vacuous (no visited state satisfies the trigger), so the property says nothing ({bounded}); the `vacuousAllowed` entry for it has no real reason (want at least {vacuousReasonMinWords} words and {vacuousReasonMinChars} characters saying why): give one in the Lean\n") l.name "vacuous"
          out := out ++ s!"{name}: liveness \"{l.name}\" ({kind}) holds vacuously under {m.fairText}: " ++
            s!"trigger never reached in any visited state, allowed by `vacuousAllowed` with reason: {reason} ({bounded})\n"
          continue
        | none =>
          return .failed (incOut ++ s!"{name}: FAIL liveness \"{l.name}\" ({kind}) under {m.fairText}: " ++
            s!"trigger never reached: vacuous (no visited state satisfies the trigger), so the property says nothing ({bounded}); add a `vacuousAllowed` entry with a reason in the Lean if this is intended\n") l.name "vacuous"
    | none => pure ()
    match m.liveLassoReal name r l with
    | some t =>
      if !m.checkLasso l t then
        return .failed s!"{name}: internal error: the liveness counterexample for \"{l.name}\" fails its own check\n" l.name "internal"
      if m.lassoAtBound t then
        return .failed s!"{name}: internal error: the real liveness counterexample for \"{l.name}\" lies wholly at the bound\n" l.name "internal"
      let tail := if t.cycle.isEmpty then "then the machine stops (no input is enabled)"
        else s!"then a cycle of {t.cycle.length} input(s) forever"
      return .failed (incOut ++ s!"{name}: FAIL liveness \"{l.name}\" ({kind}) under {m.fairText}: a stem of " ++
        s!"{t.stem.length - 1} input(s), {tail} ({bounded})\n" ++
        s!"lasso counterexample: {encodeJson t}\n") l.name "liveness"
    | none =>
      match m.liveLasso name r l with
      | some t =>
        if !m.checkLasso l t then
          return .failed s!"{name}: internal error: the liveness counterexample for \"{l.name}\" fails its own check\n" l.name "internal"
        if !m.lassoAtBound t then
          return .failed s!"{name}: internal error: a liveness counterexample for \"{l.name}\" is neither wholly at the bound nor found by the real search\n" l.name "internal"
        sawInconclusive := true
        let incText := s!"{name}: INCONCLUSIVE (bound) liveness \"{l.name}\" ({kind}) under {m.fairText}: " ++
          s!"every fair lasso found lies wholly in atBound states, so the bounded model does not decide it ({bounded})\n" ++
          s!"lasso counterexample: {encodeJson t}\n"
        incOut := incOut ++ incText
        out := out ++ incText
      | none =>
        let cert := m.liveCert r l
        if !m.checkLiveCertFastPar r.visitedList l cert then
          return .failed s!"{name}: internal error: the liveness certificate for \"{l.name}\" fails its own check\n" l.name "internal"
        out := out ++ s!"{name}: liveness \"{l.name}\" ({kind}) holds under {m.fairText} ({bounded}; " ++
          s!"certificate re-checked: {cert.rank.length} states ranked, search not proved — " ++
          "discharge it with `native_decide` (`liveCertified`) for a compiler-trusted theorem)\n"
  return if sawInconclusive then .inconclusive out else .holds out

/-! ## One check, as `leanto check` runs it -/

/-- The outcome of checking one machine: success (or inconclusive at
the bound, see `inconclusive`), the states and transitions counted and
whether the certificates were re-checked; or a failure whose `text`
carries the counterexample (or stuck-state) trace. -/
structure Outcome where
  ok : Bool
  /-- What failed, for `@[leanto_mutant]`: `"invariant"`, `"liveness"`,
  `"vacuous"` (a liveness trigger never reached), `"stuck"` (no settled
  state reachable), `"audit"`, `"refused"` or `"internal"`; `""` on a pass.
  `failureProp` is the name of the property that failed (the invariant or
  liveness name, or `"stuck"`). -/
  failureKind : String := ""
  failureProp : String := ""
  /-- How symmetry was treated, for the summary: `""` (none) or a short
  phrase such as `audited` (the runtime audit ran; the soundness theorem
  is the machine author's `IsSymmetry`/`certifiedBy` proof, if any). -/
  symmetry : String := ""
  /-- A liveness lasso lay wholly in `atBound` states: not a pass and
  not a bug. `leanto check` exits 3 for it (2 is already its usage-error
  code). -/
  inconclusive : Bool := false
  states : Nat := 0
  transitions : Nat := 0
  /-- Liveness properties that passed only by a `vacuousAllowed` entry
  (their trigger was never reached), for the verdict line. -/
  vacuousAllowed : List String := []
  text : String

/-! ## Parallel search and certificate re-checks

The sequential definitions above (`bfs`, `checkCertificateFast`,
`checkSettleCertificateFast`, `checkLiveCertFast`) are the ones the
soundness theorems are stated about, and stay untouched. Below are the
chunked versions `leanto check` actually runs: the search is expanded one
frontier level at a time, workers computing each state's successors from
the level's read-only visited snapshot (shared, never copied), and the
merge walks chunks, states and inputs in the sequential order, so
discovery order, parents, counts and the first violation are the
sequential ones. The re-checks split the visited list into contiguous
chunks (`parChunksFor`), evaluate chunk-local predicates in parallel
over shared read-only hash sets/maps, and AND (or first-match) the chunk
verdicts in order; the `*Chunked_eq` theorems prove the chunked verdict
equals the sequential one. `LEANTO_THREADS≤1` (or a tiny input) runs the
sequential definitions themselves. -/

/-- One state's obligations in `checkCertificateFast`, against the visited
hash set: invariants hold, and every step lands in the set. -/
def certStateOkFast [BEq σ] [Hashable σ] (set : Std.HashSet σ) (s : σ) : Bool :=
  m.invariantsHold s && m.inputs.all fun i => (m.step s i).all (set.contains ·)

/-- The chunked certificate check over an explicit chunking of `visited`. -/
def checkCertificateFastChunked [BEq σ] [Hashable σ] (visited : List σ)
    (css : List (List σ)) : Bool :=
  let set := Std.HashSet.ofList visited
  set.contains m.init && css.all (fun c => c.all (m.certStateOkFast set))

theorem checkCertificateFastChunked_eq [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ]
    (visited : List σ) (css : List (List σ)) (hcss : css.flatten = visited) :
    m.checkCertificateFastChunked visited css = m.checkCertificateFast visited := by
  show ((Std.HashSet.ofList visited).contains m.init &&
      css.all (fun c => c.all fun s => m.invariantsHold s &&
        m.inputs.all fun i => (m.step s i).all (fun x => (Std.HashSet.ofList visited).contains x))) =
    ((Std.HashSet.ofList visited).contains m.init && visited.all m.invariantsHold &&
      visited.all fun s => m.inputs.all fun i =>
        (m.step s i).all (fun x => (Std.HashSet.ofList visited).contains x))
  rw [← par_all_flatten, hcss, par_all_and, Bool.and_assoc]

/-- `checkCertificateFast` over parallel chunks (one shared visited hash
set, built once and read by every worker). -/
def checkCertificateFastPar [BEq σ] [Hashable σ] (visited : List σ) : Bool :=
  if parWorkers ≤ 1 then m.checkCertificateFast visited
  else
    let set := Std.HashSet.ofList visited
    set.contains m.init && parAllTasks (m.certStateOkFast set) (parChunksFor visited)

/-- The chunked settle-certificate check over an explicit chunking. -/
def checkSettleCertificateFastChunked [BEq σ] [Hashable σ] (_visited : List σ)
    (dist : List (σ × Nat)) (css : List (List σ)) : Bool :=
  css.all (fun c => c.all (m.settleStepOkFast (distMapOf dist)))

theorem checkSettleCertificateFastChunked_eq [BEq σ] [Hashable σ] [EquivBEq σ] [LawfulHashable σ]
    (visited : List σ) (dist : List (σ × Nat)) (css : List (List σ))
    (hcss : css.flatten = visited) :
    m.checkSettleCertificateFastChunked visited dist css =
      m.checkSettleCertificateFast visited dist := by
  unfold checkSettleCertificateFastChunked checkSettleCertificateFast
  rw [← par_all_flatten, hcss]

/-- `checkSettleCertificateFast` over parallel chunks (one shared distance
map, built once and read by every worker). -/
def checkSettleCertificateFastPar [BEq σ] [Hashable σ] (visited : List σ)
    (dist : List (σ × Nat)) : Bool :=
  if parWorkers ≤ 1 then m.checkSettleCertificateFast visited dist
  else parAllTasks (m.settleStepOkFast (distMapOf dist)) (parChunksFor visited)

/-- The settle ranking, computed level by level in parallel: settled
states at distance `0`, then rounds assigning each still-unranked state
one more than the smallest distance of a successor that is already
ranked (workers read the round's ranked map snapshot, shared). The set
of ranked states and the certificate's validity are the sequential
`settleDistances`'s (both rank exactly the states that can reach a
settled state, and every ranked state steps to a strictly smaller
distance); the distances are the shortest ones, where the sequential
pass order can assign larger ones. Only the map built from the result
is ever consumed, and it is validated by
`checkSettleCertificateFastPar` before use. -/
def settleDistancesPar [BEq σ] [Hashable σ] (visited : List σ) : List (σ × Nat) := Id.run do
  if parWorkers ≤ 1 then return m.settleDistances visited
  have : Inhabited σ := ⟨m.init⟩
  let mut ranked : Std.HashMap σ Nat := {}
  let mut dist : List (σ × Nat) := []
  for s in visited do
    if m.settled s then
      dist := (s, 0) :: dist
      ranked := ranked.insert s 0
  let mut unranked := visited.filter fun s => (ranked[s]?).isNone
  while !unranked.isEmpty do
    let snap := ranked
    let worker : List σ → List (σ × Option Nat) := fun chunk =>
      chunk.map fun s =>
        (s, m.inputs.foldl (fun acc i => match m.step s i with
          | none => acc
          | some s' =>
            match snap[s']? with
            | none => acc
            | some d => some ((acc.getD (d + 1)).min (d + 1))) none)
    let results := parMapTasks worker (parChunksFor unranked)
    let mut changed := false
    let mut nextUnranked : Array σ := #[]
    for chunkRes in results do
      for (s, best) in chunkRes do
        match best with
        | none => nextUnranked := nextUnranked.push s
        | some d =>
          ranked := ranked.insert s d
          dist := (s, d) :: dist
          changed := true
    unranked := nextUnranked.toList
    if !changed then break
  return dist

/-- Breadth-first search, expanded one frontier level at a time with the
level's states split into parallel chunks. Workers read the level's
visited snapshot (shared, never copied) and emit each state's successors
that are neither already visited nor seen earlier in the worker's chunk,
with the first failing invariant's name if the successor breaks one.
The merge then walks chunks, states and inputs in the sequential order
and inserts, parents and counts exactly as `bfs` does — including
stopping the transition count at (and including) the pair that first
discovers a bad state — so `visitedList`, `parent`, `transitions` and
`failure` are `bfs`'s, byte for byte. -/
def bfsPar [BEq σ] [Hashable σ] : Result σ ι := Id.run do
  if parWorkers ≤ 1 then return m.bfs
  have : Inhabited σ := ⟨m.init⟩
  let badName : σ → Option String := fun s' =>
    if m.invariantsHold s' then none
    else some ((m.invariants.find? (!·.holds s')).map (·.name) |>.getD "?")
  let mut visited : Std.HashSet σ := {}
  let mut order : Array σ := #[]
  let mut parent : Std.HashMap σ (σ × ι) := {}
  let mut transitions := 0
  let mut failure : Option (String × σ) := none
  visited := visited.insert m.init
  order := order.push m.init
  if !m.invariantsHold m.init then
    failure := some ((badName m.init).getD "?", m.init)
  let mut frontier : List σ := [m.init]
  while !frontier.isEmpty && failure.isNone do
    let snapshot := visited
    let worker : List σ → List (σ × List (Nat × ι × σ × Option String)) := fun chunk => Id.run do
      let mut seen : Std.HashSet σ := {}
      let mut out : List (σ × List (Nat × ι × σ × Option String)) := []
      for s in chunk do
        let mut cands : List (Nat × ι × σ × Option String) := []
        for (i, idx) in m.inputs.zipIdx do
          let some s' := m.step s i | continue
          if snapshot.contains s' || seen.contains s' then continue
          seen := seen.insert s'
          cands := (idx, i, s', badName s') :: cands
        out := (s, cands.reverse) :: out
      return out.reverse
    let results := parMapTasks worker (parChunksFor frontier)
    let mut nextArr : Array σ := #[]
    let mut offset := 0
    let mut stop := false
    for chunkRes in results do
      if stop then break
      for (s, cands) in chunkRes do
        if stop then break
        for (idx, i, s', bad) in cands do
          if visited.contains s' then continue
          visited := visited.insert s'
          order := order.push s'
          parent := parent.insert s' (s, i)
          nextArr := nextArr.push s'
          if let some invName := bad then
            transitions := transitions + (offset * m.inputs.length + idx + 1)
            failure := some (invName, s')
            stop := true
            break
        offset := offset + 1
    if failure.isNone then
      transitions := transitions + frontier.length * m.inputs.length
    frontier := nextArr.toList
  return { visited, visitedList := order.toList, transitions, failure, parent }


/-- Check `m` (named `name`): search, re-check the visited set's
certificate, then the no-stuck-states ranking. The re-checks use the
hash-set/hash-map versions (`checkCertificateFast`,
`checkSettleCertificateFast`), equal to the list versions under a lawful
hash, so they are not quadratic in the number of states. Bounded model:
the result is about runs on `inputs` only. -/
def checkPlain [BEq σ] [BEq ι] [Hashable σ] [EncodeJson σ] [EncodeJson ι] (name : String) : Outcome := Id.run do
  let r := m.bfsPar
  let bounded := "bounded model: inputs from the machine's list only"
  match r.failure with
  | some (inv, bad) =>
    let (inputs, _) := m.pathTo r bad
    return { ok := false, failureKind := "invariant", failureProp := inv,
             states := r.visitedList.length, transitions := r.transitions,
             text := s!"{name}: FAIL invariant \"{inv}\" after {inputs.length} input(s) ({bounded})\n" ++
               s!"shortest counterexample: {m.traceText name r bad}\n" }
  | none => pure ()
  if !m.checkCertificateFastPar r.visitedList then
    return { ok := false, states := r.visitedList.length, transitions := r.transitions,
             text := s!"{name}: internal error: the search's visited set fails its own certificate check\n" }
  let dist := m.settleDistancesPar r.visitedList
  let dmap := distMapOf dist
  match r.visitedList.find? (fun s => (dmap[s]?).isNone) with
  | some stuck =>
    let (inputs, _) := m.pathTo r stuck
    return { ok := false, failureKind := "stuck", failureProp := "stuck",
             states := r.visitedList.length, transitions := r.transitions,
             text := s!"{name}: FAIL no settled state is reachable from a reachable state, after {inputs.length} input(s) ({bounded})\n" ++
               s!"shortest trace to the stuck state: {m.traceText name r stuck}\n" }
  | none => pure ()
  if !m.checkSettleCertificateFastPar r.visitedList dist then
    return { ok := false, states := r.visitedList.length, transitions := r.transitions,
             text := s!"{name}: internal error: the ranking fails its own certificate check\n" }
  let okText := s!"{name}: OK: {r.visitedList.length} states, {r.transitions} transitions; " ++
             s!"every invariant holds and a settled state is reachable from every state ({bounded}; " ++
             "certificate re-checked, search not proved — discharge it with `native_decide` for a compiler-trusted theorem)\n"
  match m.checkLive name r with
  | .failed text prop kind =>
    return { ok := false, failureKind := kind, failureProp := prop,
             states := r.visitedList.length, transitions := r.transitions, text := text }
  | .inconclusive lines =>
    let incText := s!"{name}: INCONCLUSIVE (bound): {r.visitedList.length} states, {r.transitions} transitions; " ++
      s!"every invariant holds and a settled state is reachable from every state, but a liveness " ++
      s!"property is undecided at the bound ({bounded})\n"
    return { ok := false, inconclusive := true, states := r.visitedList.length,
             transitions := r.transitions, text := incText ++ lines }
  | .holds lines =>
    let allowed := m.live.filterMap fun l => match l.trigger with
      | some trig => if !r.visitedList.any trig && m.vacuousAllowed.any (·.1 == l.name) then some l.name else none
      | none => none
    return { ok := true, states := r.visitedList.length, transitions := r.transitions,
             vacuousAllowed := allowed, text := okText ++ lines }

/-! ## Checking a machine that declares a symmetry reduction -/

/-- Lift a path of canonical states `cs` (the quotient's shortest path,
`canon init` first) to a real run of `m` from `init`: at each step, an input
of the list whose real step lands in the next canonical state. Gives the
inputs and the real states (`init` first), or `none` if some step has no
such input (the declared symmetry is not one). -/
def liftPath [BEq σ] (c : σ → σ) (cs : List σ) : Option (List ι × List σ) := Id.run do
  match cs with
  | [] => return none
  | c0 :: rest =>
    if c m.init != c0 then return none
    let mut cur := m.init
    let mut ins : List ι := []
    let mut states : List σ := [m.init]
    for nxt in rest do
      let found := m.inputs.findSome? fun i => match m.step cur i with
        | some s' => if c s' == nxt then some (i, s') else none
        | none => none
      match found with
      | none => return none
      | some (i, s') => ins := i :: ins; states := s' :: states; cur := s'
    return some (ins.reverse, states.reverse)

/-- The real run `ins` from `init`, and the state it ends in. -/
def runInputs (ins : List ι) : Option σ :=
  ins.foldlM (fun s i => m.step s i) m.init

/-- The real counterexample to `target` (a canonical state of the quotient
search `r`), re-checked as a run of `m`: replayed from `init`, ending in a
state in `reached` terms of `ok`. `none` if the lift or the re-check fails. -/
def liftedTrace [BEq σ] [Hashable σ] (c : σ → σ) (q : Machine σ ι) (r : Result σ ι) (target : σ)
    (name : String) (ok : σ → Bool) : Option (Trace σ ι × σ) :=
  let (_, cs) := q.pathTo r target
  match m.liftPath c cs with
  | none => none
  | some (ins, states) =>
    match m.runInputs ins, states.getLast? with
    | some e, some l =>
      if e == l && ok e then
        some ({ machine := name,
                steps := states.zipIdx.map fun (s, k) =>
                  { state := s, input := if k == 0 then none else ins[k - 1]? } }, e)
      else none
    | _, _ => none

/-- Whether `t` is in the orbit of `s` under the maps of `symAudit` (the
group they generate, searched breadth-first; a bounded search, so an orbit
too large to enumerate counts as "not found"). -/
def inAuditOrbit [BEq σ] [Hashable σ] (s t : σ) : Bool := Id.run do
  if s == t || m.symAudit.any (fun a => a.state s == t) then return true
  let mut seen : Std.HashSet σ := (∅ : Std.HashSet σ).insert s
  let mut todo := [s]
  for _ in [0:100000] do
    match todo with
    | [] => return false
    | x :: rest =>
      todo := rest
      for a in m.symAudit do
        let y := a.state x
        if y == t then return true
        unless seen.contains y do
          seen := seen.insert y
          todo := y :: todo
  return false

/-- The symmetry audit's state-independent first steps: the inputs list is
closed under every audited map, and `canon` maps `init` into its own orbit
under the maps. The first violation, described. -/
def auditPrelude [BEq σ] [BEq ι] [Hashable σ] (c : σ → σ) : Option String := Id.run do
  -- membership by the input type's `==` (lawful: the gate demands `LawfulBEq ι`),
  -- never by a printed form: distinct inputs can print alike
  for a in m.symAudit do
    for mi in m.inputs.map a.input do
      if !m.inputs.contains mi then
        return some "the inputs list is not closed under a symmetry"
  if !m.inAuditOrbit m.init (c m.init) then
    return some "`canon` maps a state outside its orbit under the audited symmetries"
  return none

/-- The symmetry audit's obligations at one visited state `v` (its step
results and invariant/`settled`/`canon` verdicts computed once and reused
for every symmetry), exactly as the state-major loop of `auditSymmetry`
checks them: `canon` maps `v` and each of its step results into their own
orbits, and every audited map leaves `canon`, the invariants and
`settled` unchanged at `v` and commutes with the step there. The first
violation at `v`, described. -/
def auditStateViolation [BEq σ] [Hashable σ] (c : σ → σ)
    (mappedInputsOf : List (List ι)) (v : σ) : Option String := Id.run do
  let orbitMsg := "`canon` maps a state outside its orbit under the audited symmetries"
  let steps := m.inputs.map (m.step v)
  if !m.inAuditOrbit v (c v) then return some orbitMsg
  for res in steps do
    if let some w := res then
      if !m.inAuditOrbit w (c w) then return some orbitMsg
  let invV := m.invariantsHold v
  let settledV := m.settled v
  let canonV := c v
  for (a, mappedInputs) in m.symAudit.zip mappedInputsOf do
    let v' := a.state v
    if c v' != canonV then
      return some "`canon` is not unchanged by a symmetry on a visited state"
    if m.invariantsHold v' != invV then
      return some "an invariant tells a visited state from its symmetric image"
    if m.settled v' != settledV then
      return some "`settled` tells a visited state from its symmetric image"
    for (mi, res) in mappedInputs.zip steps do
      let lhs := m.step v' mi
      let rhs := res.map a.state
      if lhs != rhs then
        return some "the step does not commute with a symmetry on a visited state and input"
  return none

/-- Verify the declared symmetry on the visited (canonical) states, for each
map of `symAudit`: the inputs list is closed under it; and for every visited
state and input, the step commutes with it, invariants and `settled` agree,
and `canon` is unchanged. Also `canon` must map each state the search
touches (`init`, every visited state and every step result from one) into
that state's own orbit under the maps (`IsSymmetry.canon_rel`): `symAudit`
must therefore list the whole group, identity included. The first violation,
described. -/
def auditSymmetry [BEq σ] [BEq ι] [Hashable σ] (c : σ → σ) (visited : List σ) : Option String := Id.run do
  match m.auditPrelude c with
  | some why => return some why
  | none => pure ()
  let mappedInputsOf := m.symAudit.map (fun a => m.inputs.map a.input)
  return parFindMap (m.auditStateViolation c mappedInputsOf) visited

/-- The chunked symmetry audit over an explicit chunking of `visited`:
the first chunk (in order) whose per-state audit finds a violation
supplies it, exactly `auditSymmetry`'s first violation. -/
def auditSymmetryChunked [BEq σ] [BEq ι] [Hashable σ] (c : σ → σ)
    (_visited : List σ) (css : List (List σ)) : Option String :=
  match m.auditPrelude c with
  | some why => some why
  | none =>
    let mappedInputsOf := m.symAudit.map (fun a => m.inputs.map a.input)
    parFindMap (fun chunk => parFindMap (m.auditStateViolation c mappedInputsOf) chunk) css

theorem auditSymmetryChunked_eq [BEq σ] [BEq ι] [Hashable σ] (c : σ → σ)
    (visited : List σ) (css : List (List σ)) (hcss : css.flatten = visited) :
    m.auditSymmetryChunked c visited css = m.auditSymmetry c visited := by
  unfold auditSymmetryChunked auditSymmetry
  cases hpre : m.auditPrelude c with
  | some why => rfl
  | none =>
    simp [← hcss, par_findMap_flatten]

/-- `auditSymmetry` over parallel chunks of the visited states: each
worker audits its chunk sequentially (per state, as above) and the
chunk verdicts are merged in order, so the reported violation is
`auditSymmetry`'s. -/
def auditSymmetryPar [BEq σ] [BEq ι] [Hashable σ] (c : σ → σ) (visited : List σ) : Option String := Id.run do
  if parWorkers ≤ 1 then return m.auditSymmetry c visited
  match m.auditPrelude c with
  | some why => return some why
  | none => pure ()
  let mappedInputsOf := m.symAudit.map (fun a => m.inputs.map a.input)
  let results := parMapTasks
    (fun chunk => parFindMap (m.auditStateViolation c mappedInputsOf) chunk)
    (parChunksFor visited)
  return parFindMap (fun o => o) results

/-- `check` for a machine with a `canon`: the search, certificates and
ranking run on the quotient (`quotientBy`); counterexamples are lifted to
real runs of `m` and re-checked (`liftedTrace`); liveness is refused. -/
def checkReduced [BEq σ] [BEq ι] [Hashable σ] [EncodeJson σ] [EncodeJson ι] (c : σ → σ) (name : String) :
    Outcome := Id.run do
  let bounded := "bounded model: inputs from the machine's list only"
  let reduced := "symmetry-reduced search"
  if !m.live.isEmpty || !m.fair.isEmpty || !m.strong.isEmpty then
    return { ok := false, failureKind := "refused", symmetry := match m.provedSymmetry with | some p => s!"proved: {p}" | none => "audited", text :=
      s!"{name}: REFUSED: `fair`, `strong` and `live` are not supported with a symmetry reduction (`canon`): a lasso of the quotient is not " ++
      "a run of the machine, and fairness is not symmetric. Remove `canon` to check liveness.\n" }
  if m.symAudit.isEmpty && m.provedSymmetry.isNone then
    return { ok := false, failureKind := "refused", symmetry := "audited", text :=
      s!"{name}: REFUSED: `canon` without `symAudit`: nothing checks that `canon` maps each state into its own orbit " ++
      "(`Machine.IsSymmetry.canon_rel`), and a `canon` that does not makes the reduced search report a failing machine OK. " ++
      "List the whole symmetry group, identity included, in `symAudit`, or name a proved symmetry in `provedSymmetry`.\n" }
  let q := m.quotientBy c
  let r := q.bfsPar
  let n := r.visitedList.length
  let internal := fun (what : String) =>
    ({ ok := false, states := n, transitions := r.transitions,
       text := s!"{name}: internal error: {what}\n" } : Outcome)
  match r.failure with
  | some (inv, bad) =>
    match m.liftedTrace c q r bad name (fun s => !m.invariantsHold s) with
    | none =>
      match m.provedSymmetry with
      | some _ => return internal "the quotient's counterexample does not lift to a real run (the declared proved symmetry should make it lift)"
      | none =>
        match m.auditSymmetryPar c r.visitedList with
        | some why => return { ok := false, failureKind := "audit", symmetry := "audited", states := n, transitions := r.transitions,
                               text := s!"{name}: FAIL symmetry audit: {why} ({reduced}; the quotient's counterexample does not lift to a real run)\n" }
        | none => return internal "the quotient's counterexample does not lift to a real run (is `canon` a symmetry of the machine?)"
    | some (t, _) =>
      return { ok := false, failureKind := "invariant", failureProp := inv, symmetry := match m.provedSymmetry with | some p => s!"proved: {p}" | none => "audited", states := n, transitions := r.transitions,
               text := s!"{name}: FAIL invariant \"{inv}\" after {t.steps.length - 1} input(s) ({bounded}; {reduced}, " ++
                 "trace lifted to a run of the unreduced machine and re-checked)\n" ++
                 s!"shortest counterexample: {encodeJson t}\n" }
  | none => pure ()
  if !q.checkCertificateFastPar r.visitedList then
    return internal "the search's visited set fails its own certificate check"
  match m.provedSymmetry with
  | some _ => pure ()
  | none =>
    if let some why := m.auditSymmetryPar c r.visitedList then
      return { ok := false, failureKind := "audit", symmetry := "audited", states := n, transitions := r.transitions,
               text := s!"{name}: FAIL symmetry audit: {why} ({reduced})\n" }
  let dist := q.settleDistancesPar r.visitedList
  let dmap := distMapOf dist
  match r.visitedList.find? (fun s => (dmap[s]?).isNone) with
  | some stuck =>
    match m.liftedTrace c q r stuck name (fun _ => true) with
    | none => return internal "the quotient's stuck state does not lift to a real run (is `canon` a symmetry of the machine?)"
    | some (t, _) =>
      return { ok := false, failureKind := "stuck", failureProp := "stuck", symmetry := match m.provedSymmetry with | some p => s!"proved: {p}" | none => "audited", states := n, transitions := r.transitions,
               text := s!"{name}: FAIL no settled state is reachable from a reachable state, after {t.steps.length - 1} input(s) ({bounded}; {reduced}, " ++
                 "trace lifted to a run of the unreduced machine)\n" ++
                 s!"shortest trace to the stuck state: {encodeJson t}\n" }
  | none => pure ()
  if !q.checkSettleCertificateFastPar r.visitedList dist then
    return internal "the ranking fails its own certificate check"
  let (audited, soundness) := match m.provedSymmetry with
    | some p => (s!"; symmetry proved: {p}",
        "the reduction's soundness is `Machine.symmetric_certificate_sound_on_fast` for that proof " ++
        "(certificate + `IsSymmetryOn` => invariants of the unreduced machine)")
    | none => ("; symmetry audited on every visited state",
        "the reduction's soundness is `Machine.symmetric_certificate_sound`, " ++
        "assuming `canon` is a symmetry, see `Machine.IsSymmetry`")
  return { ok := true, symmetry := match m.provedSymmetry with | some p => s!"proved: {p}" | none => "audited", states := n, transitions := r.transitions,
           text := s!"{name}: OK: {n} states, {r.transitions} transitions; " ++
             s!"every invariant holds and a settled state is reachable from every state ({bounded}; " ++
             s!"{reduced}: states are canonical representatives of symmetric classes{audited}; " ++
             "certificate re-checked, search not proved; " ++ soundness ++ ")\n" }

/-- Check `m` (named `name`): with no `canon`, `checkPlain`; with one,
`checkReduced`. -/
def check [BEq σ] [BEq ι] [Hashable σ] [EncodeJson σ] [EncodeJson ι] (name : String)
    (proofChecked : Bool := false) : Outcome :=
  let names := m.vacuousAllowed.map (·.1)
  match names.find? (fun n => (names.filter (· == n)).length > 1) with
  | some dup =>
    { ok := false, failureKind := "refused",
      text := s!"{name}: REFUSED: `vacuousAllowed` lists \"{dup}\" more than once: one reason per property\n" }
  | none =>
  match m.canon with
  | none => m.checkPlain name
  | some c =>
    -- The runtime audit is skipped only for a proof the caller validated
    -- (`proofChecked`, set by the command line after `MachineGate`); a bare
    -- `provedSymmetry` name never skips it.
    let m' := if proofChecked then m else { m with provedSymmetry := none }
    m'.checkReduced c name

/-- A workflow started on `input`, as a machine: states are workflow
steps, inputs are the host's responses, a `done` step enables nothing.
Invariants and `settled` are the caller's to add. -/
def ofWorkflow {ι σ ρ π α : Type} (w : Workflow ι σ ρ π α) (input : ι) (responses : List π)
    (invariants : List (MachineInvariant (Step σ ρ α)) := [])
    (settled : Step σ ρ α → Bool := fun s => s matches .done _) :
    Machine (Step σ ρ α) π where
  init := w.start input
  step s r := match s with
    | .await st _ => some (w.resume st r)
    | .done _ => none
  inputs := responses
  invariants := invariants
  settled := settled

end Machine

/-! ## `@[leanto_machine]`: marking a machine for `leanto check` -/

/-- A machine with its types erased, for `leanto check`. -/
structure MachineEntry where
  /-- The tagged declaration. -/
  decl : String
  /-- Its docstring. -/
  description : String
  /-- Run the check (search + both certificate re-checks); the argument is
  whether the command line validated the machine's `provedSymmetry` proof
  (only then is the runtime audit skipped). -/
  run : Bool → Machine.Outcome
  /-- The machine's `provedSymmetry` name, if any: `leanto check`
  validates the named theorem (exactly `m.IsSymmetryOn Good canon`,
  standard axioms only) before running `run`, and refuses the machine
  if it does not validate. -/
  symmetryProof : Option String := none

namespace Machine

/-- Pack a machine for `leanto check`. -/
def pack [BEq σ] [BEq ι] [Hashable σ] [EncodeJson σ] [EncodeJson ι]
    (m : Machine σ ι) (decl description : String) : MachineEntry :=
  { decl, description, run := fun proofChecked => m.check decl proofChecked, symmetryProof := m.provedSymmetry }

end Machine

open Lean Elab Meta Term in
/-- The entry `@[leanto_machine]` defines for `decl`. -/
def Machine.entryName (decl : Name) : Name := decl.str "machineEntry"

open Lean in
/-- The evidence `@[leanto_machine]` records for the `LawfulBEq` instance of
the state (`false`) or input (`true`) type, at the declaration, for the very
`BEq` instance the entry captured: a definition whose type is
`LawfulBEq τ inst` (the trust gate audits exactly these; a machine declared
where an instance is `scoped` or local must be judged by what it captured,
not by what the checking environment finds). -/
def Machine.lawfulName (decl : Name) (input : Bool) : Name :=
  decl.str (if input then "machineLawfulInput" else "machineLawfulState")

namespace MachineAttr
open Lean Elab Meta Term

def mkEntry (decl : Name) : TermElabM (Expr × Array (Name × Expr × Expr)) := do
  let info ← getConstInfo decl
  let doc := ((← findDocString? (← getEnv) decl).getD "").trimAscii.toString
  let body ← forallTelescopeReducing info.type fun xs body => do
    unless xs.isEmpty && body.isAppOf ``Machine do
      throwError "@[leanto_machine]: {decl} must be a Leanto.Machine σ ι; its type is {info.type}"
    return body
  let σ := body.getArg! 0
  let ι := body.getArg! 1
  for (cls, what, ty) in [(``BEq, "BEq", σ), (``Hashable, "Hashable", σ),
      (``EncodeJson, "Leanto.EncodeJson", σ), (``EncodeJson, "Leanto.EncodeJson", ι)] do
    let ok ← try pure (← synthInstance? (← mkAppM cls #[ty])).isSome catch _ => pure false
    unless ok do
      throwError "@[leanto_machine]: {decl}: the type {ty} needs a {what} instance \
        (states: `deriving BEq, Hashable, Leanto.EncodeJson`; inputs: `deriving Leanto.EncodeJson`)"
  for (cls, ty) in [(``LawfulBEq, σ), (``LawfulBEq, ι)] do
    let ok ← try pure (← synthInstance? (← mkAppOptM cls #[some ty, none])).isSome catch _ => pure false
    unless ok do
      throwError "@[leanto_machine]: {decl}: the type {ty} needs a LawfulBEq instance for its BEq \
        (`deriving DecidableEq` gives one; so does `deriving instance LawfulBEq for ...`). \
        The checker's soundness theorems assume it: a BEq that tells states apart wrongly \
        can hide a failing state"
  -- the evidence for the BEq instances the entry captures (the ones its `check`
  -- elaborates below, in this same scope): LawfulBEq of that very instance
  let mut lawful : Array (Name × Expr × Expr) := #[]
  for (input, ty) in [(false, σ), (true, ι)] do
    let b? ← try synthInstance? (← mkAppM ``BEq #[ty]) catch _ => pure none
    if let some b := b? then
      let l? ← try synthInstance? (← mkAppOptM ``LawfulBEq #[some ty, some b]) catch _ => pure none
      if let some l := l? then
        lawful := lawful.push (Machine.lawfulName decl input, ← instantiateMVars (← inferType l), ← instantiateMVars l)
  let stx ← `(({ decl := $(quote decl.toString), description := $(quote doc),
                 run := fun proofChecked => Leanto.Machine.check $(mkCIdent decl) $(quote decl.toString) proofChecked,
                 symmetryProof := Leanto.Machine.provedSymmetry $(mkCIdent decl) } : Leanto.MachineEntry))
  let e ← elabTermEnsuringType stx (Lean.mkConst ``MachineEntry)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "@[leanto_machine]: could not elaborate the entry for {decl}"
  if lawful.any fun (_, t, v) => t.hasMVar || v.hasMVar then
    throwError "@[leanto_machine]: could not elaborate the LawfulBEq evidence for {decl}"
  return (e, lawful)

def addEntry (decl : Name) : AttrM Unit := do
  if (← getEnv).contains (Machine.entryName decl) then return
  let (value, lawful) ← (mkEntry decl).run' |>.run'
  for (n, type, v) in lawful do
    addDecl <| .defnDecl { name := n, levelParams := [], type, value := v,
                           hints := .opaque, safety := .safe }
  addAndCompile <| .defnDecl { name := Machine.entryName decl, levelParams := [],
                               type := Lean.mkConst ``MachineEntry, value,
                               hints := .opaque, safety := .safe }

end MachineAttr

/-- The tier named by a `@[leanto_machine (tier := …)]` syntax, scanned
from its tokens: `routine` (the default) or `extended`. Any other tier
word yields a `?`-prefixed marker the registration refuses. -/
partial def machineAttrTokens : Lean.Syntax → List String
  | Lean.Syntax.node _ _ args => args.toList.flatMap machineAttrTokens
  | Lean.Syntax.atom _ t => [t]
  | Lean.Syntax.ident _ _ n _ => [n.toString]
  | Lean.Syntax.missing => []

def machineTierOf (stx : Lean.Syntax) : String := Id.run do
  let toks := machineAttrTokens stx
  match toks with
  | _ => Id.run do
    let rec go : List String → Option String
      | "tier" :: ":=" :: v :: _ => some v
      | _ :: rest => go rest
      | [] => none
    match go toks with
    | none => "routine"
    | some "extended" => "extended"
    | some "routine" => "routine"
    | some v => "?" ++ v

/-- Tag a `Leanto.Machine` for `leanto check <Module>`: the compiled
search, both certificates re-checked, exit 1 with the shortest trace on
failure, exit 3 when a liveness lasso lies wholly at the bound.
`@[leanto_machine (tier := extended)]` marks the machine extended
(routine is the default); `leanto machines check` runs routine tiers
by default and extended with `--tier extended`. -/
syntax (name := leanto_machine) "leanto_machine"
  (ppSpace "(" ppSpace ident ppSpace ":=" ppSpace ident ")")? : attr

initialize machineAttr : Lean.ParametricAttribute String ←
  Lean.registerParametricAttribute {
    name := `leanto_machine
    descr := "check this Leanto.Machine with `leanto check` (bounded model: its `inputs` list); `(tier := extended)` for the extended tier"
    applicationTime := .afterCompilation
    getParam := fun n stx => do
      let tier := machineTierOf stx
      if tier.startsWith "?" then
        throwError "@[leanto_machine]: {n}: unknown tier in `{stx}` (want `routine` or `extended`)"
      MachineAttr.addEntry n
      return tier }

/-- Every declaration tagged `@[leanto_machine]` in `env`, sorted. -/
def machineDecls (env : Lean.Environment) : Array Lean.Name := Id.run do
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if (machineAttr.getParam? env n).isSome then acc.push n else acc
  names.qsort Lean.Name.lt

end Leanto
