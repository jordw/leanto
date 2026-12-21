import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.Machine.Chunks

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


end Machine

end Leanto
