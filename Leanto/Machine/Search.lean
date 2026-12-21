import Lean
import Std.Data.HashSet
import Std.Data.HashMap
import Leanto.Json
import Leanto.JsonDecode
import Leanto.Workflow
import Leanto.Machine.Chunks
import Leanto.Machine.Certificates

namespace Leanto

namespace Machine

variable {σ ι : Type} (m : Machine σ ι)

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



end Machine

end Leanto
