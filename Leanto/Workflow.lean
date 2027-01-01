import Leanto.Json
import Leanto.JsonDecode

/-!
# Workflows: effects as data

A workflow is a pure state machine. It never performs an effect: it returns
the next request for the host to perform (an HTTP call, a database write, a
timer) together with the state to resume from, and the host calls it again
with the response.

```lean
@[leanto] def start (input : RefundRequest) : Step State Request Outcome := ...
@[leanto] def resume (s : State) (r : Response) : Step State Request Outcome := ...

-- in Spec.lean: a spec of `workflow` counts as one of `start` and `resume` only if this is in a module of specs
def workflow : Workflow RefundRequest State Request Response Outcome := { start, resume }
```

`start` and `resume` are ordinary functions, so leanto generates them in
every language, with `Step` as a union (`Leanto_Step` in TypeScript), and
the host's interpreter is a loop: perform the request, call `resume` with
the response, until `done`. The state is plain data, so the
host can store it between steps (a timer that fires tomorrow).

`Workflow` bundles the two for Lean: `steps` runs it against a list of
responses (vectors, proofs: "for every sequence of responses ..."), and
`trace` pairs each step with its response, for the vectors that the hosts'
tests compare with.
-/

namespace Leanto

/-- What a workflow does next: wait for the host to perform `request`, then
resume from `state` with its response; or finish with `result`. -/
inductive Step (σ ρ α : Type) where
  | await (state : σ) (request : ρ)
  | done (result : α)
  -- (`Hashable` and `LawfulBEq` are what `Machine.ofWorkflow` asks of its states)
  deriving Repr, BEq, Hashable, ReflBEq, LawfulBEq, Leanto.EncodeJson, Leanto.DecodeJson
/-- So that a state with a step in it can derive it. -/
instance {σ ρ α : Type} [DecidableEq σ] [DecidableEq ρ] [DecidableEq α] : DecidableEq (Step σ ρ α) :=
  fun a b => decidable_of_iff (a == b) beq_iff_eq

/-- A workflow from inputs to results, through states, requests and
responses (the type parameters keep these names in the generated code). Lean-only: the generated code has `start` and
`resume` themselves. -/
structure Workflow (Input State Request Response Result : Type) where
  start : Input → Step State Request Result
  resume : State → Response → Step State Request Result

namespace Workflow

variable {ι σ ρ π α : Type}

/-- The steps from `s` on when the host answers the requests with
`responses`, in order: `s`, then `resume` with each response while the
workflow awaits. Stops when it is done or the responses run out. -/
def stepsFrom (w : Workflow ι σ ρ π α) : Step σ ρ α → List π → List (Step σ ρ α)
  | .await st q, r :: rs => .await st q :: stepsFrom w (w.resume st r) rs
  | s, _ => [s]

/-- The steps for `input` when the host answers with `responses`. -/
def steps (w : Workflow ι σ ρ π α) (input : ι) (responses : List π) : List (Step σ ρ α) :=
  w.stepsFrom (w.start input) responses

/-- The requests made for `input` when the host answers with `responses`. -/
def requests (w : Workflow ι σ ρ π α) (input : ι) (responses : List π) : List ρ :=
  (w.steps input responses).filterMap fun | .await _ q => some q | .done _ => none

/-- An invariant of the steps: if `P` holds of a step, and `resume` keeps it
from any awaiting step whatever the response, it holds of every step from
there on, for every sequence of responses. -/
theorem stepsFrom_invariant (w : Workflow ι σ ρ π α) (P : Step σ ρ α → Prop)
    (h : ∀ st q r, P (.await st q) → P (w.resume st r)) :
    ∀ (rs : List π) (s : Step σ ρ α), P s → ∀ x ∈ w.stepsFrom s rs, P x := by
  intro rs
  induction rs with
  | nil => intro s hs x hx; cases s <;> simp [stepsFrom] at hx <;> subst hx <;> exact hs
  | cons r rs ih =>
    intro s hs x hx
    cases s with
    | await st q =>
      simp only [stepsFrom, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hs
      · exact ih _ (h _ _ _ hs) x hx
    | done a => simp [stepsFrom] at hx; subst hx; exact hs

/-- `stepsFrom_invariant` from the start: `P` holds of every step of every run. -/
theorem steps_invariant (w : Workflow ι σ ρ π α) (P : Step σ ρ α → Prop) (input : ι)
    (h0 : P (w.start input)) (h : ∀ st q r, P (.await st q) → P (w.resume st r)) :
    ∀ (rs : List π), ∀ x ∈ w.steps input rs, P x :=
  fun rs => w.stepsFrom_invariant P h rs _ h0

/-- A bound on how many steps satisfy `p` (how many times a request is
made, say): if `p` steps never exceed a measure `B` that pays for each one
(`[p s] + B (resume …) ≤ B s`), a run from `s` has at most `B s` of them. -/
theorem countP_stepsFrom_le (w : Workflow ι σ ρ π α) (p : Step σ ρ α → Bool) (B : Step σ ρ α → Nat)
    (Inv : Step σ ρ α → Prop) (hinv : ∀ st q r, Inv (.await st q) → Inv (w.resume st r))
    (hle : ∀ s, Inv s → (if p s then 1 else 0) ≤ B s)
    (hstep : ∀ st q r, Inv (.await st q) → (if p (.await st q) then 1 else 0) + B (w.resume st r) ≤ B (.await st q)) :
    ∀ (rs : List π) (s : Step σ ρ α), Inv s → (w.stepsFrom s rs).countP p ≤ B s := by
  intro rs
  induction rs with
  | nil => intro s hs; cases s <;> simpa [stepsFrom, List.countP_cons] using hle _ hs
  | cons r rs ih =>
    intro s hs
    cases s with
    | await st q =>
      have := ih _ (hinv st q r hs)
      have := hstep st q r hs
      simp only [stepsFrom, List.countP_cons]
      split <;> simp_all <;> omega
    | done a => simpa [stepsFrom, List.countP_cons] using hle _ hs

/-- Run with `respond` answering every request (a model of the world), at
most `fuel` requests: the steps and the responses given. -/
def runWith (w : Workflow ι σ ρ π α) (respond : ρ → π) (input : ι) (fuel : Nat) :
    List (Step σ ρ α) × List π :=
  go (w.start input) fuel
where
  go : Step σ ρ α → Nat → List (Step σ ρ α) × List π
    | .await st q, n + 1 =>
      let r := respond q
      let (ss, rs) := go (w.resume st r) n
      (.await st q :: ss, r :: rs)
    | s, _ => ([s], [])

/-- One step of a trace, and the response the host gave to it (`none` for
the last step: the result, or a request still in flight). -/
structure Entry (σ ρ π α : Type) where
  step : Step σ ρ α
  response : Option π
  deriving Repr, BEq, Leanto.EncodeJson, Leanto.DecodeJson

/-- A run of a workflow: the workflow's Lean name, the input, and every step with the response
the host gave it. -/
structure Trace (ι σ ρ π α : Type) where
  workflow : String
  input : ι
  steps : List (Entry σ ρ π α)
  deriving Repr, BEq, Leanto.EncodeJson, Leanto.DecodeJson

/-- The trace of the run for `input` with `responses` (`name`: the
workflow's Lean name). -/
def trace (w : Workflow ι σ ρ π α) (name : String) (input : ι) (responses : List π) :
    Trace ι σ ρ π α :=
  { workflow := name, input, steps := go (w.steps input responses) responses }
where
  go : List (Step σ ρ α) → List π → List (Entry σ ρ π α)
    | s :: ss@(_ :: _), r :: rs => { step := s, response := some r } :: go ss rs
    | s :: _, _ => [{ step := s, response := none }]
    | [], _ => []

end Workflow

end Leanto
