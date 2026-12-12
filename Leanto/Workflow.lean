import Leanto.Json
import Leanto.JsonDecode

/-!
# Workflows: effects as data (docs/design.md §3.7)

A workflow is a pure state machine. It never performs an effect: it returns
the next request for the host to perform (an HTTP call, a database write, a
timer) together with the state to resume from, and the host calls it again
with the response.

```lean
@[leanto] def start (input : RefundRequest) : Step State Request Outcome := ...
@[leanto] def resume (s : State) (r : Response) : Step State Request Outcome := ...

def workflow : Workflow RefundRequest State Request Response Outcome := { start, resume }
```

`start` and `resume` are ordinary functions, so leanto generates them in
every language, with `Step` as a union (`Leanto_Step` in TypeScript), and
the host's interpreter is a loop: perform the request, call `resume` with
the response, until `done`. The state is plain data with a JSON codec, so the
host can store it between steps (a timer that fires tomorrow).

`Workflow` bundles the two for Lean: `steps` runs it against a list of
responses (vectors, proofs: "for every sequence of responses ..."), `trace`
writes that run in the format the hosts record, and `replay` checks a trace
recorded by a host against the Lean model (`leanto replay`).
-/

namespace Leanto

/-- What a workflow does next: wait for the host to perform `request`, then
resume from `state` with its response; or finish with `result`. -/
inductive Step (σ ρ α : Type) where
  | await (state : σ) (request : ρ)
  | done (result : α)
  deriving Repr, BEq, Leanto.EncodeJson, Leanto.DecodeJson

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

/-- A run of a workflow, as a host records it (and `leanto replay` reads
it): the workflow's Lean name, the input, and every step with the response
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

/-! ## Replay: does a recorded trace agree with the model? -/

open Lean (Json)

/-- The differences between two JSON values, one line per path, at most
`limit`: `$.request.amountCents: model "500", host "700"`. Object fields
are compared by name, arrays element by element. -/
partial def jsonDiff (path : String) (model host : Json) : List String :=
  match model, host with
  | .obj m, .obj h =>
    let mk := m.toArray.map (·.1)
    let hk := h.toArray.map (·.1)
    let both := mk.toList.flatMap fun k =>
      match model.getObjVal? k, host.getObjVal? k with
      | .ok a, .ok b => jsonDiff (DecodeJson.fieldPath path k) a b
      | .ok a, .error _ => [s!"{DecodeJson.fieldPath path k}: model {a.compress}, host has no such field"]
      | _, _ => []
    let extra := hk.toList.filterMap fun k =>
      if mk.contains k then none else
        (host.getObjVal? k).toOption.map fun b => s!"{DecodeJson.fieldPath path k}: host {b.compress}, model has no such field"
    both ++ extra
  | .arr a, .arr b =>
    let common := (List.range (min a.size b.size)).flatMap fun i => jsonDiff s!"{path}[{i}]" a[i]! b[i]!
    if a.size == b.size then common
    else common ++ [s!"{path}: model has {a.size} elements, host {b.size}"]
  | a, b => if a == b then [] else [s!"{path}: model {a.compress}, host {b.compress}"]

/-- What `replay` found. -/
inductive Verdict where
  /-- Every step agrees: `steps` steps, the last one `done` or not. -/
  | agrees (steps : Nat) (finished : Bool)
  /-- Step `index` differs (or the trace goes on where the model stops). -/
  | diverges (index : Nat) (lines : List String)
  /-- The trace cannot be read: not JSON, a value that does not decode. -/
  | invalid (message : String)
  deriving Repr, BEq

structure Report where
  verdict : Verdict
  text : String

def Report.ok (r : Report) : Bool := r.verdict matches .agrees ..

/-- `n step(s)`. -/
def stepsText (n : Nat) : String := if n == 1 then "1 step" else s!"{n} steps"

/-- `limit` lines of `xs`, and how many more there are. -/
def cut (xs : List String) (limit := 20) : List String :=
  if xs.length ≤ limit then xs else xs.take limit ++ [s!"... and {xs.length - limit} more"]

/-- Feed the host's recorded `trace` through the model: `start` the
recorded input, compare each step the model takes with the step the host
recorded (its JSON: state, request or result), then `resume` with the
response the host recorded. Reports the first step that differs, with the
JSON paths that differ. -/
def replay [DecodeJson ι] [DecodeJson π] [EncodeJson π] [EncodeJson σ] [EncodeJson ρ] [EncodeJson α]
    [DecodeJson σ] [DecodeJson ρ] [DecodeJson α]
    (w : Workflow ι σ ρ π α) (name : String) (trace : Json) : Report := Id.run do
  let invalid (m : String) : Report := ⟨.invalid m, s!"{name}: the trace cannot be replayed: {m}\n"⟩
  let some (.str recorded) := (trace.getObjVal? "workflow").toOption
    | return invalid "$: missing field \"workflow\" (the workflow's Lean name)"
  if recorded != name then
    return invalid s!"$.workflow: the trace is of {recorded}, not {name}"
  let input ← match DecodeJson.field (α := ι) trace "$" "input" with
    | .ok i => pure i | .error e => return invalid e
  let some (.arr entries) := (trace.getObjVal? "steps").toOption
    | return invalid "$.steps: expected an array"
  let mut model := w.start input
  let mut lastResponse : Option String := none
  for h : i in [0:entries.size] do
    let entry := entries[i]
    let path := s!"$.steps[{i}]"
    let modelText := encodeJson model
    let host ← match DecodeJson.object entry path "a trace step (an object)" >>= fun _ =>
        (entry.getObjVal? "step").mapError (fun _ => s!"{path}: missing field \"step\"") with
      | .ok h => pure h | .error e => return invalid e
    let modelJson := (Json.parse modelText).toOption.getD .null
    let diffs := jsonDiff "$" modelJson host
    if !diffs.isEmpty then
      -- the host's step in the encoding's field order, if it decodes
      let hostText := match decodeJson (α := Step σ ρ α) host s!"{path}.step" with
        | .ok s => encodeJson s | .error _ => host.compress
      let header := s!"{name}: diverges at step {i} ({if i == 0 then "start" else "after the response recorded for step " ++ toString (i - 1)})"
      let ctx := match lastResponse with
        | some r => [s!"  response: {r}"] | none => [s!"  input:    {(trace.getObjVal? "input").toOption.getD .null |>.compress}"]
      let lines := ctx ++ [s!"  model:    {modelText}", s!"  host:     {hostText}", "  differences:"] ++
        (cut diffs).map ("    " ++ ·)
      return ⟨.diverges i lines, "\n".intercalate (header :: lines) ++ "\n"⟩
    let response := (entry.getObjVal? "response").toOption.getD .null
    match model with
    | .done _ =>
      if i + 1 < entries.size then
        let msg := s!"{name}: diverges at step {i + 1}: the model is done at step {i}, the host recorded {stepsText (entries.size - i - 1)} more"
        return ⟨.diverges (i + 1) [msg], msg ++ "\n"⟩
      return ⟨.agrees entries.size true, s!"{name}: agrees with the model ({stepsText entries.size}, done)\n"⟩
    | .await st _ =>
      match decodeJson (α := Option π) response s!"{path}.response" with
      | .error e => return invalid e
      | .ok none =>
        if i + 1 < entries.size then
          return invalid s!"{path}.response: null, but the trace goes on"
        return ⟨.agrees entries.size false,
          s!"{name}: agrees with the model ({stepsText entries.size}; the last request has no response yet)\n"⟩
      | .ok (some r) =>
        lastResponse := some (encodeJson r)
        model := w.resume st r
        if i + 1 == entries.size then
          -- a recorder writes a response together with the step `resume` returned
          -- for it: a response with no step after it is a host whose `resume`
          -- failed (threw, panicked) or a trace cut short, never a run that agrees
          let msg := s!"{name}: diverges at step {i + 1}: the host recorded a response to step {i} but no step after it (its resume did not return one); the model goes on with {encodeJson model}"
          return ⟨.diverges (i + 1) [msg], msg ++ "\n"⟩
  return invalid "$.steps: empty"

/-- `replay` on JSON text. -/
def replayText [DecodeJson ι] [DecodeJson π] [EncodeJson π] [EncodeJson σ] [EncodeJson ρ] [EncodeJson α]
    [DecodeJson σ] [DecodeJson ρ] [DecodeJson α]
    (w : Workflow ι σ ρ π α) (name text : String) : Report :=
  match Json.parse text with
  | .ok j => w.replay name j
  | .error e => ⟨.invalid s!"not JSON: {e}", s!"{name}: the trace is not JSON: {e}\n"⟩

end Workflow

end Leanto
