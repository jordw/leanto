import Leanto.Workflow
import Leanto.Core.Strings

/-!
# A run of a workflow, with its trace

The host keeps a `WorkflowRun`, performs the request in its `step`, and asks for the next run with the
response. `text` is the run in the format that `leanto replay` reads: the JSON of `Leanto.Workflow.trace`
(`text_eq`). `gen` writes the three functions for each `@[leanto]` workflow `w`: `wStart`, `wNext`, `wTrace`.
-/
namespace Leanto.Frontend
open Leanto.Core
open Leanto

/-- A run of a workflow so far: perform `step.request`, unless `step` is `done`. -/
structure WorkflowRun (σ ρ α : Type) where
  step : Step σ ρ α
  /-- The input, as JSON. -/
  input : String
  /-- The answered steps with their responses, as JSON, the latest first. -/
  answered : List String

namespace WorkflowRun
variable {ι σ ρ π α : Type} [EncodeJson ι] [EncodeJson σ] [EncodeJson ρ] [EncodeJson π] [EncodeJson α]

/-- `response` is JSON. -/
def entry (step : Step σ ρ α) (response : String) : String :=
  "{\"step\":" ++ EncodeJson.encodeJson step ++ ",\"response\":" ++ response ++ "}"

def start (w : Workflow ι σ ρ π α) (input : ι) : WorkflowRun σ ρ α :=
  { step := w.start input, input := EncodeJson.encodeJson input, answered := [] }

/-- The run after `response`; a run that is done stays as it is. -/
def next (w : Workflow ι σ ρ π α) (run : WorkflowRun σ ρ α) (response : π) : WorkflowRun σ ρ α :=
  match run.step with
  | .await state _ =>
    { step := w.resume state response, input := run.input
      answered := entry run.step (EncodeJson.encodeJson (some response)) :: run.answered }
  | .done _ => run

def text (name : String) (run : WorkflowRun σ ρ α) : String :=
  "{\"workflow\":" ++ EncodeJson.encodeJson name ++ ",\"input\":" ++ run.input ++ ",\"steps\":["
    ++ String.intercalate "," (entry run.step "null" :: run.answered).reverse ++ "]}"

/-! ## The text is the JSON of the trace -/

theorem enc_none : EncodeJson.encodeJson (none : Option π) = "null" := rfl

def entries (es : List (Workflow.Entry σ ρ π α)) : List String := es.map fun e => entry e.step (EncodeJson.encodeJson e.response)

omit [EncodeJson ι] in
theorem entries_go (w : Workflow ι σ ρ π α) (rs : List π) : ∀ (run : WorkflowRun σ ρ α),
    (entry (rs.foldl (next w) run).step "null" :: (rs.foldl (next w) run).answered).reverse
      = run.answered.reverse ++ entries (Workflow.trace.go (w.stepsFrom run.step rs) rs) := by
  induction rs with
  | nil => intro run; cases h : run.step <;> simp [Workflow.stepsFrom, Workflow.trace.go, entries, h, enc_none]
  | cons r rs ih =>
    intro run
    cases h : run.step with
    | done a =>
      have hn : next w run r = run := by simp [next, h]
      have hd : ∀ rs : List π, rs.foldl (next w) run = run := by
        intro rs; induction rs with
        | nil => rfl
        | cons r rs ih => simpa [List.foldl, show next w run r = run by simp [next, h]] using ih
      simp [List.foldl, hn, hd, Workflow.stepsFrom, Workflow.trace.go, entries, h, enc_none]
    | await st q =>
      have hn : next w run r = { step := w.resume st r, input := run.input, answered := entry run.step (EncodeJson.encodeJson (some r)) :: run.answered } := by
        simp [next, h]
      rw [List.foldl_cons, ih, hn]
      have : ∃ s ss, w.stepsFrom (w.resume st r) rs = s :: ss := by
        cases w.resume st r <;> cases rs <;> simp [Workflow.stepsFrom]
      obtain ⟨s, ss, hs⟩ := this
      simp [Workflow.stepsFrom, hs, Workflow.trace.go, entries, h]

omit [EncodeJson ι] in
theorem input_foldl (w : Workflow ι σ ρ π α) (rs : List π) : ∀ (run : WorkflowRun σ ρ α),
    (rs.foldl (next w) run).input = run.input := by
  induction rs with
  | nil => intro run; rfl
  | cons r rs ih => intro run; rw [List.foldl_cons, ih]; unfold next; split <;> rfl

/-- For every input and every list of responses. -/
theorem text_eq (w : Workflow ι σ ρ π α) (name : String) (input : ι) (rs : List π) :
    text name (rs.foldl (next w) (start w input)) = EncodeJson.encodeJson (w.trace name input rs) := by
  unfold text
  rw [entries_go, input_foldl]
  have hk : EncodeJson.str "workflow" = "\"workflow\"" ∧ EncodeJson.str "input" = "\"input\"" ∧ EncodeJson.str "steps" = "\"steps\""
      ∧ EncodeJson.str "step" = "\"step\"" ∧ EncodeJson.str "response" = "\"response\"" := by decide +kernel
  have he : ∀ e : Workflow.Entry σ ρ π α, EncodeJson.encodeJson e = entry e.step (EncodeJson.encodeJson e.response) := by
    intro e
    show EncodeJson.obj [("step", _), ("response", _)] = _
    rw [← String.toList_inj]; simp [EncodeJson.obj, entry, hk]
  show _ = EncodeJson.obj [("workflow", _), ("input", _), ("steps", EncodeJson.arr (List.map _ _))]
  have hm : (EncodeJson.encodeJson : Workflow.Entry σ ρ π α → String) = fun e => entry e.step (EncodeJson.encodeJson e.response) := funext he
  rw [← String.toList_inj]
  simp [EncodeJson.obj, EncodeJson.arr, hk, hm, entries, start, Workflow.steps]
end WorkflowRun
end Leanto.Frontend
