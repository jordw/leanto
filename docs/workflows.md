[← README](../README.md)

# Workflows: logic in Lean, effects in your app

Most of what an app does is a workflow: load something, decide, call another
service, wait, write the result, tell someone. leanto keeps the decisions
in Lean and the effects in your app. A workflow is a **pure state
machine**. It never performs an effect itself. Instead, it returns the next
request for the host to perform (an HTTP call, a database write, a timer),
together with the state to resume from. The host performs the request and
calls the workflow again with the response.

[`apps/refund/`](../apps/refund/) is a complete example: a refund workflow
with retries and backoff, proved idempotent, run by TypeScript, Ruby and
Python hosts.

## Writing one

```lean
import Leanto
open Leanto

@[leanto] inductive Request where
  | loadPayment (paymentId : String)                                        -- database read
  | providerRefund (paymentId : String) (amountCents : Nat) (key : String)  -- HTTP
  | sleep (ms : Nat)                                                        -- timer
  ...

@[leanto] inductive Response where
  | payment (payment : Option Payment)
  | provider (result : ProviderResult)
  | timerFired
  ...

@[leanto] def start (r : RefundRequest) : Step State Request Outcome := ...
@[leanto] def resume (s : State) (r : Response) : Step State Request Outcome := ...

@[leanto] def workflow : Workflow RefundRequest State Request Response Outcome := { start, resume }
```

`Leanto.Step σ ρ α` (Leanto/Workflow.lean) is either `.await state request`
(perform `request`, then call `resume state response`) or `.done result`.
You define the request and response types. Usually the request type has
one constructor per effect, and the response type one constructor per
request kind. `resume` decides what to do with a response of the wrong
kind; the refund workflow ends with `failed`.

Derive `Leanto.EncodeJson` and `Leanto.DecodeJson` for every type the
workflow uses. Lean uses them to write vectors and to read recorded traces.

The state is plain data with a JSON codec, so the host can store it between
steps. A timer that fires tomorrow can resume the workflow in another
process; the Ruby host in apps/refund does this.

## The host's interpreter

The generated `start` and `resume` are plain functions, and `Step` is a
union: `Leanto_Step` in TypeScript,
`<Module>::LeanLib::Leanto_Step::Await`/`Done` in Ruby, and
`Leanto_StepAwait`/`Leanto_StepDone` in Python (from the generated
`lean.py`). The interpreter is a loop:

```ts
let step = start(request);
while (step.tag === "await") step = resume(step.state, await perform(step.request));
return step.result;
```

`perform` is the only code that talks to the outside world. It is a
`switch` over the request type that calls the database, the HTTP client,
the clock or the mailer, and wraps the answer in a `Response`. The host
decides how an HTTP status maps to a response (2xx accepted, 4xx declined,
5xx or no connection unavailable); the workflow decides what happens next.

Concurrency is outside the model. If two workflows race on one row, the
host must serialize them (a transaction, a lock, a job queue).

## Proving things for every sequence of responses

`Workflow.steps w input responses` is the run you get when the host
answers with `responses`, and `Workflow.requests` gives that run's
requests. A property that must hold whatever the world answers is then a
statement about every list of responses:

```lean
theorem provider_calls_le (input : RefundRequest) (responses : List Response) :
    ((workflow.requests input responses).filter isCall).length ≤ maxAttempts
```

Two lemmas do most of the work, and apps/refund/Proofs/Refund.lean uses
both:

- `Workflow.steps_invariant`: a property of steps that `resume` preserves
  holds of every step of every run.
- `Workflow.countP_stepsFrom_le`: a count of steps is bounded by a measure
  that pays for each one.

## Vectors: given these responses, expect these steps

`Workflow.trace w name input responses` produces a run in the same format
the hosts record (see below). A vectors file is a JSON array of such runs,
computed by Lean; apps/refund/vectors/Vectors.lean has named scenarios and
seeded random runs. Each language's conformance test feeds the same responses to the
generated code and checks that every step encodes to the same JSON.

## Recording traces in the host

A trace records the workflow's Lean name, the input, and every step with the
response the host gave it, all in the JSON encoding (design.md §3.5):

```json
{"workflow": "Refund.workflow",
 "input": {"refundId": "re_1", "paymentId": "pay_1", "amountCents": "2500", "reason": "damaged"},
 "steps": [
   {"step": {"tag": "await", "state": {...}, "request": {"tag": "loadPayment", "paymentId": "pay_1"}},
    "response": {"tag": "payment", "payment": {...}}},
   ...
   {"step": {"tag": "done", "result": {"tag": "refunded", "providerRef": "pr_1"}}, "response": null}]}
```

The last step has no response: it is either the result or a request
still in flight.

Every backend generates a recorder for each such workflow (the same rule
everywhere: an exported `@[leanto]` `Leanto.Workflow` whose types all have
codecs). It runs the workflow's `start` and `resume` and records the trace,
and its `text` is the trace so far, byte for byte as Lean writes it
(proposals/recorders.md). In TypeScript:

```ts
import { workflowRecorder } from "./gen/Refund/Workflow.codec.ts";

const run = workflowRecorder();      // start and resume, recording
let step = run.start(request);
while (step.tag === "await") step = run.resume(step.state, await perform(step.request));
log(run.text());                     // the trace, for leanto replay
```

and in Python, the same loop over the generated `workflow_recorder()`:

```python
from logic.refund import workflow as w

run = w.workflow_recorder()
step = run.start(request)
while isinstance(step, Leanto_StepAwait):
    step = run.resume(step.state, perform(step.request))
log(run.text())
```

| Language | The recorder (in the workflow's module) | Runtime class |
|---|---|---|
| TypeScript | `workflowRecorder()` (in `Workflow.codec.ts`) | `rt.WorkflowRecorder` |
| Python | `workflow_recorder()` | `leanto_rt.WorkflowRecorder` |
| Ruby | `Refund::Workflow.workflow_recorder` | `Leanto::Rt::WorkflowRecorder` |
| Go | `WorkflowRecorder()` | `rt.WorkflowRecorder` |
| Java | `Workflow.workflowRecorder()` | `leanto.rt.WorkflowRecorder` |
| Rust | `workflow_recorder()` | `rt::WorkflowRecorder` |

Each runtime class takes the workflow's `start` and `resume` and the codecs
of its input, step and response; its `start` and `resume` are the
workflow's, and a `Resume` before `Start` is the language's usual programming
error. A response is recorded only together with the step `resume`
returned for it: when `resume` throws (or panics), the trace ends with that
request unanswered, as it really is. Each value is recorded as it was
when recorded, so a host that later changes a string it passed in does not
change the trace. A host whose run spans processes keeps its own copy of the
trace: a recorder lives in memory and cannot be restored from text.

The refund app shows both uses. apps/refund/host/py/refunds.py records its
trace with `workflow_recorder()`. apps/refund/host/rb/refund_jobs.rb keeps
its trace in the job's row, because a timer resumes the job in another
process, so it builds the trace itself, as the format above says. The checks
in apps/refund/check (TypeScript, Ruby, Python, Java, Go and Rust) feed
Lean's responses through each language's recorder and must reproduce Lean's
trace text byte for byte (vectors/refund.json).
Store traces where you keep logs. They contain the inputs and responses,
so handle them as you handle those.

## `leanto replay`: does production agree with the model?

```
leanto replay <trace.json>... [--workflow <Name>] [--module <Module>]
```

runs each trace through the Lean workflow it names, in the host's Lean
project. It calls `start` with the recorded input, then `resume` with each
recorded response, and compares every step the model takes with the step
the host recorded. A file may hold one trace or an array of them (a
vectors file).

```
incident.json: Refund.workflow: diverges at step 2 (after the response recorded for step 1)
  response: {"tag":"provider","result":{"tag":"unavailable"}}
  model:    {"tag":"await","state":{...,"waiting":{"tag":"backoff","attempt":"0"}},"request":{"tag":"sleep","ms":"1000"}}
  host:     {"tag":"await","state":{...,"waiting":{"tag":"backoff","attempt":"0"}},"request":{"tag":"sleep","ms":"1500"}}
  differences:
    $.request.ms: model "1000", host "1500"
```

- Exit 0: every trace agrees (`agrees with the model (9 steps, done)`).
- Exit 1: a trace diverges. The report gives the step, the response that
  led to it, both steps, and the JSON paths that differ. A trace that ends
  with a response and no step after it diverges too: a recorder never
  writes one, so the host's `resume` failed after the response was taken
  (or the trace was cut).
- Exit 2: a trace cannot be replayed (not JSON, a value that does not
  decode, a name that is not a workflow).

A divergence means the host did not run the code generated from this
Lean. Typical causes are generated code edited by hand, an old deployment,
a host that persisted the state lossily, or a Lean change since the trace
was recorded. In that last case, replaying old traces after changing the
workflow shows which past runs would now go differently.

leanto finds the workflow by its name. `--workflow` overrides the trace's
`workflow` field. `--module` names the module to import, for when that is
not the longest module prefix of the name. The workflow's types need
`Leanto.EncodeJson` and `Leanto.DecodeJson` instances. leanto elaborates
and evaluates the replay in the project's environment, so build the
project first (`lake build`).
