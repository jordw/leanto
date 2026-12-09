[← README](../README.md)

# Workflows: logic in Lean, effects in your app

Most of what an app does is a workflow: load something, decide, call another
service, wait, write the result, tell someone. leanto keeps the deciding in
Lean and the doing in your app. A workflow is a **pure state machine**: it
never performs an effect, it returns the next request for the host to
perform (an HTTP call, a database write, a timer) together with the state to
resume from, and the host calls it again with the response.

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
The request and response types are yours: one constructor per effect is
the usual shape, and the response type has one constructor per request
kind. Decide in `resume` what to do with a response of the wrong kind (the
refund workflow ends with `failed`).

Derive `Leanto.EncodeJson` and `Leanto.DecodeJson` for every type the
workflow uses: Lean writes vectors and reads recorded traces with them.

The state is plain data with a JSON codec, so the host can store it between
steps: a timer that fires tomorrow can resume the workflow in another
process (the Ruby host in apps/refund does this).

## The host's interpreter

The generated `start` and `resume` are ordinary functions; `Step` is a union
(`Leanto_Step` in TypeScript, `<Module>::LeanLib::Leanto_Step::Await`/`Done` in Ruby,
`Leanto_StepAwait`/`Leanto_StepDone` in Python, from the generated `lean.py`). The interpreter is a loop:

```ts
let step = start(request);
while (step.tag === "await") step = resume(step.state, await perform(step.request));
return step.result;
```

`perform` is the only code that talks to the outside world: a `switch` over
the request type that calls the database, the HTTP client, the clock or the
mailer and wraps the answer in a `Response`. How an HTTP status maps to a
response (2xx accepted, 4xx declined, 5xx or no connection unavailable) is
the host's to decide; what happens next is the workflow's.

Concurrency is outside the model: two workflows that race on one row must be
serialized by the host (a transaction, a lock, a job queue).

## Proving things for every sequence of responses

`Workflow.steps w input responses` is the run when the host answers with
`responses`, and `Workflow.requests` its requests, so a property "for
whatever the world answers" is a statement about every list:

```lean
theorem provider_calls_le (input : RefundRequest) (responses : List Response) :
    ((workflow.requests input responses).filter isCall).length ≤ maxAttempts
```

Two lemmas do most of the work: `Workflow.steps_invariant` (a property of
steps that `resume` keeps holds of every step of every run) and
`Workflow.countP_stepsFrom_le` (a count of steps bounded by a measure that
pays for each one). apps/refund/Proofs/Refund.lean uses both.

## Vectors: given these responses, expect these steps

`Workflow.trace w name input responses` is a run in the same format the
hosts record (below). A vectors file is a JSON array of them, computed by
Lean (apps/refund/vectors/Vectors.lean: named scenarios and seeded random
runs). Each language's conformance test feeds the same responses to the
generated code and checks that every step encodes to the same JSON.

## Recording traces in the host

A trace is the workflow's Lean name, the input, and every step with the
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

The last step has no response: it is the result, or a request still in
flight. In TypeScript, for every `@[leanto]` definition of type
`Leanto.Workflow`, the generated codec module has a recorder:

```ts
import { workflowRecorder } from "./gen/Refund/Workflow.codec.ts";

const run = workflowRecorder();      // start and resume, recording
let step = run.start(request);
while (step.tag === "await") step = run.resume(step.state, await perform(step.request));
log(run.text());                     // the trace, for leanto replay
```

`rt.WorkflowRecorder` (in the runtime) is what it returns.

**Which languages have a generated recorder:** only TypeScript. Ruby,
Python, Java, Go and Rust generate the workflow and its codecs, but no
recorder; a host records the trace itself with those codecs. Ruby and
Python hosts are in apps/refund/host/rb/refund_jobs.rb (the trace is kept
next to the job's state) and apps/refund/host/py/refunds.py (a small
`Trace` class). Java, Go and Rust have no host here: their checks in
apps/refund/check/java, check/go and check/rs feed Lean's responses to the
generated `start`/`resume` and build each trace in the format above, and
must reproduce Lean's trace text byte for byte (vectors/refund.json).
Store traces where you keep logs; they contain the inputs and responses,
so treat them as you treat those.

## `leanto replay`: does production agree with the model?

```
leanto replay <trace.json>... [--workflow <Name>] [--module <Module>]
```

runs, in the host's Lean project, each trace through the Lean workflow it
names: `start` with the recorded input, then `resume` with each recorded
response, comparing every step the model takes with the step the host
recorded. A file may hold one trace or an array of them (a vectors file).

```
incident.json: Refund.workflow: diverges at step 2 (after the response recorded for step 1)
  response: {"tag":"provider","result":{"tag":"unavailable"}}
  model:    {"tag":"await","state":{...,"waiting":{"tag":"backoff","attempt":"0"}},"request":{"tag":"sleep","ms":"1000"}}
  host:     {"tag":"await","state":{...,"waiting":{"tag":"backoff","attempt":"0"}},"request":{"tag":"sleep","ms":"1500"}}
  differences:
    $.request.ms: model "1000", host "1500"
```

Exit 0: every trace agrees (`agrees with the model (9 steps, done)`). Exit 1:
one diverges; the report gives the step, the response that led to it, both
steps and the JSON paths that differ. Exit 2: a trace cannot be replayed
(not JSON, a value that does not decode, a name that is not a workflow).

What a divergence means: the host did not run the code generated from this
Lean. Generated code edited by hand, an old deployment, a host that
persisted the state lossily, or a Lean change since the trace was recorded
(replaying old traces after changing the workflow shows exactly which past
runs would now go differently).

The workflow is found by its name: `--workflow` overrides the trace's
`workflow` field, and `--module` names the module to import when the
longest module prefix of the name is not it. The workflow's types need
`Leanto.EncodeJson` and `Leanto.DecodeJson` instances; leanto elaborates
and evaluates the replay in the project's environment, so build the project
first (`lake build`).
