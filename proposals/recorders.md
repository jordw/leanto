# Workflow trace recorders in every language

Status: design for the 0.7 work. Not a spec: nothing here is checked by
`leanto check`. It describes what the generated code and the runtimes do,
so a reviewer can compare them with the code.

## Problem

A host that runs a workflow (docs/workflows.md) must record its run as a
trace for `leanto replay`. Only the TypeScript backend generates a recorder
for that (`workflowRecorder()` in `gen/ts/<Module>/Workflow.codec.ts`, over
`rt.WorkflowRecorder` in runtime/ts/runtime.ts). Ruby and Python hosts build
the trace by hand (apps/refund/host/rb/refund_jobs.rb, host/py/refunds.py),
and the Java, Go and Rust checks assemble it by hand too
(apps/refund/check/java, check/go, check/rs). Each hand-built copy is a
chance to write the trace in a different shape from Lean's, which
`leanto replay` then reports as a divergence that is really a recording bug.

The goal: every backend generates a recorder for the same workflows as the
TypeScript one, and each runtime has a `WorkflowRecorder` that wraps the
generated `start` and `resume`. A host that uses it records exactly Lean's
trace text.

## The trace text (what must match)

The TypeScript recorder is the reference. For a run that the host drives
with `start(input)` and `resume(state, response)`, the recorder's text is
the compact JSON (no spaces, no line breaks) of

```
{"workflow": <Lean name>,
 "input":    <input, through the input codec>,
 "steps":    [ {"step": <Step, through the Step codec>, "response": <response or null>}, ... ]}
```

with the keys in this order, and no other keys.

- `workflow` is the workflow's Lean name as a string (`"Refund.workflow"`).
- `start` begins a new trace: the input is recorded, and `steps` is empty.
  Then the step `start` returned is appended with `response: null`.
- `resume(state, response)` sets the `response` of the last step to the
  response, through the response codec, then appends the step it returned
  with `response: null`.
- A response whose codec can be `null` (a `Unit` or `Option` response type)
  is boxed as `{"some": <encoding>}`, because `null` already means "no
  response" (Lean's `Option` of the response, `Leanto.Workflow.Entry`). A
  response with any other encoding is written as is.
- The last step keeps `response: null`: it is the result, or a request still
  in flight.
- Strings are written with the language's JSON string escaping, which
  matches Lean's for every string the runtimes write (`json.dumps` with
  `ensure_ascii=False`, `JSON.stringify`, `json.go`, and so on). The
  conformance tests compare the text byte for byte.

The byte-exact check is `apps/refund/check`: each language feeds Lean's
responses (vectors/refund.json, one trace per line) to the generated
`start`/`resume` through its recorder and compares `recorder.text()` with
the line Lean wrote. The expected values come from Lean; nothing is typed in.

## Which workflows get a recorder

The same rule as the TypeScript backend (`TSCodec.workflows`): an
`@[leanto]` definition of type `Leanto.Workflow I S R P A`, exported,
without parameters, whose five types all have codecs (and `Leanto.Step`
too). Every other definition gets no recorder, so generated code for a
module with no workflow is unchanged.

## Shape per language

The generated function is named after the workflow, `workflow` in
`Refund.Workflow`, as the workflow's own function: `workflow_recorder` in
snake_case languages, `WorkflowRecorder` in Go, `workflowRecorder()` on the
workflow's class in Java. A clash with another name in the module takes the
usual `_` suffix. Each recorder has the TypeScript one's operations:
`start(input)`, `resume(state, response)`, the trace so far as JSON text
(`text()`, or `text` in Ruby), and the workflow's name. Python and Ruby also
have `trace()`, the same data as their JSON values; Go, Java and Rust have
the text only (the text is the trace, and their JSON values are typed
structures, not what a host needs). Resume before start raises the
language's usual error for a programming mistake (TypeScript: `Error`;
Python: `RuntimeError`; Ruby: `RuntimeError`; Java: `IllegalStateException`;
Go and Rust: panic).

**What the recorder calls.** The recorder runs the workflow's start and
resume as the generated `workflow()` value gives them, so it inherits what
that value does. TypeScript's `workflow()` wraps the checked `start` and
`resume`. Python's `workflow()` wraps `start_unchecked` and `resume_unchecked`,
Go's wraps the unexported `start` and `resume`, and Java's wraps
`startUnchecked` and `resumeUnchecked`: each skips the argument checks that
the exported function makes. Rust's generated `start` has no argument checks
to skip (the types are Rust's), so its `workflow()` is the same function.

**Finding (from building it, not changed here).** Go's `Workflow()` value
calls the unchecked `start` (verified: `Workflow().Start` accepts a
non-UTF-8 string that the exported `Start` refuses). The recorder does not
accept it: it encodes its input through the codec first, and the codec panics
with an `InvalidValueError` (verified: `WorkflowRecorder().Start` panics on the
same value, with the codec's message, not `Start`'s). So the recorder refuses
what the checked `Start` refuses, through a different message; the difference
is in `workflow()`, which stays as it was, and is a question for the person
who owns it. Not checked: whether Python's, Java's and Rust's codecs refuse
every value that their checked functions refuse (Python's and Java's
`workflow()` also call unchecked functions; Rust's generated code has no
argument checks to compare with).

Rust's `rt.rs` cannot name the generated `lean` types, so the recorder takes
the `Arc` closures of `LeantoWorkflow` as they are.

| Language | Generated (in the workflow module) | Runtime class |
|---|---|---|
| TypeScript | `workflowRecorder()` (exists) | `rt.WorkflowRecorder` (exists) |
| Python | `workflow_recorder() -> rt.WorkflowRecorder[I, S, P, T]` | `rt.WorkflowRecorder` in `leanto_rt` |
| Ruby | `Refund::Workflow.workflow_recorder` (module function) | `Leanto::Rt::WorkflowRecorder` |
| Go | `WorkflowRecorder() *rt.WorkflowRecorder[…]` | `rt.WorkflowRecorder` in `rt.go` |
| Java | `Workflow.workflowRecorder()` (static) | `leanto.rt.WorkflowRecorder` |
| Rust | `pub fn workflow_recorder() -> WorkflowRecorder<…>` | `WorkflowRecorder` in `rt.rs` |

Each runtime class takes what the generated code passes it: the workflow
name, the `start` and `resume` functions, and the codecs of the input, the
step and the response. Generated code passes its own codecs, so the runtime
stays independent of the module's types (it sees only `Codec`s, which
every runtime already has).

## Decisions

1. **In-memory, as in TypeScript.** A recorder keeps one run's trace in
   memory. It has no way to restore a trace from text. A host whose run
   spans processes (the Ruby job host: a timer resumes it hours later from
   stored state and trace) keeps its own trace in its store. Adding a
   restore operation would be a new public API, a choice for a person, not
   for this change.
2. **Shared with TypeScript's format, not a new one.** The format is Lean's
   (`Leanto.Workflow.Trace`). No backend adds keys or changes the order.
3. **Only workflow modules change in generated code.** The recorder is
   emitted only for workflows, so a module without one is byte-identical.
   The runtime file is copied into every generated tree of its language, so
   the new runtime class changes that file in every tree of that language.
   That is expected, and the report of each language says so.
4. **Codec boxing matches TypeScript.** A nullable response codec is boxed as
   `{"some": …}` exactly as the TypeScript runtime does.
5. **Host code keeps by-hand code only where a host needs it.** A host
   switches to the generated recorder where that makes it simpler. A host
   that must persist the trace across processes keeps its own store and
   says why.

## Alternatives considered

- *One generic recorder in each runtime that takes the Lean types as
  reflection data.* Rejected: each runtime's codecs are generated per type,
  and the generated function already has them.
- *Generate the recorder in a separate `.codec` file (as TypeScript does).*
  Rejected for Python, Ruby, Go, Java and Rust: each already has one module
  per Lean module, and a recorder beside `start`, `resume` and the codecs of
  the same module needs no new file or import.
- *A `trace` method that builds the whole trace object without text.*
  Kept where the language's JSON value is data a host can inspect (TypeScript,
  Python and Ruby have `trace()`); Go, Java and Rust have `text()` only.

## Verification (per language, one commit each)

1. Printer change: `bin/gen-diff 1433c4aa7` shows only the workflow module
   and the runtime file in that language's tree.
2. Runtime: the class compiles under the language's strictest checker.
3. The refund check uses the generated recorder and must be byte-exact with
   vectors/refund.json (`bin/test --lang <lang>`, the apps lane).
4. Host (Python, Ruby): the host test still passes; by-hand trace code is
   kept where it is still needed.
5. `tests/abi` and `docs/costs.md`: updated only for what the change causes
   (`bin/test --update`), with the diff named in the report.
