// The trace recorder (runtime/ts WorkflowRecorder) writes a response only
// together with the step `resume` returned for it: a `resume` that throws
// leaves the request unanswered, which `leanto replay` reports as such (a
// response with no step after it is a divergence, never agreement). No
// expected value: the test compares the recorder's own trace before and after.
import { test } from "node:test";
import assert from "node:assert/strict";
import * as rt from "./gen/runtime.ts";
import { EchoInputCodec, EchoOutcomeCodec, EchoRequestCodec, EchoStateCodec } from "./gen/Fixtures/Recorder.codec.ts";
import { echoWorkflow } from "./gen/Fixtures/Recorder.ts";
import { Leanto_StepCodec } from "./gen/Lean.codec.ts";

test("a resume that throws leaves the request unanswered", () => {
  const w = echoWorkflow();
  const run = new rt.WorkflowRecorder("Fixtures.Recorder.echoWorkflow",
    { start: w.start, resume: () => { throw new Error("host failure"); } },
    { input: EchoInputCodec, step: Leanto_StepCodec(EchoStateCodec, EchoRequestCodec, EchoOutcomeCodec),
      response: rt.optionCodec(rt.stringCodec) });
  const step = run.start({ label: "abc", count: 1n, ratio: 0.5 });
  if (step.tag !== "await") assert.fail("the echo workflow starts by asking");
  const before = run.text();
  assert.throws(() => run.resume(step.state, "x"), /host failure/);
  assert.equal(run.text(), before);
});
