// The generated TypeScript against Lean's own runs (vectors/refund.json,
// computed by vectors/Vectors.lean): fed the same responses, the generated
// workflow takes the same steps. The runs go through the generated trace
// recorder, so this also checks that it records exactly the trace Lean writes.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { RefundRequestCodec, ResponseCodec, workflowRecorder } from "../gen/ts/Refund/Workflow.codec.ts";

interface Vector {
  readonly workflow: string;
  readonly input: unknown;
  readonly steps: readonly { readonly step: unknown; readonly response: unknown }[];
}

const vectors = JSON.parse(readFileSync(new URL("../vectors/refund.json", import.meta.url), "utf8")) as Vector[];

test("the generated workflow takes Lean's steps, and records Lean's trace", () => {
  assert.ok(vectors.length > 40);
  for (const [i, v] of vectors.entries()) {
    const run = workflowRecorder();
    let step = run.start(RefundRequestCodec.decode(v.input));
    for (const e of v.steps) {
      if (e.response === null) break;
      assert.equal(step.tag, "await", `vector ${i}`);
      if (step.tag !== "await") break;
      step = run.resume(step.state, ResponseCodec.decode(e.response));
    }
    assert.equal(run.text(), JSON.stringify(v), `vector ${i}`);
  }
});

test("resume before start is an error", () => {
  assert.throws(() => workflowRecorder().resume(undefined as never, { tag: "notified" }), /resume before start/);
});
