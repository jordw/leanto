// The generated TypeScript against Lean's own runs (vectors/consent.json,
// computed by vectors/Vectors.lean): fed the same responses, the generated
// workflow takes the same steps, and its recorder writes Lean's trace text.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { ConsentRequestCodec, ResponseCodec, workflowRecorder } from "../gen/ts/Examples/Consent.codec.ts";

interface Vector {
  readonly workflow: string;
  readonly input: unknown;
  readonly steps: readonly { readonly step: unknown; readonly response: unknown }[];
}

const vectors = JSON.parse(readFileSync(new URL("../vectors/consent.json", import.meta.url), "utf8")) as Vector[];

test("the generated workflow takes Lean's steps, and records Lean's trace", () => {
  assert.ok(vectors.length >= 8);
  for (const [i, v] of vectors.entries()) {
    const run = workflowRecorder();
    let step = run.start(ConsentRequestCodec.decode(v.input));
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
