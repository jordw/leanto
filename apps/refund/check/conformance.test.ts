// The generated TypeScript against Lean's own runs (vectors/refund.json,
// computed by vectors/Vectors.lean): fed the same responses, the generated
// workflow takes the same steps.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { type RefundRequest, type Response, reconcile, resume, start } from "../gen/ts/Refund/Workflow.ts";

interface Vector {
  readonly workflow: "Refund.workflow" | "Refund.reconciliation";
  readonly input: RefundRequest;
  readonly steps: readonly { readonly step: unknown; readonly response: Response | null }[];
}

// Lean writes each number as a string of digits. The generated types have the
// same fields, tags and names as Lean's JSON, with a bigint for each number.
const vectors = JSON.parse(readFileSync(new URL("../vectors/refund.json", import.meta.url), "utf8"), (key, v: unknown) =>
  ["amountCents", "refundedCents", "attempt", "ms"].includes(key) ? BigInt(v as string) : v) as Vector[];

test("the generated workflow takes Lean's steps", () => {
  for (const w of ["Refund.workflow", "Refund.reconciliation"]) assert.ok(vectors.some((v) => v.workflow === w), w);
  assert.ok(vectors.length > 40);
  for (const [i, v] of vectors.entries()) {
    let step = v.workflow === "Refund.workflow" ? start(v.input) : reconcile(v.input);
    for (const [k, e] of v.steps.entries()) {
      assert.deepEqual(step, e.step, `vector ${i}, step ${k}`);
      if (e.response === null) {
        assert.equal(k, v.steps.length - 1, `vector ${i}`);
        break;
      }
      if (step.tag !== "await") assert.fail(`vector ${i}, step ${k} is done, but Lean has a response to it`);
      step = resume(step.state, e.response);
    }
  }
});
