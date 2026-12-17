// The generated TypeScript against Lean's own runs (vectors/consent.json,
// computed by vectors/Vectors.lean): fed the same responses, the generated
// workflow takes the same steps, and its recorder writes Lean's trace text.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import type { Except } from "../gen/ts/Examples/Consent.ts";
import { decodeConsentRequest, decodeResponse, encodeResponse, workflowNext, workflowStart, workflowTrace } from "../gen/ts/Examples/Consent.ts";

// decodeT takes JSON text and returns an Except instead of throwing.
function ok<A>(r: Except<string, A>, where: string): A {
  assert.equal(r.tag, "ok", `${where}: ${r.tag === "error" ? r.a : ""}`);
  return (r as { tag: "ok"; a: A }).a;
}

interface Vector {
  readonly workflow: string;
  readonly input: unknown;
  readonly steps: readonly { readonly step: unknown; readonly response: unknown }[];
}

const vectors = JSON.parse(readFileSync(new URL("../vectors/consent.json", import.meta.url), "utf8")) as Vector[];

test("the generated workflow takes Lean's steps, and records Lean's trace", () => {
  assert.ok(vectors.length >= 8);
  for (const [i, v] of vectors.entries()) {
    let run = workflowStart(ok(decodeConsentRequest(JSON.stringify(v.input)), `vector ${i}`));
    for (const e of v.steps) {
      if (e.response === null) break;
      assert.equal(run.step.tag, "await", `vector ${i}`);
      if (run.step.tag !== "await") break;
      run = workflowNext(run, ok(decodeResponse(JSON.stringify(e.response)), `vector ${i}`));
    }
    assert.equal(workflowTrace(run), JSON.stringify(v), `vector ${i}`);
  }
});

// Replaces "resume before start is an error": a run is now a value, so there
// is no recorder to misuse. What can go wrong instead is bad JSON input, and
// that comes back as an error value, not a throw.
test("decoding bad text is an error value, not a throw", () => {
  const bad = decodeResponse('{"tag":"nope"}');
  assert.equal(bad.tag, "error");
  assert.equal(decodeResponse("not json").tag, "error");
});

test("a response round-trips through its JSON text", () => {
  const r = ok(decodeResponse('{"tag":"notified"}'), "notified");
  assert.deepEqual(r, { tag: "notified" });
  assert.equal(encodeResponse(r), '{"tag":"notified"}');
});
