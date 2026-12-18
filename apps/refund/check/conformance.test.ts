// The generated TypeScript against Lean's own runs (vectors/refund.json,
// computed by vectors/Vectors.lean): fed the same responses, the generated
// workflow takes the same steps. The runs go through the generated trace
// trace (workflowTrace), so this also checks that it writes exactly the trace
// Lean writes.
//
// The expected text is Lean's raw line, byte for byte (as the Go, Java and
// Rust checks compare it): never a re-encoding of the parsed value, which
// would hide a byte difference in key order, escape style or number form.
// Each field's raw bytes are read from the line without parsing them; the
// input and response spans are handed to the generated decoders as text.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { type Except, decodeRefundRequest, decodeResponse, workflowNext, workflowStart, workflowTrace } from "../gen/ts/Refund/Workflow.ts";

const rawText = readFileSync(new URL("../vectors/refund.json", import.meta.url), "utf8");
const lines = rawText.split("\n").map((l) => l.endsWith(",") ? l.slice(0, -1) : l).filter((l) => l.startsWith("{"));

function skipWs(s: string, i: number): number {
  while (i < s.length && " \t\r\n".includes(s[i] as string)) i++;
  return i;
}
function stringEnd(s: string, i: number): number {
  let j = i + 1;
  while (s[j] !== '"') j += s[j] === "\\" ? 2 : 1;
  return j + 1;
}
function valueEnd(s: string, i: number): number {
  if (s[i] === '"') return stringEnd(s, i);
  if (s[i] !== "{" && s[i] !== "[") {
    let j = i;
    while (j < s.length && !",}] \t\r\n".includes(s[j] as string)) j++;
    return j;
  }
  let depth = 0;
  let j = i;
  while (j < s.length) {
    const c = s[j] as string;
    if (c === '"') j = stringEnd(s, j);
    else {
      if (c === "{" || c === "[") depth++;
      if (c === "}" || c === "]") depth--;
      j++;
      if (depth === 0) return j;
    }
  }
  return j;
}
/** Members of a JSON object/array as [key, raw value] pairs (key "" in an array). */
function members(s: string): [string, string][] {
  const obj = s[0] === "{";
  const end = s.length - 1;
  const out: [string, string][] = [];
  let i = 1;
  for (;;) {
    i = skipWs(s, i);
    if (i >= end) break;
    let key = "";
    if (obj) {
      const ke = stringEnd(s, i);
      key = s.slice(i + 1, ke - 1);
      i = skipWs(s, ke);
      assert.equal(s[i], ":");
      i = skipWs(s, i + 1);
    }
    const ve = valueEnd(s, i);
    out.push([key, s.slice(i, ve)]);
    i = skipWs(s, ve);
    if (i < end && s[i] === ",") i++;
  }
  return out;
}
function field(s: string, key: string): string {
  const m = members(s).find(([k]) => k === key);
  assert.ok(m, `no field ${key} in ${s.slice(0, 80)}`);
  return m[1];
}
function elements(s: string): string[] {
  return members(s).map(([, v]) => v);
}

function ok<A>(r: Except<string, A>): A {
  if (r.tag === "error") assert.fail(r.a);
  return r.a;
}

test("the generated workflow takes Lean's steps, and writes Lean's trace", () => {
  assert.ok(lines.length > 40);
  for (const [i, line] of lines.entries()) {
    assert.ok(line.endsWith("}"), `vector ${i} is not one trace on one line`);
    let run = workflowStart(ok(decodeRefundRequest(field(line, "input"))));
    for (const e of elements(field(line, "steps"))) {
      const raw = field(e, "response");
      if (raw === "null") break;
      assert.equal(run.step.tag, "await", `vector ${i}`);
      if (run.step.tag !== "await") break;
      run = workflowNext(run, ok(decodeResponse(raw)));
    }
    assert.equal(workflowTrace(run), line, `vector ${i}`);
  }
});

// Was "resume before start is an error": a run can only come from workflowStart
// now. What is left to check is a run that is done: it stays as it is.
test("a response to a run that is done changes nothing", () => {
  const run = workflowStart({ refundId: "re_1", paymentId: "pay_1", amountCents: 0n, reason: "x" });
  assert.equal(run.step.tag, "done");
  assert.deepEqual(workflowNext(run, { tag: "notified" }), run); // the same value (the boundary converts: a copy)
});
