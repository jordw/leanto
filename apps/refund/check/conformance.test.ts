// The generated TypeScript against Lean's own runs (vectors/refund.json,
// computed by vectors/Vectors.lean): fed the same responses, the generated
// workflow takes the same steps. The runs go through the generated trace
// recorder, so this also checks that it records exactly the trace Lean writes.
//
// The expected text is Lean's raw line, byte for byte (as the Go, Java and
// Rust checks compare it): never a re-encoding of the parsed value, which
// would hide a byte difference in key order, escape style or number form.
// Each field's raw bytes are read from the line without parsing them; only
// the input and response spans are parsed, to decode values through the
// generated codecs.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { RefundRequestCodec, ResponseCodec, workflowRecorder } from "../gen/ts/Refund/Workflow.codec.ts";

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

test("the generated workflow takes Lean's steps, and records Lean's trace", () => {
  assert.ok(lines.length > 40);
  for (const [i, line] of lines.entries()) {
    assert.ok(line.endsWith("}"), `vector ${i} is not one trace on one line`);
    const run = workflowRecorder();
    let step = run.start(RefundRequestCodec.decode(JSON.parse(field(line, "input"))));
    for (const e of elements(field(line, "steps"))) {
      const raw = field(e, "response");
      if (raw === "null") break;
      assert.equal(step.tag, "await", `vector ${i}`);
      if (step.tag !== "await") break;
      step = run.resume(step.state, ResponseCodec.decode(JSON.parse(raw)));
    }
    assert.equal(run.text(), line, `vector ${i}`);
  }
});

test("resume before start is an error", () => {
  assert.throws(() => workflowRecorder().resume(undefined as never, { tag: "notified" }), /resume before start/);
});
