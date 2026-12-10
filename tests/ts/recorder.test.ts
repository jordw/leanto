// Fixtures.Recorder (Fixtures/Recorder.lean): the generated trace recorders
// against Lean's own traces (tests/vectors/recorder.json, from
// tests/vectors/Recorder.lean): fed Lean's input and responses, each recorder
// must write Lean's raw line, byte for byte -- escapes (quote, backslash,
// newline, tab, U+0001, non-BMP), Int/Float values, and the boxed
// Option/Unit responses included. The expected text is the raw line Lean
// wrote, never a re-encoding of the parsed value.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import * as rt from "./gen/runtime.ts";
import { EchoInputCodec, TickInputCodec, echoWorkflowRecorder, tickWorkflowRecorder } from "./gen/Fixtures/Recorder.codec.ts";
import type { TickState } from "./gen/Fixtures/Recorder.ts";

const text = readFileSync(new URL("../vectors/recorder.json", import.meta.url), "utf8");
const traces = text.split("\n").map((l) => l.endsWith(",") ? l.slice(0, -1) : l).filter((l) => l.startsWith("{"));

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
  assert.ok(m, `no field ${key} in ${s}`);
  return m[1];
}
function elements(s: string): string[] {
  return members(s).map(([, v]) => v);
}
/** The response inside Lean's boxing (`{"some": …}` for a nullable response). */
function unboxed(raw: string): string {
  return raw.startsWith("{") ? field(raw, "some") : raw;
}

test("recorder traces are Lean's, byte for byte", () => {
  assert.equal(traces.length, 6);
  for (const [i, line] of traces.entries()) {
    const workflow = JSON.parse(field(line, "workflow")) as string;
    const steps = elements(field(line, "steps"));
    if (workflow === "Fixtures.Recorder.echoWorkflow") {
      const run = echoWorkflowRecorder();
      let step = run.start(EchoInputCodec.decode(JSON.parse(field(line, "input"))));
      const opt = rt.optionCodec(rt.stringCodec);
      for (const e of steps) {
        const raw = field(e, "response");
        if (raw === "null") break;
        assert.equal(step.tag, "await", `trace ${i}`);
        if (step.tag !== "await") break;
        step = run.resume(step.state, opt.decode(JSON.parse(unboxed(raw))));
      }
      assert.equal(run.text(), line, `trace ${i}`);
    } else {
      assert.equal(workflow, "Fixtures.Recorder.tickWorkflow", `trace ${i}`);
      const run = tickWorkflowRecorder();
      let step = run.start(TickInputCodec.decode(JSON.parse(field(line, "input"))));
      for (const e of steps) {
        const raw = field(e, "response");
        if (raw === "null") break;
        assert.equal(step.tag, "await", `trace ${i}`);
        if (step.tag !== "await") break;
        const state: TickState = step.state;
        step = run.resume(state, rt.unitCodec.decode(JSON.parse(unboxed(raw))));
      }
      assert.equal(run.text(), line, `trace ${i}`);
    }
  }
});
