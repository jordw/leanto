// Replays every suite of Fixtures.Replay (Fixtures/Replay/*.lean): each case
// runs in the generated code and must give the string Lean gave
// (tests/vectors/replay.json, from tests/vectors/Replay.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { suites } from "./gen/Fixtures/Replay/All.ts";

interface Row { suite: string; case: string; result: string }

const rows: Row[] = JSON.parse(readFileSync(new URL("../vectors/replay.json", import.meta.url), "utf8"));
const all = suites();

test("the suites are Lean's", () => {
  assert.deepEqual(all.map((s) => s.name), [...new Set(rows.map((r) => r.suite))]);
});

for (const suite of all) {
  test(`suite ${suite.name}: every case gives Lean's result`, () => {
    const want = rows.filter((r) => r.suite === suite.name);
    const failures: string[] = [];
    suite.cases.forEach((c, i) => {
      let got: string;
      try {
        got = c.run(undefined);
      } catch (e) {
        got = `threw ${String(e)}`;
      }
      const w = want[i];
      if (w === undefined || w.case !== c.name || w.result !== got) {
        failures.push(`${c.name}: got ${got}; Lean: ${w === undefined ? "no case" : `${w.case} = ${w.result}`}`);
      }
    });
    assert.deepEqual(failures, []);
    assert.equal(suite.cases.length, want.length);
  });
}
