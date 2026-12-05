// The Raft assumption kit's host side (docs/assumptions.md): the monitor
// generated from Examples/RaftKit.lean must audit Lean's traces exactly as
// Lean does (tests/vectors/raftkit.json), and the conformance harness
// (raftkit/harness.ts) must pass a correct host and catch each buggy one with
// the assumption it breaks.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import {
  type Fault, type Faults, Audit_conforms, Audit_observed, Faults_none, Faults_set, Faults_spec, audit,
} from "./gen/Examples/RaftKit.ts";
import { HostEventCodec } from "./gen/Examples/RaftKit.codec.ts";
import { check } from "./raftkit/harness.ts";
import type { HostBugs, HostConfig } from "./raftkit/host.ts";

const show = (v: { index: bigint; fault: Fault; detail: string } | null): string =>
  v === null ? "none" : `${v.fault} at event ${v.index}: ${v.detail}`;

interface AuditJson {
  violation: { index: string; fault: string; detail: string } | null;
  observed: [string, string][];
  broken: [string, string] | null;
  conforms: boolean;
}
interface Case { name: string; size: string; trace: unknown[]; audits: Record<string, AuditJson> }

const cases: Case[] = JSON.parse(readFileSync(new URL("../vectors/raftkit.json", import.meta.url), "utf8"));

const declarations: Record<string, Faults> = {
  "spec": Faults_spec(),
  "none": Faults_none(),
  "spec+misdelivery": Faults_set(Faults_spec(), "misdelivery", true),
  "spec+sendBeforeSync": Faults_set(Faults_spec(), "sendBeforeSync", true),
};

test(`the generated monitor audits ${cases.length} Lean traces exactly as Lean does`, () => {
  for (const c of cases) {
    const trace = c.trace.map((j, k) => HostEventCodec.decode(j, `$[${k}]`));
    for (const [d, want] of Object.entries(c.audits)) {
      const a = audit(declarations[d]!, BigInt(c.size), trace);
      const got: AuditJson = {
        violation: a.violation === null ? null
          : { index: String(a.violation.index), fault: a.violation.fault, detail: a.violation.detail },
        observed: Audit_observed(a).map(([k, n]) => [k, String(n)]),
        broken: a.broken === null ? null : [String(a.broken[0]), a.broken[1]],
        conforms: Audit_conforms(a),
      };
      assert.deepEqual(got, want, `${c.name} under ${d}`);
    }
  }
});

/** A chaotic network: loss, duplication, reordering, partitions, crashes. */
const chaos: HostConfig = {
  size: 5, steps: 500, seed: 0, timeoutPct: 3, heartbeatPct: 8, clientPct: 5, crashPct: 2, partitionPct: 1,
  dropPct: 10, dupPct: 5, reorder: true, drain: true,
};

test("a correct host conforms to Faults.spec, commits every fault it allows, and stays safe", () => {
  const total = new Map<string, number>();
  for (let seed = 1; seed <= 25; seed++) {
    const c = check(Faults_spec(), { ...chaos, seed });
    assert.ok(c.conforms, `seed ${seed}: ${show(c.audit.violation)}`);
    assert.equal(c.audit.broken, null, `seed ${seed}`);
    for (const [k, n] of c.observed) total.set(k, (total.get(k) ?? 0) + n);
  }
  // the harness is only as strong as the faults the host really injects
  for (const k of ["loss", "duplication", "reordering", "crash"]) {
    assert.ok((total.get(k) ?? 0) > 0, `the host never committed ${k}`);
  }
});

test("the harness sees what a host delivers beyond a stronger declaration", () => {
  // a reliable FIFO network without crashes commits no fault at all
  const reliable: HostConfig = { ...chaos, crashPct: 0, partitionPct: 0, dropPct: 0, dupPct: 0, reorder: false };
  for (let seed = 1; seed <= 10; seed++) {
    const c = check(Faults_none(), { ...reliable, seed });
    assert.ok(c.conforms, `seed ${seed}: ${show(c.audit.violation)}`);
  }
  // the same network with reordering does not keep "each link is FIFO"
  const c = check(Faults_none(), { ...reliable, reorder: true, seed: 1 });
  assert.equal(c.audit.violation?.fault, "reordering");
  // nor does the chaotic one keep "nodes never crash" / "no loss" etc.
  assert.ok(!check(Faults_none(), { ...chaos, seed: 1 }).conforms);
});

const buggy: [string, HostBugs, Fault][] = [
  ["misdelivering network", { misdeliverPct: 2 }, "misdelivery"],
  ["corrupting network", { corruptPct: 2 }, "forgery"],
  ["write-behind storage", { sendBeforeStore: true }, "sendBeforeSync"],
  ["storage that drops currentTerm", { forgetTerm: true }, "loseTerm"],
  ["storage that drops votedFor", { forgetVote: true }, "loseVote"],
  ["storage that drops the log", { forgetLog: true }, "loseLog"],
];

for (const [what, bugs, fault] of buggy) {
  test(`a host with a ${what} is caught: ${fault}`, () => {
    const c = check(Faults_spec(), { ...chaos, seed: 1, bugs });
    assert.equal(c.audit.violation?.fault, fault, show(c.audit.violation));
    // allowing that fault (and nothing else new) accepts the same run
    const looser = check(Faults_set(Faults_spec(), fault, true), { ...chaos, seed: 1, bugs });
    assert.ok(looser.conforms, show(looser.audit.violation));
  });
}

test("a broken assumption shows up before the safety violation it causes", () => {
  // losing the log on restart breaks state machine safety on some seed
  let found = false;
  for (let seed = 1; seed <= 20 && !found; seed++) {
    const c = check(Faults_spec(), { ...chaos, seed, bugs: { forgetLog: true } });
    if (c.audit.broken === null) continue;
    found = true;
    assert.ok(c.audit.violation !== null && c.audit.violation.index < c.audit.broken[0],
      `seed ${seed}: violation ${show(c.audit.violation)}, broken ${String(c.audit.broken)}`);
  }
  assert.ok(found, "no seed broke safety with a log-dropping store");
});
