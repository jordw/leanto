// Run the conformance harness from the command line:
//   node tests/ts/raftkit/run.ts [--host correct|<bug>] [--declare spec|none|spec+<fault>,...]
//                                [--seeds N] [--steps N] [--fifo] [--reliable]
// bugs: misdeliver, corrupt, sendBeforeStore, forgetTerm, forgetVote, forgetLog.
// Prints, for each seed until the first non-conforming one, what the host
// did and whether it stayed within the declared faults (harness.ts).
import { type Faults, type Fault, Fault_all, Faults_none, Faults_set, Faults_spec } from "../gen/Examples/RaftKit.ts";
import { check, describe } from "./harness.ts";
import type { HostBugs, HostConfig } from "./host.ts";

const args = process.argv.slice(2);
const opt = (k: string, d: string): string => {
  const i = args.indexOf(k);
  return i >= 0 && i + 1 < args.length ? args[i + 1]! : d;
};

export function declaration(text: string): Faults {
  const [base, ...more] = text.split("+");
  let f = base === "none" ? Faults_none() : Faults_spec();
  for (const k of more.join("+").split(",").filter((s) => s !== "")) {
    if (!(Fault_all() as readonly string[]).includes(k)) throw new Error(`unknown fault ${k}`);
    f = Faults_set(f, k as Fault, true);
  }
  return f;
}

export const bugs: Record<string, HostBugs> = {
  correct: {},
  misdeliver: { misdeliverPct: 2 },
  corrupt: { corruptPct: 2 },
  sendBeforeStore: { sendBeforeStore: true },
  forgetTerm: { forgetTerm: true },
  forgetVote: { forgetVote: true },
  forgetLog: { forgetLog: true },
};

if (import.meta.url === `file://${process.argv[1]}`) {
  const host = opt("--host", "correct");
  if (bugs[host] === undefined) throw new Error(`unknown host ${host}; known: ${Object.keys(bugs).join(", ")}`);
  const declared = declaration(opt("--declare", "spec"));
  const reliable = args.includes("--reliable");
  const base: HostConfig = {
    size: 5, steps: Number(opt("--steps", "600")), seed: 0, timeoutPct: 3, heartbeatPct: 8, clientPct: 5,
    crashPct: reliable ? 0 : 2, partitionPct: reliable ? 0 : 1, dropPct: reliable ? 0 : 10,
    dupPct: reliable ? 0 : 5, reorder: !args.includes("--fifo"), drain: true, bugs: bugs[host] ?? {},
  };
  const seeds = Number(opt("--seeds", "20"));
  let ok = 0;
  for (let seed = 1; seed <= seeds; seed++) {
    const c = check(declared, { ...base, seed });
    if (c.conforms) {
      ok++;
      if (seed === seeds) console.log(`host ${host}, seed ${seed}:\n${describe(declared, c)}\n`);
      continue;
    }
    console.log(`host ${host}, seed ${seed}:\n${describe(declared, c)}\n`);
    break;
  }
  console.log(`${ok} of ${seeds} seeds conform${ok < seeds ? " (stopped at the first that does not)" : ""}`);
  process.exitCode = ok === seeds ? 0 : 1;
}
