// The conformance harness: does a host deliver only the faults its kit
// declares? It runs the host (host.ts) and feeds every host event, as it
// happens, to the monitor leanto generated from Examples/RaftKit.lean
// (`Audit.step`), which counts the faults the host committed, reports the
// first one the declared set forbids, and the first safety violation of the
// run (two leaders in a term, committed logs that disagree).
//
// A run that conforms is a run of the environment the proofs cover
// (Proofs/RaftKit.lean); the harness only sees the schedules it runs, so
// conformance on many seeds is evidence, not proof.
import {
  type Audit, type Faults, type HostEvent, Audit_conforms, Audit_init, Audit_observed, Audit_step,
  Fault_assumption, Faults_names,
} from "../gen/Examples/RaftKit.ts";
import { type HostConfig, runHost } from "./host.ts";

export interface Conformance {
  readonly audit: Audit;
  readonly conforms: boolean;
  /** Faults the host committed, by name, with how often. */
  readonly observed: ReadonlyMap<string, number>;
  readonly events: readonly HostEvent[];
}

/** Run the host under `cfg` and audit it against `declared`. */
export function check(declared: Faults, cfg: HostConfig): Conformance {
  let audit = Audit_init(declared, BigInt(cfg.size));
  const { events } = runHost(cfg, (e) => { audit = Audit_step(audit, e); });
  const observed = new Map(Audit_observed(audit).map(([k, n]) => [k, Number(n)] as const));
  return { audit, conforms: Audit_conforms(audit), observed, events };
}

/** A report in words: the declared faults, what the host did, the first
 * violation with the events around it, and the safety outcome. */
export function describe(declared: Faults, c: Conformance): string {
  const lines = [`declared faults: ${Faults_names(declared).join(", ") || "none"}`];
  lines.push(`host committed: ${[...c.observed].map(([k, n]) => `${k} ×${n}`).join(", ") || "no faults"}` +
    ` (${c.events.length} events)`);
  const v = c.audit.violation;
  if (v === null) lines.push("conforms: every fault the host committed is declared");
  else {
    lines.push(`VIOLATION at event ${v.index}: ${v.fault}: ${v.detail}`);
    lines.push(`  the kit assumes: ${Fault_assumption(v.fault)}`);
  }
  const b = c.audit.broken;
  lines.push(b === null ? "safety: no violation in this run"
    : `SAFETY broken at event ${b[0]}: ${b[1]}`);
  return lines.join("\n");
}
