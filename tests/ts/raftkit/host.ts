// A Raft host: the part of an app that leanto does not generate. It runs the
// generated protocol (`step`, from Examples/Raft.lean) on a simulated network
// that injects faults, keeps each node's persistent state in a storage layer,
// and crashes and restarts nodes. Everything the host does at its own
// interfaces (calling `step`, writing storage, the network's send and
// receive, restarts) is recorded as a `HostEvent` for the conformance
// harness (harness.ts), which audits it with the generated monitor.
//
// `HostBugs` are deliberate mistakes a real host could make; the harness
// must catch each one.
import { type Event, type Node, type Packet, Node_init, step } from "../gen/Examples/Raft.ts";
import {
  type HostEvent, type Persistent, Raft_Node_persistent, Raft_Node_recover,
} from "../gen/Examples/RaftKit.ts";

/** What the simulated network and scheduler do. Percentages are per
 * scheduler step, or per delivery for `dropPct`, `dupPct`. */
export interface HostConfig {
  readonly size: number;
  readonly steps: number;
  readonly seed: number;
  readonly timeoutPct: number;
  readonly heartbeatPct: number;
  readonly clientPct: number;
  readonly crashPct: number;
  readonly partitionPct: number;
  /** A delivered packet is lost instead. */
  readonly dropPct: number;
  /** A delivered packet stays in the network to arrive again. */
  readonly dupPct: number;
  /** Deliver any packet in flight; otherwise each link is FIFO. */
  readonly reorder: boolean;
  /** At the end, deliver everything still in flight (with no faults), then
   * declare the network quiesced. */
  readonly drain: boolean;
  readonly bugs?: HostBugs;
}

/** Mistakes a host could make. */
export interface HostBugs {
  /** Percentage of deliveries routed to a random other node. */
  readonly misdeliverPct?: number;
  /** Percentage of deliveries whose term is bumped in transit. */
  readonly corruptPct?: number;
  /** Write persistent state after sending a step's packets (write-behind):
   * a crash before the next step loses that write. */
  readonly sendBeforeStore?: boolean;
  /** Storage that does not persist this field (comes back as initial). */
  readonly forgetTerm?: boolean;
  readonly forgetVote?: boolean;
  readonly forgetLog?: boolean;
}

/** A small seeded generator (mulberry32): the host's own randomness. */
export class Rng {
  private s: number;
  constructor(seed: number) { this.s = seed >>> 0; }
  next(): number {
    this.s = (this.s + 0x6d2b79f5) >>> 0;
    let t = this.s;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  }
  int(n: number): number { return Math.floor(this.next() * n); }
  pct(p: number): boolean { return this.next() * 100 < p; }
}

interface Envelope { readonly id: bigint; readonly packet: Packet }

/** Durable storage, one record per node. */
class Storage {
  private readonly rows = new Map<number, Persistent>();
  private readonly bugs: HostBugs;
  private readonly record: (e: HostEvent) => void;
  constructor(bugs: HostBugs, record: (e: HostEvent) => void) { this.bugs = bugs; this.record = record; }
  write(i: number, p: Persistent): void {
    const kept: Persistent = {
      currentTerm: this.bugs.forgetTerm ? 0n : p.currentTerm,
      votedFor: this.bugs.forgetVote ? null : p.votedFor,
      log: this.bugs.forgetLog ? [] : p.log,
    };
    this.rows.set(i, kept);
    // the harness records what the store was asked to keep; what it gives
    // back on a restart is recorded there
    this.record({ tag: "stored", node: BigInt(i), state: p });
  }
  read(i: number): Persistent {
    return this.rows.get(i) ?? { currentTerm: 0n, votedFor: null, log: [] };
  }
}

/** The fault-injecting network: packets in flight, as envelopes with the
 * transmission id the harness assigned. */
class Network {
  inflight: Envelope[] = [];
  side: boolean[];
  healAt = 0;
  private nextId = 0n;
  private readonly record: (e: HostEvent) => void;
  constructor(size: number, record: (e: HostEvent) => void) {
    this.record = record;
    this.side = Array.from({ length: size }, () => false);
  }
  send(from: number, p: Packet): void {
    const id = this.nextId++;
    this.record({ tag: "sent", id, node: BigInt(from), packet: p });
    this.inflight.push({ id, packet: p });
  }
  /** Indices of the envelopes that can be delivered next. */
  candidates(reorder: boolean): number[] {
    if (reorder) return this.inflight.map((_, k) => k);
    const seen = new Set<string>();
    const out: number[] = [];
    this.inflight.forEach((e, k) => {
      const link = `${e.packet.src}>${e.packet.dst}`;
      if (!seen.has(link)) { seen.add(link); out.push(k); }
    });
    return out;
  }
}

export interface HostRun {
  readonly events: HostEvent[];
  readonly nodes: readonly Node[];
}

/** Run a cluster under `cfg`; `record` sees every host event as it happens. */
export function runHost(cfg: HostConfig, record?: (e: HostEvent) => void): HostRun {
  const events: HostEvent[] = [];
  const rec = (e: HostEvent): void => { events.push(e); record?.(e); };
  const bugs = cfg.bugs ?? {};
  const rng = new Rng(cfg.seed);
  const ids = Array.from({ length: cfg.size }, (_, i) => BigInt(i));
  const nodes: Node[] = ids.map((i) => Node_init(i, ids.filter((j) => j !== i)));
  const storage = new Storage(bugs, rec);
  const net = new Network(cfg.size, rec);
  const pendingWrite = new Map<number, Persistent>();
  ids.forEach((_, i) => storage.write(i, Raft_Node_persistent(nodes[i]!)));

  function handle(i: number, e: Event): void {
    const w = pendingWrite.get(i);
    if (w !== undefined) { storage.write(i, w); pendingWrite.delete(i); }
    const [n, out] = step(nodes[i]!, e);
    nodes[i] = n;
    rec({ tag: "stepped", node: BigInt(i), state: Raft_Node_persistent(n), leader: n.role === "leader",
      commit: n.commitIndex, outbox: out });
    if (bugs.sendBeforeStore) {
      for (const p of out) net.send(i, p);
      pendingWrite.set(i, Raft_Node_persistent(n));
    } else {
      storage.write(i, Raft_Node_persistent(n));
      for (const p of out) net.send(i, p);
    }
  }

  function crash(i: number): void {
    pendingWrite.delete(i); // a write-behind not yet flushed is lost
    const n = nodes[i]!;
    const p = storage.read(i);
    rec({ tag: "restarted", node: BigInt(i), state: p });
    nodes[i] = Raft_Node_recover(n.id, n.peers, p);
  }

  function deliverOne(faults: boolean): void {
    const cands = net.candidates(cfg.reorder);
    if (cands.length === 0) return;
    const k = cands[rng.int(cands.length)]!;
    const env = net.inflight[k]!;
    const p = env.packet;
    const cut = net.side[Number(p.src)] !== net.side[Number(p.dst)];
    if (faults && (cut || rng.pct(cfg.dropPct))) { net.inflight.splice(k, 1); return; }
    if (!(faults && rng.pct(cfg.dupPct))) net.inflight.splice(k, 1);
    let to = Number(p.dst);
    let packet = p;
    if (faults && bugs.misdeliverPct !== undefined && rng.pct(bugs.misdeliverPct)) {
      to = (to + 1 + rng.int(cfg.size - 1)) % cfg.size;
    }
    if (faults && bugs.corruptPct !== undefined && rng.pct(bugs.corruptPct)) {
      packet = { ...p, msg: { ...p.msg, term: p.msg.term + 1n } };
    }
    rec({ tag: "delivered", id: env.id, node: BigInt(to), packet });
    handle(to, { tag: "recv", p: packet });
  }

  for (let s = 1; s <= cfg.steps; s++) {
    if (net.healAt === s) net.side = net.side.map(() => false);
    const r = rng.int(100);
    const node = rng.int(cfg.size);
    let t = cfg.timeoutPct;
    if (r < t) { handle(node, { tag: "electionTimeout" }); continue; }
    t += cfg.heartbeatPct;
    if (r < t) { for (let i = 0; i < cfg.size; i++) handle(i, { tag: "heartbeat" }); continue; }
    t += cfg.clientPct;
    if (r < t) {
      const leader = nodes.findIndex((n) => n.role === "leader");
      if (leader >= 0) handle(leader, { tag: "clientRequest", cmd: `c${s}` });
      continue;
    }
    t += cfg.crashPct;
    if (r < t) { crash(node); continue; }
    t += cfg.partitionPct;
    if (r < t) {
      if (net.healAt <= s) {
        net.side = net.side.map(() => rng.pct(50));
        net.healAt = s + 20 + rng.int(80);
      }
      continue;
    }
    deliverOne(true);
  }
  if (cfg.drain) {
    net.side = net.side.map(() => false);
    for (let k = 0; k < 100000 && net.inflight.length > 0; k++) deliverOne(false);
    rec({ tag: "quiesced" });
  }
  return { events, nodes };
}
