import { unusedLet, oneBranch } from "./tests/fixtures/small/Fixtures/CallbacksDead.ts";

// recording versions of the functions of Answers.lean; the same lines
let log: string[] = [];
const f = (x: bigint): bigint => { log.push(`f ${x}`); return 3n * x + 1n; };
const h = (a: bigint, b: bigint): bigint => { log.push(`h ${a} ${b}`); return 10n * a + b; };
const p = (x: bigint): boolean => { log.push(`p ${x}`); return x % 2n === 0n; };
const report = (what: string, value: string): void => { console.log(`${what} ${value} | ${log.join("; ")}`); log = []; };
report("unusedLet small", `${unusedLet(f, 4n)}`);
report("unusedLet large", `${unusedLet(f, 8n)}`);
report("oneBranch even", `${oneBranch(p, f, 2n)}`);
report("oneBranch odd", `${oneBranch(p, f, 3n)}`);
