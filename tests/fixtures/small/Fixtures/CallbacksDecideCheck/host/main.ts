import { atLeast, count, same, within } from "./tests/fixtures/small/Fixtures/CallbacksDecide.ts";

// the functions of Answers.lean, each counting its calls; the same lines
let calls = 0;
const score = (x: bigint): bigint => { calls++; return 3n * x + 1n; };
const name = (n: bigint): string => { calls++; return `n${n}`; };
const report = (what: string, value: unknown): void => { console.log(`${what} ${value} calls ${calls}`); calls = 0; };

report("atLeast", atLeast(score, 10n, 3n));
report("atLeast not", atLeast(score, 11n, 3n));
report("within", within(score, 4n, 9n, 1n, 3n));
report("within not", within(score, 5n, 9n, 1n, 3n));
report("same", same(name, 12n, "n12"));
report("same not", same(name, 12n, "n1"));
report("count", count(score, 5n, [1n, 2n, 3n, 4n]));
