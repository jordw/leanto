import { combine, iterate, label, pick, shift, sumMapped, twice } from "./tests/fixtures/small/Fixtures/Callbacks.ts";

// the functions of CallbacksCheck, each counting its calls; the same lines as Answers.lean
let calls = 0;
const f = (x: bigint): bigint => { calls++; return 3n * x + 1n; };
const g = (a: bigint, b: bigint): bigint => { calls++; return 10n * a + b; };
const even = (x: bigint): boolean => { calls++; return x % 2n === 0n; };
const name = (n: bigint): string => { calls++; return `n${n}`; };
const neg = (x: bigint): bigint => { calls++; return 7n - x; };
const report = (what: string, value: string): void => { console.log(`${what} ${value} calls ${calls}`); calls = 0; };

report("twice", `${twice(f, 5n)}`);
report("combine", `${combine(g, 2n, 3n)}`);
report("pick", `${pick(even, 4n, 7n)}${pick(even, 5n, 7n)}`);
report("label", label(name, 12n));
report("sumMapped", `${sumMapped(f, [1n, 2n, 3n, 4n])}`);
report("iterate", `${iterate(f, 4n, 1n)}`);
report("shift", shift(neg, "v=", 10n));
report("shift negative", shift(neg, "v=", 30n));
