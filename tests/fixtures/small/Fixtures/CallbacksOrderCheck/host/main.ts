import { andOrder, argOrder, condOrder, filterCount, foldFirsts, foldTwice, foldrOrder, ifOrder, letOrder, mapSum, matchOrder, nested, orOrder, recList, spec, sumOrder, viaBranch } from "./tests/fixtures/small/Fixtures/CallbacksOrder.ts";

// recording versions of the functions of Answers.lean; the same lines
let log: string[] = [];
const f = (x: bigint): bigint => { log.push(`f ${x}`); return 3n * x + 1n; };
const h = (a: bigint, b: bigint): bigint => { log.push(`h ${a} ${b}`); return 10n * a + b; };
const p = (x: bigint): boolean => { log.push(`p ${x}`); return x % 2n === 0n; };
const report = (what: string, value: string): void => { console.log(`${what} ${value} | ${log.join("; ")}`); log = []; };

report("argOrder", `${argOrder(f, h, 1n, 2n)}`);
report("sumOrder", `${sumOrder(f, 1n, 2n)}`);
report("andOrder 0 1", `${andOrder(p, 0n, 1n)}`);
report("andOrder 1 0", `${andOrder(p, 1n, 0n)}`);
report("orOrder 0 1", `${orOrder(p, 0n, 1n)}`);
report("orOrder 1 0", `${orOrder(p, 1n, 0n)}`);
report("ifOrder 2", `${ifOrder(p, f, 2n)}`);
report("ifOrder 3", `${ifOrder(p, f, 3n)}`);
report("condOrder 2 4", `${condOrder(p, f, 2n, 4n)}`);
report("condOrder 2 3", `${condOrder(p, f, 2n, 3n)}`);
report("condOrder 1 4", `${condOrder(p, f, 1n, 4n)}`);
report("matchOrder succ", `${matchOrder(f, 5n)}`);
report("matchOrder zero", `${matchOrder(f, 0n)}`);
report("letOrder", `${letOrder(f, 1n, 2n)}`);
report("nested", `${nested(f, h, 1n, 2n)}`);
report("mapSum", `${mapSum(f, [1n, 2n, 3n])}`);
report("foldrOrder", `${foldrOrder(h, [1n, 2n, 3n])}`);
report("foldTwice", `${foldTwice(h, [1n, 2n, 3n])}`);
report("foldFirsts", `${foldFirsts(f, [1n, 2n, 3n])}`);
report("filterCount", `${filterCount(p, [1n, 2n, 3n, 4n])}`);
report("recList", `${recList(f, [1n, 2n, 3n])}`);
report("spec", `${spec(f, 1n)}`);
report("viaBranch even", `${viaBranch(p, f, 2n)}`);
report("viaBranch odd", `${viaBranch(p, f, 3n)}`);
