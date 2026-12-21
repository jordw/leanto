import { advance, begin, encodeStep, encodeTrailOfListNat, encodeTrailOfNat, extend, finish, rowsOf, startTrail, trailRows, trailSum } from "./tests/fixtures/small/Fixtures/HostTwins.ts";
import type { Step, Trail } from "./tests/fixtures/small/Fixtures/HostTwins.ts";

const ns = (xs: readonly (bigint | string)[]): string => xs.join(",");
const renderTrail = (t: Trail<bigint>): string => `${t.label}|${ns(t.seen)}|${t.best === null ? "-" : t.best}`;
const renderRows = (t: Trail<readonly bigint[]>): string => `${t.label}|${t.seen.map(ns).join(";")}`;
const renderStep = (s: Step<readonly string[], bigint, readonly bigint[]>): string =>
  s.tag === "await" ? `await [${s.state.join(",")}] ${s.request}` : `done [${ns(s.result)}]`;

const t = extend(startTrail("x", [1n, 2n, 3n]), 10n);
console.log(String(trailSum(t)));
console.log(renderTrail(t));
console.log(String(trailSum({ label: "h", seen: [7n, 8n], best: null })));
console.log(String(trailRows(rowsOf([4n, 5n]))));
console.log(renderRows(rowsOf([4n, 5n])));
console.log(String(trailRows({ label: "ab", seen: [[1n], [2n, 3n]], best: null })));
const b = begin(["p", "q"]);
console.log(renderStep(b));
console.log(renderStep(advance(b, 9n)));
console.log(ns(finish(advance(b, 9n))));
console.log(renderStep(advance({ tag: "done", result: [5n] }, 3n)));
console.log(renderStep(begin([])));
console.log(ns(finish({ tag: "done", result: [1n, 2n] })));
console.log(encodeTrailOfNat(t));
console.log(encodeStep(advance(b, 9n)));
console.log(encodeTrailOfListNat(rowsOf([4n, 5n])));
