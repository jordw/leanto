// What isn't of an argument's type is refused, by the function's and the argument's name; what is of it is let through.
import * as api from "./ts/tests/fixtures/machine/Refuses.ts";

const line = { sku: "a", qty: 1n, note: null };
const node = (key: unknown, val: unknown, left: unknown = null, right: unknown = null, size: unknown = 1n) => ({ size, key, val, left, right });
// by function: what is of the type, and what isn't. (undefined, null, {} and others are tried on each, below.)
const cases: Record<string, [unknown[], unknown[]]> = {
  onNat: [[0n, 5n, 1n << 80n], [-1n, 5, "5", true, 1.5]],
  onInt: [[0n, -5n], [5, "5", NaN]],
  onBool: [[true, false], [0, 1, "true", 1n]],
  onStr: [["", "aé😀"], ["\ud800", "a\udc00b", 5, 5n, ["a"], new String("a")]],
  onChar: [[0, 0x10ffff, 0xe000], [-1, 0xd800, 0xdfff, 0x110000, 1.5, NaN, Infinity, 5n, "a"]],
  onU8: [[0, 255], [256, -1, 0.5, 5n, "5"]],
  onU64: [[0n, (1n << 64n) - 1n], [1n << 64n, -1n, 5]],
  onReason: [["broken", "late"], ["fraud", "", "Broken", 0, { tag: "late" }]],
  onLine: [[line, { ...line, note: "x" }, { ...line, more: 1 }],
    [{ sku: "a", qty: 1n }, { ...line, qty: 1 }, { ...line, qty: -1n }, { ...line, note: 5 }, { ...line, sku: undefined }, [line], "line"]],
  onAction: [[{ tag: "nothing" }, { tag: "refund", cents: 5n, reason: "late" }, { tag: "send", to: ["a", 1], lines: [] }, { tag: "send", to: ["a", 1], lines: [line, line] }],
    [{ tag: "refund" }, { tag: "refund", cents: 5n, reason: "fraud" }, { tag: "refund", cents: 5, reason: "late" }, { tag: "other" }, { cents: 5n, reason: "late" }, "nothing",
      { tag: "send", to: ["a", 256], lines: [] }, { tag: "send", to: ["a"], lines: [] }, { tag: "send", to: ["a", 1, 2], lines: [] }, { tag: "send", to: ["a", 1], lines: null },
      { tag: "send", to: ["a", 1], lines: [line, { ...line, qty: "1" }] }]],
  onOption: [[null, 5n], [5, "null", -1n]],
  onOptions: [[null, { val: null }, { val: 5n }], [5n, { val: 5 }, { value: 5n }]],
  onPair: [[[1n, "late"]], [[1n], [1n, "late", 0], ["late", 1n], { 0: 1n, 1: "late", length: 2 }]],
  onArray: [[[], ["late", "broken"]], [["late", "fraud"], [undefined], Array(1), { length: 0 }, "late"]],
  onList: [[[], [[]], [[1n], [2n, 3n]]], [[1n], [[1]], [[1n], null], [[1n, undefined]]]],
  onMap: [[null, node(1n, "late"), node(2n, "late", node(1n, "broken"), null, 2n)],
    [new Map(), node("1", "late"), node(1n, "fraud"), node(2n, "late", node(1n, "fraud"), null, 2n), node(2n, "late", 5), node(1n, "late", null, null, 1)]],
  onFunction: [[(x: bigint) => x], ["f", 5n]],
};
const nothing: unknown[] = [undefined, null, {}, [], NaN, Symbol("s"), Object.create(null)];
let wrong = 0, let_ = 0, refused = 0;
const bad = (s: string) => { console.log(s); wrong++; };
const show = (v: unknown) => { try { return JSON.stringify(v, (_, x) => typeof x === "bigint" ? `${x}n` : x); } catch { return "?"; } };
for (const [name, [good, not]] of Object.entries(cases)) {
  const f = (api as any)[name];
  for (const v of good) { try { f(v); let_++; } catch (e) { bad(`${name}(${show(v)}): refused: ${e}`); } }
  for (const v of [...not, ...nothing.filter((v) => !good.some((g) => show(g) === show(v)))]) {
    try { bad(`${name}(${show(v)}): let through, and gave ${show(f(v))}`); }
    catch (e) {
      if (e instanceof TypeError && e.message.startsWith(`${name}: x: expected `)) refused++; else bad(`${name}(${show(v)}): another error: ${e}`);
    }
  }
}
// each argument by its name; and a long array and a deep list are no problem
try { (api as any).onTwo(1n, "fraud"); bad("onTwo: let through"); }
catch (e) { if ((e as Error).message !== 'onTwo: y: expected one of "broken", "late", got string: "fraud"') bad(`onTwo: ${e}`); }
if (api.onArray(Array(300000).fill("late")) !== 300000n || api.onList(Array(300000).fill([1n])) !== 300000n) bad("a long array");
for (const n of Object.keys(api)) if (!n.endsWith("Core") && !(n in cases) && n !== "onTwo") bad(`no case for ${n}`);
console.log(`refuses: ts: ${let_} let through, ${refused} refused`);
if (wrong > 0) process.exit(1);
