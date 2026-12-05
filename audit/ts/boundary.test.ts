// What host code can do to generated code's invariants (probe/Probe/Host.lean).
// Each line: the call, what it returned, and what Lean gives (or why Lean
// cannot be in that state). Nothing here type-checks without a cast or a
// value that TypeScript's structural typing admits; the point is what
// happens at runtime when such a value arrives (JSON.parse, `any`, wider objects).
import * as rt from "./probe/cur/ts/runtime.ts";
import * as H from "./probe/cur/ts/Probe/Host.ts";
import { readFileSync } from "node:fs";
const lean = Object.fromEntries(readFileSync(new URL("./probe/expected/Host.jsonl", import.meta.url), "utf8").trim().split("\n").map((l) => { const c = JSON.parse(l); return [c.f, c.r]; }));
const show = (v: unknown): string => { try { return JSON.stringify(v, (_, x) => typeof x === "bigint" ? `${x}n` : x === undefined ? "<undefined>" : x) ?? "<undefined>"; } catch { return String(v); } };
function row(what: string, f: () => unknown, expected: string) {
  let got: string;
  try { got = show(f()); } catch (e) { got = `THREW ${(e as Error).name}: ${(e as Error).message}`; }
  console.log(`${what}\n    TS:   ${got}\n    Lean: ${expected}`);
}
const k = { x: 1n, y: 2n };
console.log("== maps with object keys");
row("lookup(new Map([[{x:1n,y:2n}, 5n]]), {x:1n,y:2n})   // a host-built Map: compiles, keys compare by identity",
  () => H.lookup(new Map([[{ x: 1n, y: 2n }, 5n]]), k), `${show(lean["lookup"])} (some 5)`);
row("lookupPair(new Map([[[1n, 2n], 'a']]), [1n, 2n])", () => H.lookupPair(new Map([[[1n, 2n] as const, "a"]]), [1n, 2n]), show(lean["lookupPair"]));
row("lookup(rt.mapOf([[{x:1n,y:2n}, 5n]]), {x:1n,y:2n})  // documented way", () => H.lookup(rt.mapOf([[{ x: 1n, y: 2n }, 5n]]), k), show(lean["lookup"]));
const wide = { x: 1n, y: 2n, label: "from a wider host type" };
row("lookup(rt.mapOf([[k, 5n]]), wide)   // wide: {x,y,label}, a legal Pt by structural typing", () => H.lookup(rt.mapOf([[k, 5n]]), wide), show(lean["lookup"]));
row("ptEq(k, wide)   // generated == compares the fields only", () => H.ptEq(k, wide), "true");
row("bump(bump(new Map(), wide), k).get(k)   // a key with an extra field is a different key", () => { const m = H.bump(H.bump(new Map(), wide), k); return [m.size, m.get(k) ?? null]; }, "[1, 2] (one key, count 2)");
console.log("== number where bigint is expected (JSON.parse without a codec, any)");
const nk = JSON.parse('{"x":1,"y":2}');
row("lookup(rt.mapOf([[k, 5n]]), {x:1,y:2})", () => H.lookup(rt.mapOf([[k, 5n]]), nk), show(lean["lookup"]));
row("ptEq({x:1,y:2}, {x:1n,y:2n})", () => H.ptEq(nk, k), "true");
row("dec(5)   // a number goes in, a number comes out", () => { const r: unknown = H.dec(5 as any); return [r, typeof r]; }, '4 (a Nat)');
row("isZero(0)", () => H.isZero(0 as any), "true");
row("total([1, 2])", () => H.total([1, 2] as any), "3");
console.log("== invalid union and enum values");
row("area({tag:'triangle', r: 2n})", () => H.area({ tag: "triangle", r: 2n } as any), "(no such value in Lean)");
row("area({tag:'circle'})   // missing field", () => H.area({ tag: "circle" } as any), "(no such value in Lean)");
console.log("== strings that are not Lean strings (lone surrogates; e.g. s.slice(0, k) cutting a pair)");
const cut = "😀".slice(0, 1);
row("len('😀'.slice(0, 1))", () => H.len(cut), "(no such String in Lean; String.fromUTF8 rejects it)");
row("chars('a' + lone + 'b')", () => H.chars("a" + cut + "b"), "(no such String)");
row("rt.stringCodec.encode(lone) then decode", () => rt.stringCodec.decode(JSON.parse(JSON.stringify(rt.stringCodec.encode(cut)))), "DecodeError (the codec rejects what generated code accepted)");
console.log("== UIntN out of range");
row("u8inc(300n)", () => H.u8inc(300n), "(no UInt8 is 300)");
row("u8le(256n, 1n)", () => H.u8le(256n, 1n), "(no UInt8 is 256)");
console.log("== aliasing: results share the host's arrays");
row("const xs = [1n]; const r = keep(xs); xs.push(2n); r   // (xs, xs.length) no longer agree", () => { const xs = [1n]; const r = H.keep(xs); xs.push(2n); return r; }, "([1], 1) whatever the host does later");
row("Object.isFrozen(keep([1n])[0])", () => Object.isFrozen(H.keep([1n])), "(readonly is compile-time only)");
