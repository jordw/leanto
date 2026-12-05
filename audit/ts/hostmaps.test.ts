// Generated maps (rt PMap) with the host tools apps use on Map values:
// node:assert's deepStrictEqual, structuredClone (postMessage, worker
// threads, IndexedDB), instanceof Map, JSON.stringify.
import assert from "node:assert/strict";
import * as rt from "./probe/cur/ts/runtime.ts";
import * as P from "./probe/cur/ts/Probe/Host.ts";
const a = P.bump(rt.mapEmpty(), { x: 1n, y: 2n });
const b = P.bump(P.bump(rt.mapEmpty(), { x: 9n, y: 9n }), { x: 9n, y: 9n });
const row = (what: string, f: () => unknown) => { let r: string; try { r = String(f()); } catch (e) { r = `THREW ${(e as Error).name}: ${(e as Error).message.split("\n")[0]}`; } console.log(`${what}: ${r}`); };
row("a has {1,2}→1, b has {9,9}→2; assert.deepStrictEqual(a, b) passes?", () => { assert.deepStrictEqual(a, b); return "passes (the maps differ)"; });
row("assert.notDeepStrictEqual(a, b)", () => { assert.notDeepStrictEqual(a, b); return "passes"; });
row("a instanceof Map", () => a instanceof Map);
row("structuredClone(a).size", () => (structuredClone(a) as any).size);
row("JSON.stringify(a)", () => JSON.stringify(a, (_, x) => typeof x === "bigint" ? String(x) : x));
row("new Map(a).get({x:1n,y:2n})   // a copy made the usual way loses value keys", () => new Map(a).get({ x: 1n, y: 2n }));
