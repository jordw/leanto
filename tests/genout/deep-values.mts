// Values as deep as a stack doesn't go, for functions that are loops: only what checks the argument could overflow.
import * as api from "./ts/tests/fixtures/small/Fixtures/RecursiveTypes.ts";
import { onMap } from "./ts/tests/fixtures/machine/Refuses.ts";

const N = 1_000_000;
let wrong = 0;
const bad = (s: string) => { console.log(s); wrong++; };
const passes = (what: string, f: () => unknown) => { try { f(); } catch (e) { bad(`${what}: ${String(e).slice(0, 200)}`); } };
const refused = (what: string, f: () => unknown) => {
  try { f(); bad(`${what}: let through`); }
  catch (e) { if (!(e instanceof TypeError && e.message.includes(": expected "))) bad(`${what}: another error: ${String(e).slice(0, 200)}`); }
};
/** `bottom`, under `n` levels. */
const under = (n: number, bottom: any, level: (x: any) => any): any => { for (let i = 0; i < n; i++) bottom = level(bottom); return bottom; };

const step = (rest: any) => ({ tag: "step", name: "a", rest });
passes("a path", () => { if (api.last("d", under(N, { tag: "step", name: "z", rest: { tag: "done" } }, step)) !== "z") bad("a path: its last name"); });
for (const b of [null, undefined, "done", {}, { tag: "other" }, { tag: "step", name: 5, rest: { tag: "done" } }, { tag: "step", name: "z" }]) refused("a path's end", () => api.last("d", under(N, b, step)));

// (`allows` takes the right side of an `and` last, and the left one is asked first)
const who = { role: "a", cents: 5n }, yes = { tag: "role", name: "a" };
const and = (b: any) => ({ tag: "and", a: yes, b }), left = (a: any) => ({ tag: "or", a, b: yes });
passes("a rule", () => { if (api.allows(who, under(N, yes, and)) !== true) bad("a rule: its answer"); });
for (const b of [null, { tag: "role" }, { tag: "above", cents: -1n }, { tag: "not" }, { tag: "not", r: 5 }, { tag: "or", a: yes }]) {
  refused("a rule's end", () => api.allows(who, under(N, b, and)));
  refused("a rule's left end", () => api.allows(who, under(N, b, left)));
}

// a map that is no balanced tree: nothing says that it isn't one
const more = (left: any) => ({ size: 1n, key: 1n, val: "late", left, right: null });
passes("a map", () => onMap(under(N, null, more)));
for (const b of [undefined, 5, {}, { size: 1n, key: 1n, val: "fraud", left: null, right: null }, { size: 1n, key: 1n, val: "late", left: null }]) refused("a map's end", () => onMap(under(N, b, more)));
if (wrong > 0) process.exit(1);
