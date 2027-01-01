// What `Replica_add` gives is a `Replica`: its check is passed over at the next call, and no other value's is.
import assert from "node:assert/strict";
import { inspect } from "node:util";
import * as api from "./ts/Examples/ORSet.ts";

const refused = (what: string, f: () => unknown) => {
  try { f(); } catch (e) { assert(e instanceof TypeError && e.message.includes(": expected "), `${what}: another error: ${e}`); return; }
  assert.fail(`${what}: let through`);
};
let r = api.Replica_init(1n);
for (let i = 0; i < 5000; i++) r = api.Replica_add(r, `e${i}`);
const plain = structuredClone(r);

// nothing of it is to be seen
assert.deepStrictEqual(r, plain);
assert.deepStrictEqual(Reflect.ownKeys(r), Reflect.ownKeys(plain));
assert.equal(inspect(r, { depth: 9, showHidden: true }), inspect(plain, { depth: 9, showHidden: true }));

// how often it looks at the state: a getter counts
const counted = (s: api.State) => {
  let n = 0;
  const o = Object.defineProperties({}, Object.fromEntries(Object.entries(s).map(([k, v]) => [k, { enumerable: true, get() { n++; return v; } }]))) as api.State;
  return { o, count: () => { const m = n; n = 0; return m; } };
};
const c = counted(plain.state);
api.State_contains(c.o, "e1"); const first = c.count();
api.State_contains(c.o, "e1");
assert.equal(c.count(), first, "a host's own value is looked at each time");

// a state of thousands of parts, passed again and again: an insertion is a few steps, and a look at all of it thousands
const time = (r: api.Replica, n: number) => { const t = performance.now(); for (let i = 0; i < n; i++) api.Replica_add(r, "z"); return (performance.now() - t) / n; };
time(r, 200); time(plain, 200);
const given = time(r, 2000), built = time(plain, 200);
assert(given * 5 < built, `a given state is looked at: ${given} ms a call, and ${built} ms for one that the host built`);
console.log(`given: ${(given * 1000).toFixed(1)} us a call, and ${(built * 1000).toFixed(1)} us for the same that the host built`);

// what a host makes of it is another value, and wrong ones are refused
const state = r.state as any;
for (const [k, v] of Object.entries(state)) {
  refused(`a copy, with another ${k}`, () => api.State_contains({ ...state, [k]: 5 }, "e1"));
  refused(`a copy, without ${k}`, () => api.State_contains({ ...state, [k]: undefined }, "e1"));
  refused(`the ${k} alone`, () => api.State_contains(v as any, "e1"));
}
refused("a given value of another type", () => api.State_contains(r as any, "e1"));
refused("a replica of a given state and a wrong number", () => api.Replica_add({ ...r, id: -1n } as any, "x"));
refused("what inherits from it", () => api.State_contains(Object.create(r.state, { [Object.keys(state)[0]!]: { value: 5, enumerable: true } }), "e1"));

// it can't be changed, nor what is in it, so what was true of it at its making is true; nor can a value of the host's that is now in it
const unchanged = (what: string, f: () => unknown) => assert.throws(f, TypeError, `${what}: changed`);
const tree = (s: api.State) => (Object.values(s)[0] as any).tree;
unchanged("a given replica", () => { (r as any).id = -5n; });
unchanged("a given state", () => { state.adds = 5; });
unchanged("a node of its map", () => { tree(r.state).size = -5n; });
unchanged("a key of its map", () => { tree(r.state).left.key[1].counter = -5n; });
const host = structuredClone(plain);
Object.freeze(host.state);
const held = api.Replica_add(host, "of the host's");
unchanged("what the host froze at the top alone", () => { (Object.values(held.state)[1] as any).tree = 5; });
assert(api.State_contains(held.state, "e1"));

// one that the host froze, before and after
assert(api.State_contains(Object.freeze(r.state), "e1") && api.State_contains(Object.freeze(structuredClone(plain.state)), "e1"));
const frozen = api.Replica_merge(Object.freeze(api.Replica_init(2n)), Object.freeze(structuredClone(plain.state)));
assert(api.State_contains(frozen.state, "e1"));
