// A part of what a function gave counts as checked only if the check of the whole looked at it (tests/fixtures/machine/Given.lean).
import assert from "node:assert/strict";
import * as api from "./parts/tests/fixtures/machine/Given.ts";

const refused = (what: string, v: unknown) => {
  try { api.balance(v as any); } catch (e) { assert(e instanceof TypeError && e.message.startsWith("balance: a: expected "), `${what}: another error: ${e}`); return; }
  assert.fail(`${what}: let through`);
};
const acct = () => ({ balance: 1n, history: [2n] });
const junk = () => ({ balance: "100", history: "x" }) as any;

// a property that isn't one of the constructor's is of no type
let j = junk();
api.keep({ tag: "err", msg: "no", acct: j } as any); refused("beside an err", j);
j = junk();
api.keepBoth([{ tag: "err", msg: "no", acct: j } as any, acct()]); refused("beside an err, in a pair", j);
j = junk();
api.keepEv({ tag: "note", at_: 1n, left: { tag: "move", at_: acct() }, right: { tag: "move", at_: acct() }, acct: j } as any); refused("beside a note", j);
j = junk();
api.keep({ tag: "ok", acct: acct(), msg: j, "ok/acct": j } as any); refused("beside an ok", j);

// the box of an option of options is no account, and what is in it is one
const box = api.boxed(acct(), 2n);
refused("the box", box);
refused("no option", api.boxed(acct(), 0n));
refused("an empty box", api.boxed(acct(), 1n));

// what was checked is passed over: a getter counts how often it is looked at
let looks = 0;
const watched = { get balance() { looks++; return 1n; }, history: [] };
const reply = api.keep({ tag: "ok", acct: watched } as any) as any;
looks = 0;
assert.equal(api.balance(reply.acct), 2n);
assert.equal(looks, 1, "an account that was checked is checked again");
console.log("given: only the parts that were checked count as checked");
