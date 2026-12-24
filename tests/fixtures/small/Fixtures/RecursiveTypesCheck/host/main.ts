import { allows, depth, first, insert, last, names, same, simplify, sum, swap, text } from "./tests/fixtures/small/Fixtures/RecursiveTypes.ts";
import type { Query, Rule, Tree } from "./tests/fixtures/small/Fixtures/RecursiveTypes.ts";

const role = (name: string): Rule => ({ tag: "role", name });
const not = (r: Rule): Rule => ({ tag: "not", r });
const above = (cents: bigint): Rule => ({ tag: "above", cents });
const rule: Rule = { tag: "and", a: not(not(role("admin"))), b: { tag: "or", a: above(100n), b: not(role("guest")) } };
const tags = (...names: string[]): Query => ({ tag: "tags", names });
const query: Query = { tag: "both", a: tags("a", "b"), b: { tag: "both", a: tags(), b: tags("c") } };
const keys = (t: Tree<bigint>): bigint[] => (t.tag === "leaf" ? [] : [...keys(t.left), t.key, ...keys(t.right)]);

console.log(text(rule));
console.log(text(simplify(rule)));
console.log(`${depth(rule)} ${depth(simplify(rule))}`);
console.log(`${same(rule, simplify(rule))} ${same(simplify(rule), simplify(simplify(rule)))}`);
for (const w of [{ role: "admin", cents: 5n }, { role: "guest", cents: 500n }, { role: "admin", cents: 500n }]) console.log(`${allows(w, rule)}`);
for (const cents of [500n, 0n]) {
  const r = first({ role: "guest", cents }, [{ name: "x", rule }, { name: "y", rule: above(1n) }]);
  console.log(r === null ? "none" : text(r));
}
console.log(`${names(query).join(",")} ${names(swap(query)).join(",")}`);
const t = [4n, 2n, 9n, 2n, 7n].reduce<Tree<bigint>>((t, k) => insert(k, t), { tag: "leaf" });
console.log(`${sum(t)} ${keys(t).join(",")}`);
console.log(last("-", { tag: "step", name: "a", rest: { tag: "step", name: "b", rest: { tag: "done" } } }));
console.log(last("-", { tag: "done" }));
let deep = rule;
for (let i = 0; i < 200; i++) deep = { tag: "and", a: deep, b: role("x") };
console.log(`${depth(deep)}`);
