import { above, count, first, get, indexOf, nodes, parentName, path, reply, run, same, sub, sum, total, wrap } from "./tests/fixtures/small/Fixtures/NestedTypes.ts";
import type { Comment, Folder, Json, Rose } from "./tests/fixtures/small/Fixtures/NestedTypes.ts";

const mk = (text: string, score: bigint, ...replies: Comment[]): Comment => ({ text, score, replies });
const comment = mk("a", 3n, mk("b", 1n, mk("c", 5n)), mk("d", 4n));
const folder: Folder = { name: "", parent: null, files: ["x"] };
const list: Json = { tag: "arr", xs: [{ tag: "num", n: -1n }, { tag: "null" }, { tag: "bool", b: true }] };
const json: Json = { tag: "obj", fields: [["a", list], ["b", { tag: "str", s: "x" }], ["c", { tag: "obj", fields: [] }]] };
const node = <A>(value: A, ...kids: Rose<A>[]): Rose<A> => ({ value, kids });

for (const c of [comment, above(2n, comment), reply(comment, "new")]) console.log(`${count(c)} ${total(c)}`);
const bin = sub(sub(folder, "usr"), "bin");
console.log(`${path(bin)} ${parentName(bin)} ${bin.files.length}`);
for (const k of ["a", "b", "zz"]) {
  const j = get(json, k);
  console.log(j === null ? "none" : `${nodes(j)}`);
}
console.log(`${nodes(json)}`);
const inner = { tag: "block", s: { tag: "add", e: { tag: "lit", n: 3n }, rest: { tag: "done" } } } as const;
console.log(`${run(wrap(5n))} ${run({ tag: "block", s: { tag: "add", e: { tag: "lit", n: 2n }, rest: { tag: "add", e: inner, rest: { tag: "done" } } } })}`);
console.log(`${sum(node(1n, node(2n, node(3n)), node(4n)))} ${first(node("x", node("y"), node("z")))} ${first(node("x"))}`);
console.log(`${same(indexOf([3n, 1n, 2n, 1n]), indexOf([3n, 1n, 1n, 2n]))} ${same(indexOf([3n, 1n]), indexOf([1n, 3n]))}`);
let deep = comment;
for (let i = 0; i < 200; i++) deep = mk("up", 0n, deep);
console.log(`${count(deep)}`);
