// A bundle that uses one runtime function must not keep the rest (TS audit
// #16). esbuild 0.24 (audit/ts/bundle.sh) kept PMap, ValueMap and keyOf in a
// bundle using only natSub, because PMap had a computed method name
// (`[Symbol.for("nodejs.util.inspect.custom")]`), and kept the UTF-8
// TextEncoder/TextDecoder made at import. With both gone it keeps natSub
// alone (152 bytes). No bundler runs here (none is in the dev image), so
// this checks the two shapes in the runtime's source.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const src = readFileSync(new URL("./gen/runtime.ts", import.meta.url), "utf8");

test("no class member has a computed name that is a call", () => {
  const computed = src.split("\n").filter((l) => /^\s+(static\s+)?(get\s+|set\s+)?\[(?!Symbol\.iterator\])[^\]]*\(/.test(l));
  assert.deepEqual(computed, []);
});

test("no top-level declaration constructs anything but an empty Map", () => {
  const made = src.split("\n").filter((l) => /^(export\s+)?(const|let|var)\s/.test(l) && /=\s*new\s/.test(l) &&
    !/=\s*new Map<.*>\(\);$/.test(l));
  assert.deepEqual(made, []);
});

test("Node's inspect still shows a map's entries", async () => {
  const { inspect } = await import("node:util");
  const rt = await import("./gen/runtime.ts");
  assert.equal(inspect(rt.mapInsert(rt.mapEmpty(), 1n, 2n)), "Map(1) { 1n => 2n }");
});
