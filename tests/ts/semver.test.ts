// Semantic versioning (Examples/Semver.lean): parsing, precedence and ranges
// are generated from Lean. Every case must match Lean's own result
// (tests/vectors/semver.json, from tests/vectors/Semver.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { type Ident, type Version, Range_parse, Version_compare, Version_parse, Version_toString, satisfies }
  from "./gen/Examples/Semver.ts";

type IdentJson = { num: string } | { alnum: string };
interface VersionJson {
  major: string; minor: string; patch: string; pre: IdentJson[]; build: string[]; printed: string;
}
interface Vectors {
  parse: { input: string; result: VersionJson | null }[];
  compare: { a: string; b: string; result: string }[];
  ranges: { range: string; valid: boolean }[];
  satisfies: { range: string; version: string; result: boolean }[];
}

const vectors: Vectors = JSON.parse(
  readFileSync(new URL("../vectors/semver.json", import.meta.url), "utf8"));

const ident = (i: Ident): IdentJson => i.tag === "num" ? { num: String(i.n) } : { alnum: i.s };

const json = (v: Version): VersionJson => ({
  major: String(v.major), minor: String(v.minor), patch: String(v.patch),
  pre: v.pre.map(ident), build: [...v.build], printed: Version_toString(v),
});

const parsed = (s: string): Version => {
  const v = Version_parse(s);
  assert.ok(v !== null, `${s} parses`);
  return v;
};

test(`parse and print: ${vectors.parse.length} inputs`, () => {
  for (const c of vectors.parse) {
    const v = Version_parse(c.input);
    assert.deepEqual(v === null ? null : json(v), c.result, JSON.stringify(c.input));
  }
});

test(`precedence: ${vectors.compare.length} pairs`, () => {
  for (const c of vectors.compare) {
    assert.equal(Version_compare(parsed(c.a), parsed(c.b)), c.result, `${c.a} vs ${c.b}`);
  }
});

test(`ranges: ${vectors.ranges.length} parsed, ${vectors.satisfies.length} checks`, () => {
  for (const c of vectors.ranges) {
    assert.equal(Range_parse(c.range) !== null, c.valid, JSON.stringify(c.range));
  }
  for (const c of vectors.satisfies) {
    assert.equal(satisfies(c.range, parsed(c.version)), c.result, `${c.version} in ${JSON.stringify(c.range)}`);
  }
});
