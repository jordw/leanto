// Feature-flag rollouts (Examples/FeatureFlags.lean): every user must land in
// the same bucket as in Lean (tests/vectors/featureflags.json, from
// tests/vectors/FeatureFlags.lean), whatever characters the ids contain.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { bucket, fnv1a, inRollout } from "./gen/Examples/FeatureFlags.ts";

interface Case { flag: string; userId: string; hash: string; bucket: string; inRollout: boolean[] }
const v: { percents: string[]; cases: Case[] } = JSON.parse(
  readFileSync(new URL("../vectors/featureflags.json", import.meta.url), "utf8"));

test(`generated rollouts reproduce ${v.cases.length} Lean buckets exactly`, () => {
  assert.equal(v.cases.length, 1326);
  for (const c of v.cases) {
    const bytes = Array.from(new TextEncoder().encode(`${c.flag}:${c.userId}`), BigInt);
    const actual = {
      hash: String(fnv1a(bytes)), bucket: String(bucket(c.flag, c.userId)),
      inRollout: v.percents.map((p) => inRollout(c.flag, c.userId, BigInt(p))),
    };
    assert.deepEqual(actual, { hash: c.hash, bucket: c.bucket, inRollout: c.inRollout },
      `${JSON.stringify(c.flag)} ${JSON.stringify(c.userId)}`);
  }
});
