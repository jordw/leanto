#!/bin/bash
# In TypeScript, a value that one model gave counts as checked in another only if both have its type from one module: not if each
# declares a type of that name, in a namespace too (tests/fixtures/machine/SameNs*.lean, Shared/).
#   bash tests/genout/same-namespace.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/same-namespace"; rm -rf "$d"; mkdir -p "$d"
F=tests.fixtures.machine
dev_build $F.SameNsOne; dev_build $F.SameNsTwo; dev_build $F.Shared.User
for m in SameNsOne SameNsTwo Shared.Base Shared.User; do
  leanto gen $F.$m --to ts --out "$d/ts" > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
done
echo '{"type":"module"}' > "$d/package.json"
cat > "$d/main.mts" <<'M'
import assert from "node:assert/strict";
import * as one from "./ts/tests/fixtures/machine/SameNsOne.ts";
import * as two from "./ts/tests/fixtures/machine/SameNsTwo.ts";
import * as base from "./ts/tests/fixtures/machine/Shared/Base.ts";
import * as user from "./ts/tests/fixtures/machine/Shared/User.ts";
const bad = () => ({ count: -5n, log: [1n] });
const refuses = (f: () => unknown, what: string) => assert.throws(f, (e: unknown) => e instanceof TypeError && e.message.startsWith(what));
refuses(() => two.nextTwo(one.keepOne(bad())), "nextTwo: s: expected ");
refuses(() => two.keepTwo(one.keepOne(bad())), "keepTwo: s: expected ");
const s = one.bothOne([bad(), []])[0];
refuses(() => two.nextTwo(s), "nextTwo: s: expected ");
refuses(() => two.sumTwo([s, []]), "sumTwo: p: expected ");
assert.equal(one.nextOne(s), one.nextOne(bad()));

// a type that both have from one module: what one gave isn't looked at again by the other (a getter counts the looks)
let looks = 0;
const entry = { get id() { looks++; return 1n; }, log: [1n] };
const cost = (f: () => unknown) => { looks = 0; f(); return looks; };
const first = cost(() => user.readEntry(entry as any));
base.keepEntry(entry as any);
assert.equal(cost(() => user.readEntry(entry as any)), first - 1, "a value of the module's own is checked again by one that uses it");
// and what the other gave, by the module itself
const other = { get id() { looks++; return 1n; }, log: [1n] };
const own = cost(() => base.entryId(other as any));
user.passEntry(other as any);
assert.equal(cost(() => base.entryId(other as any)), own - 1, "a value of a user's of the type is checked again by its module");
M
node "$d/main.mts"
echo "genout same namespace: passed"
