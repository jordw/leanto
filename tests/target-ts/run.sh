#!/bin/sh
# The TypeScript syntax tree (proofs-0.8, link 3), run in the dev container by
# lane ts (tests/lanes/ts.sh): `run.sh <scratch dir>`. Checks, over Fixtures
# (and the Examples it imports):
#   1. (every function body is printed from its tree: there is no other path)
#   2. the round trip: the printed text parsed by TypeScript's own parser
#      (ts.createSourceFile) reads back as the tree each function was printed
#      from (check.mjs), with a negative control (a tampered tree is caught);
#   3. conformance: the evaluator of the tree (Correctness/Target/TS/Sem.lean)
#      and the IR evaluator return the same host value on drawn arguments, and
#      node running the printed function returns it too (conform.mjs), with a
#      negative control (a tampered value, and a list given as an array: the
#      results are compared exactly, a chain of cons cells is not an array).
# Coverage: leanto-target-ts coverage prints how many functions the checker covers.
set -eu
tmp="$1"
here="$(cd "$(dirname "$0")" && pwd)"
d="$tmp/target-ts"
rm -rf "$d"; mkdir -p "$d"
tool() { (cd "$here/../../dev" && lake exe "$@"); }
tsmod=/opt/node/lib/node_modules/typescript/lib/typescript.js

tool leanto-target-ts coverage Fixtures | head -3

tool leanto-target-ts dump "$d/out" Fixtures
node "$here/check.mjs" "$tsmod" "$d/out"
# negative control: a tree with one constant changed must be reported
f="$(grep -l '"k":"big","v":"[0-9]' $(find "$d/out" -name '*.ts.ast.json' | sort) | head -1)"
sed 's/"k":"big","v":"\([0-9]*\)"/"k":"big","v":"9\1"/' "$f" > "$f.new" && mv "$f.new" "$f"
if node "$here/check.mjs" "$tsmod" "$d/out" > "$d/neg.log" 2>&1; then
  echo "negative control: a tampered tree was not reported" >&2; exit 1
fi
grep -q "parsed tree differs" "$d/neg.log" || { echo "negative control: no difference named" >&2; cat "$d/neg.log" >&2; exit 1; }
echo "negative control: a tampered tree is reported"

# an ES module, as the printed code is read by node
echo '{ "type": "module" }' > "$d/out/package.json"
tool leanto-target-ts-conform "$d/cases.json" Fixtures
node "$here/conform.mjs" "$d/out" "$d/cases.json"
node -e '
const fs = require("fs");
const cs = JSON.parse(fs.readFileSync(process.argv[1], "utf8"));
const c = cs.find(c => c.ts && c.ts.big !== undefined);
c.ts.big = "9" + c.ts.big;
fs.writeFileSync(process.argv[2], JSON.stringify(cs));' "$d/cases.json" "$d/neg.json"
if cmp -s "$d/cases.json" "$d/neg.json"; then echo "negative control: nothing tampered" >&2; exit 1; fi
if node "$here/conform.mjs" "$d/out" "$d/neg.json" > "$d/neg2.log" 2>&1; then
  echo "negative control: a tampered result was not reported" >&2; exit 1
fi
echo "negative control: a tampered result is reported"
# negative control: every list result given as an array of the same elements (a host
# form the exact Rep does not relate to a list) must be reported
node -e '
const fs = require("fs");
const cs = JSON.parse(fs.readFileSync(process.argv[1], "utf8"));
const els = t => { const out = []; for (let c = t; c.tag === "cons"; c = c.obj[1][1]) out.push(c.obj[0][1]); return out; };
let k = 0;
for (const c of cs) if (c.ts && c.ts.tag === "cons") { c.ts = { arr: els(c.ts) }; k++; }
if (k === 0) process.exit(1);
fs.writeFileSync(process.argv[2], JSON.stringify(cs));' "$d/cases.json" "$d/neg3.json" ||
  { echo "negative control: no list result to tamper" >&2; exit 1; }
if node "$here/conform.mjs" "$d/out" "$d/neg3.json" > "$d/neg3.log" 2>&1; then
  echo "negative control: a list given as an array was not reported" >&2; exit 1
fi
echo "negative control: a list given as an array is reported"
