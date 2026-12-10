#!/bin/sh
# `leanto vectors` on a host project's functions (lane ts runs it, in the dev
# container: tests/lanes/ts.sh): `run.sh <scratch dir>`. Examples.Cart is the
# host: its exported functions get Lean's results on seeded random arguments
# (proposals/vectors.md), and the TypeScript that `leanto gen` wrote must
# replay them with node's test runner. Checks:
#   1. the vectors are the same for the same seed (a second run, cmp);
#   2. the replay passes, and the replay file type-checks under the strict
#      settings of tests/ts/tsconfig.json;
#   3. negative control: one expected value changed in a copy makes the
#      replay fail, and names that function;
#   4. refusal: a module with functions the generator cannot draw from (char,
#      Int64, Float: Examples.Money) is refused with reasons, exits 1, and
#      writes nothing.
set -eu
tmp="$1"
here="$(cd "$(dirname "$0")" && pwd)"
d="$tmp/conformance"
rm -rf "$d"; mkdir -p "$d"
# leanto in the dev package, where Examples is built (paths absolute)
leanto() { (cd "$here/../../dev" && lake exe leanto "$@"); }

leanto gen Examples.Cart --to ts --out "$d/gen" > /dev/null
leanto vectors Examples.Cart --seed 1 --count 200 --out "$d/vec" --ts "$d/gen"
leanto vectors Examples.Cart --seed 1 --count 200 --out "$d/vec2" --ts "$d/gen" > /dev/null
cmp "$d/vec/Examples.Cart.jsonl" "$d/vec2/Examples.Cart.jsonl"
cmp "$d/vec/Examples.Cart.test.ts" "$d/vec2/Examples.Cart.test.ts"
echo "vectors: $(wc -l < "$d/vec/Examples.Cart.jsonl") lines, the same on a second run"

# an ES module, as the host's own package would be (node reads .ts as ESM)
echo '{ "type": "module" }' > "$d/package.json"
cat > "$d/tsconfig.json" <<EOF
{
  "extends": "$here/../ts/tsconfig.json",
  "compilerOptions": { "rootDir": "$d" },
  "include": ["vec/*.ts", "gen/**/*.ts"]
}
EOF
tsc -p "$d/tsconfig.json"
node --test "$d/vec/Examples.Cart.test.ts"

# the negative control: a copy whose first tierPct result is one more than
# Lean's (the copy sits next to vec/, so its imports reach the same gen/)
cp -r "$d/vec" "$d/neg"
node --input-type=module -e '
  import { readFileSync, writeFileSync } from "node:fs";
  const file = process.argv[1];
  let done = false;
  const lines = readFileSync(file, "utf8").split("\n").map((l) => {
    if (done || !l.startsWith("{\"fn\":\"Examples.Cart.tierPct\"")) return l;
    done = true;
    const v = JSON.parse(l);
    v.result = String(BigInt(v.result) + 1n);
    return JSON.stringify(v);
  });
  writeFileSync(file, lines.join("\n"));' "$d/neg/Examples.Cart.jsonl"
if node --test "$d/neg/Examples.Cart.test.ts" > "$d/neg.out" 2>&1; then
  echo "negative control: the replay passed a changed expected value"; exit 1
fi
grep -q "✖ Examples.Cart.tierPct" "$d/neg.out" || { cat "$d/neg.out"; echo "negative control: the failure does not name tierPct"; exit 1; }
echo "negative control: the replay fails on a changed expected value (tierPct)"

# the refusal: nothing is written, and each refused function has its reason
if leanto vectors Examples.Money --out "$d/money" 2> "$d/money.err"; then
  echo "refusal: Examples.Money was not refused"; exit 1
fi
[ ! -e "$d/money" ] || { echo "refusal: a refused run wrote its output"; exit 1; }
grep -q '`Char` is not generated yet' "$d/money.err" \
  || { cat "$d/money.err"; echo "refusal: no reason for a Char parameter"; exit 1; }
echo "refusal: $(grep -c "not generated" "$d/money.err") functions of Examples.Money refused, nothing written"
echo "conformance: leanto vectors replays on Examples.Cart, with a negative control and a refusal"
