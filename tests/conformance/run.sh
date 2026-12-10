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
#   4. refusal: a module with functions the generator cannot draw from
#      (refined fields: Fixtures.Refined) is refused with reasons, exits 1,
#      and writes nothing; --skip-refused writes the rest;
#   5. invariants: Fixtures.Refined's Pos and Range (proof fields) are drawn
#      with their proofs, and the replay decodes them;
#   6. scalars: Examples.Money's Char, Int64 and Float functions are drawn
#      (Float specials included) and replayed;
#   7. unions: Fixtures.VectorUnions's Msg (a union, a struct holding one) is
#      drawn by constructor and replayed; its recursive Tree is refused.
#   8. bounds: Fixtures.VectorsProbe's identity functions over Nat, Int,
#      UInt32 and UInt64 are drawn: the integer edges (0, 1, 2^32+-1,
#      2^53+-1, 2^63, 2^64-1, 2^64 for Nat, and their negatives for Int)
#      actually occur among the draws.
#   9. a Lean program that dies or hangs (VectorsProbe.sumTo on a huge draw):
#      `leanto vectors --timeout` and `leanto eval --timeout` report the
#      timeout/exit, the function and the draw, not a missing EncodeJson.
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
echo "vectors: $(($(wc -l < "$d/vec/Examples.Cart.jsonl") - 1)) vectors and a header, the same on a second run"
# --check: the committed-style files are what a regeneration gives
leanto vectors Examples.Cart --seed 1 --count 200 --out "$d/vec" --ts "$d/gen" --check > /dev/null
echo "check: a regeneration equals the files"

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
if leanto vectors Examples.Cart --seed 1 --count 200 --out "$d/neg" --ts "$d/gen" --check 2> "$d/neg-check.err"; then
  echo "negative control: --check passed a changed file"; exit 1
fi
grep -q "Examples.Cart.tierPct" "$d/neg-check.err" || { cat "$d/neg-check.err"; echo "negative control: --check does not name the function"; exit 1; }
if node --test "$d/neg/Examples.Cart.test.ts" > "$d/neg.out" 2>&1; then
  echo "negative control: the replay passed a changed expected value"; exit 1
fi
grep -q "✖ Examples.Cart.tierPct" "$d/neg.out" || { cat "$d/neg.out"; echo "negative control: the failure does not name tierPct"; exit 1; }
echo "negative control: --check and the replay both fail on a changed expected value (tierPct)"
# a file of another draw version: the replay refuses its header
mkdir -p "$d/dist" && cp "$d/vec/"* "$d/dist/"
sed -i '1s/"dist":2/"dist":3/' "$d/dist/Examples.Cart.jsonl"
if node --test "$d/dist/Examples.Cart.test.ts" > "$d/dist.out" 2>&1; then
  echo "header: a file of draws version 3 was replayed"; exit 1
fi
grep -q "draws version 3, this test replays 2" "$d/dist.out" || { cat "$d/dist.out"; echo "header: no clear message"; exit 1; }
echo "header: a file of another draw version is refused by the replay, with the version named"

# the refusal: nothing is written, and each refused function has its reason
# (Fixtures.Refined: refined fields, Fin and Vector bounds, unions)
if leanto vectors Fixtures.Refined --out "$d/refined" 2> "$d/refined.err"; then
  echo "refusal: Fixtures.Refined was not refused"; exit 1
fi
[ ! -e "$d/refined" ] || { echo "refusal: a refused run wrote its output"; exit 1; }
grep -q 'has a refinement' "$d/refined.err" \
  || { cat "$d/refined.err"; echo "refusal: no reason for a refined field"; exit 1; }
echo "refusal: $(grep -c "not generated" "$d/refined.err") functions of Fixtures.Refined refused, nothing written"
# --skip-refused writes the functions that can be drawn from and still exits 1;
# --allow-partial makes that exit 0
if leanto vectors Fixtures.Refined --out "$d/refined-skip" --skip-refused > "$d/refined-skip.out" 2>&1; then
  echo "skip: --skip-refused exited 0 without --allow-partial"; exit 1
fi
grep -q '"fn":"Fixtures.Refined.posFact"' "$d/refined-skip/Fixtures.Refined.jsonl" || { echo "skip: posFact not written"; exit 1; }
leanto vectors Fixtures.Refined --out "$d/refined-partial" --skip-refused --allow-partial > /dev/null 2>&1 \
  || { echo "skip: --allow-partial did not exit 0"; exit 1; }
echo "skip: --skip-refused writes the rest and exits 1; --allow-partial exits 0"

# scalars: every function of Examples.Money is drawn and replayed (Char, Int64, Float among them)
leanto gen Examples.Money --to ts --out "$d/money-gen" > /dev/null
leanto vectors Examples.Money --seed 1 --count 200 --out "$d/money" --ts "$d/money-gen" > /dev/null
node --test "$d/money/Examples.Money.test.ts" > "$d/money.out" 2>&1 \
  || { grep "✖" "$d/money.out"; echo "scalars: the replay of Examples.Money failed"; exit 1; }
echo "scalars: Examples.Money's Char, IntN and Float functions replayed ($(grep -c "^✔ Examples.Money" "$d/money.out") functions)"
# invariants: Fixtures.Refined's Pos and Range are drawn with their proofs
# (the draws satisfy the invariant, and the TypeScript replay decodes them)
leanto gen Fixtures.Refined --to ts --out "$d/refgen" > /dev/null 2> "$d/refgen.err" || true
leanto vectors Fixtures.Refined --seed 1 --count 30 --out "$d/ref" --ts "$d/refgen" \
  --fn Fixtures.Refined.posFact --fn Fixtures.Refined.Range.width \
  --fn Fixtures.Refined.Range.of --fn Fixtures.Refined.Pos.ofNat > /dev/null
grep -q '"fn":"Fixtures.Refined.posFact","args":\[{"n":"0"}\]' "$d/ref/Fixtures.Refined.jsonl" \
  && { echo "invariants: a draw of Pos with n = 0 (its invariant is n > 0)"; exit 1; }
node --test "$d/ref/Fixtures.Refined.test.ts" > "$d/ref.out" 2>&1 \
  || { cat "$d/ref.out"; echo "invariants: the replay of Pos and Range failed"; exit 1; }
echo "invariants: Pos and Range draws satisfy their invariants, and the replay decodes them"
# unions: drawn by constructor (every constructor occurs), replayed; the
# recursive Tree is refused by name
leanto gen Fixtures.VectorUnions --to ts --out "$d/unions-gen" > /dev/null
leanto vectors Fixtures.VectorUnions --seed 1 --count 200 --out "$d/unions" --ts "$d/unions-gen" \
  --skip-refused --allow-partial > "$d/unions.out" 2>&1 \
  || { cat "$d/unions.out"; echo "unions: the run failed"; exit 1; }
grep -q 'is recursive' "$d/unions.out" || { cat "$d/unions.out"; echo "unions: Tree not refused as recursive"; exit 1; }
for tag in ping text coord flag; do
  grep -q "\"tag\":\"$tag\"" "$d/unions/Fixtures.VectorUnions.jsonl" || { echo "unions: no $tag drawn"; exit 1; }
done
node --test "$d/unions/Fixtures.VectorUnions.test.ts" > "$d/unions.test" 2>&1 \
  || { grep "✖" "$d/unions.test"; echo "unions: the replay failed"; exit 1; }
echo "unions: every constructor of Msg drawn and replayed; the recursive Tree refused"
# bounds: the identity functions show their draws verbatim; every edge the
# distribution promises must occur (2^53+1 and friends are not reachable by a
# uniform 64-bit draw, so they need a bounds bucket)
leanto vectors Fixtures.VectorsProbe --seed 1 --count 2000 --out "$d/bounds" \
  --fn Fixtures.VectorsProbe.idNat --fn Fixtures.VectorsProbe.idInt \
  --fn Fixtures.VectorsProbe.idUInt32 --fn Fixtures.VectorsProbe.idUInt64 > /dev/null
# Per function, not per file: an edge drawn by idNat must not mask a
# genUIntN that dropped its bounds bucket (idUInt32's 2^32-1, idUInt64's
# 2^64-1), and an Int edge must come from idInt's own negated draws.
# The identity functions draw their argument verbatim, so each line is
# `{"fn":"…idNat","args":["<edge>"],…}`.
bounds_file="$d/bounds/Fixtures.VectorsProbe.jsonl"
for edge in 0 1 2 4294967295 4294967296 4294967297 9007199254740991 9007199254740992 \
    9007199254740993 9223372036854775807 9223372036854775808 9223372036854775809 \
    18446744073709551615 18446744073709551616 18446744073709551617; do
  grep -Fq "\"fn\":\"Fixtures.VectorsProbe.idNat\",\"args\":[\"$edge\"]" "$bounds_file" \
    || { echo "bounds: idNat never drew $edge"; exit 1; }
done
for edge in 0 1 -1 4294967295 4294967296 -4294967295 -4294967296 \
    9007199254740991 9007199254740993 -9007199254740993 \
    9223372036854775807 9223372036854775808 -9223372036854775808; do
  grep -Fq "\"fn\":\"Fixtures.VectorsProbe.idInt\",\"args\":[\"$edge\"]" "$bounds_file" \
    || { echo "bounds: idInt never drew $edge"; exit 1; }
done
for edge in 0 1 2 4294967294 4294967295; do
  grep -Fq "\"fn\":\"Fixtures.VectorsProbe.idUInt32\",\"args\":[\"$edge\"]" "$bounds_file" \
    || { echo "bounds: idUInt32 never drew $edge"; exit 1; }
done
for edge in 0 1 2 4294967295 4294967296 4294967297 9007199254740991 9007199254740992 \
    9007199254740993 9223372036854775807 9223372036854775808 9223372036854775809 \
    18446744073709551614 18446744073709551615; do
  grep -Fq "\"fn\":\"Fixtures.VectorsProbe.idUInt64\",\"args\":[\"$edge\"]" "$bounds_file" \
    || { echo "bounds: idUInt64 never drew $edge"; exit 1; }
done
echo "bounds: idNat, idInt, idUInt32 and idUInt64 each drew their own edges (0, 1, 2^32+-1, 2^53+-1, 2^63, 2^64-1, and 2^64 for Nat)"

# a huge draw makes sumTo's Lean program run forever (or die): the timeout
# must name the function and the draw and the killing exit, and blame no codec
printf '"18446744073709551615"' > "$d/huge.json"
if leanto vectors Fixtures.VectorsProbe --fn Fixtures.VectorsProbe.sumTo --count 5 \
    --timeout 2 --out "$d/sumto" 2> "$d/sumto.err"; then
  echo "sumTo: vectors --timeout 2 passed a program that never finishes"; exit 1
fi
grep -q "Fixtures.VectorsProbe.sumTo" "$d/sumto.err" || { cat "$d/sumto.err"; echo "sumTo: the timeout report does not name the function"; exit 1; }
grep -qi "timed out" "$d/sumto.err" || { cat "$d/sumto.err"; echo "sumTo: the timeout report does not say it timed out"; exit 1; }
grep -q "draw" "$d/sumto.err" || { cat "$d/sumto.err"; echo "sumTo: the timeout report does not name the draw"; exit 1; }
# Cli.lean's codec-blame line begins "needs Leanto.EncodeJson"; grepping
# for "need Leanto.EncodeJson" can never match it and could never fail.
if grep -q "needs Leanto.EncodeJson" "$d/sumto.err"; then
  echo "sumTo: a timeout is still blamed on EncodeJson"; exit 1
fi
if leanto eval Fixtures.VectorsProbe Fixtures.VectorsProbe.sumTo "$d/huge.json" --timeout 2 \
    > "$d/eval.out" 2> "$d/eval.err"; then
  echo "sumTo: eval --timeout 2 passed a program that never finishes"; exit 1
fi
grep -qi "timed out" "$d/eval.err" || { cat "$d/eval.err"; echo "sumTo: eval's timeout is not reported as one"; exit 1; }
if grep -q "needs Leanto.EncodeJson" "$d/eval.err"; then
  echo "sumTo: eval's timeout is still blamed on EncodeJson"; exit 1
fi
echo "sumTo: vectors and eval report a hung Lean program as a timeout (function and draw named), not as a codec problem"

echo "conformance: leanto vectors replays on Examples.Cart, with a negative control and a refusal"
