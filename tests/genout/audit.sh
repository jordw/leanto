#!/bin/bash
# Four edges of the schema and of gen's options, each once wrong:
#   bash tests/genout/audit.sh <scratch>      (from tests/lanes/checks.sh, in /work)
# 1. `schema diff` (Leanto/Cli/SchemaCmd.lean): two fields of one type swapped,
#    and a type's JSON codecs gone, are incompatible (exit 1), not exit 0.
# 2. gen's cache key (Leanto/Cli/Gen.lean): only the path after
#    --emit-schema is left out, not every argument spelled like it: a schema
#    named `js` must not make `--ts-imports js` and `--ts-imports bare` one key.
# 3. an --emit-schema path that is a file gen writes (or its manifest), by
#    any spelling (`./x/..`, a link, a dangling link to a file gen creates, a
#    link followed by `..`), is refused before anything is written.
# 4. `leanto api` prints Map and Except as such, not as pairs.
set -euo pipefail
base="${1:?usage: bash tests/genout/audit.sh <scratch>}"
. tests/lanes/lib.sh
d="$base/genout-audit"; rm -rf "$d"; mkdir -p "$d"
(cd /work/dev && lake build -q tests.fixtures.small.Fixtures.Pricing)
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }
expected=/work/tests/genout/schema-expected.json

# 1. schema diff: a field swap, and codecs removed
python - "$expected" "$d" <<'PY'
import json, sys
s = json.load(open(sys.argv[1]))
item = next(t for t in s["types"] if t["lean"] == "Small.Fixtures.Pricing.Item")
names = [f["name"] for f in item["fields"]]
i, j = names.index("unitCents"), names.index("qty")
item["fields"][i], item["fields"][j] = item["fields"][j], item["fields"][i]
json.dump(s, open(sys.argv[2] + "/swapped.json", "w"))
s = json.load(open(sys.argv[1]))
for t in s["types"]:
    t.pop("codec", None)
json.dump(s, open(sys.argv[2] + "/nocodecs.json", "w"))
PY
for c in "swapped:changed order" "nocodecs:no JSON encode function"; do
  f="${c%%:*}"; want="${c#*:}"
  if leanto schema diff "$expected" "$d/$f.json" > "$d/$f.log" 2>&1; then bad "schema diff ($f): exit 0"; cat "$d/$f.log"
  elif ! grep -q "incompatible: .*$want" "$d/$f.log"; then bad "schema diff ($f): no '$want' line"; cat "$d/$f.log"
  else ok "schema diff ($f) is incompatible: $(grep -m1 "$want" "$d/$f.log")"; fi
done

# 2. a schema file named like another argument (`js`) is not that argument in the cache key
# (run in $d, for the bare names: `leanto` runs in /work/dev)
here() { (cd /work/dev && lake env bash -c "cd '$d' && /work/.lake/build/bin/leanto $*"); }
here gen tests.fixtures.small.Fixtures.Pricing --to ts --out js-out --no-codecs --ts-imports js --emit-schema js > "$d/js.log" 2>&1 &&
  here gen tests.fixtures.small.Fixtures.Pricing --to ts --out bare-out --no-codecs --ts-imports bare --emit-schema bare > "$d/bare.log" 2>&1 ||
  { cat "$d/js.log" "$d/bare.log"; exit 1; }
[ -f "$d/js" ] && [ -f "$d/bare" ] || bad "cache key: the schemas js and bare were not both written"
if ! grep -rqE 'from "[^"]*\.js"' "$d/js-out"; then bad "cache key: --ts-imports js wrote no .js import"
elif grep -rqE 'from "[^"]*\.js"' "$d/bare-out"; then bad "cache key: --ts-imports bare wrote .js imports (a stale cache hit)"; grep -rE 'from "' "$d/bare-out" | head -3
else ok "--ts-imports js and bare, with schemas named js and bare, generate each their own imports"; fi

# 3. a schema path that is a generated file, or the manifest, by any spelling
o="$d/out"; mkdir -p "$o"; ln -s "$o" "$d/link"
for s in "$o/rt.ts" "$o/./sub/../rt.ts" "$d/link/rt.ts" "$o/.leanto-files"; do
  if leanto gen tests.fixtures.small.Fixtures.Pricing --to ts --out "$o" --emit-schema "$s" > "$d/clash.log" 2>&1; then
    bad "schema at $s: gen exited 0"
  elif ! grep -q "give the schema a path of its own" "$d/clash.log"; then bad "schema at $s: not the collision refusal"; cat "$d/clash.log"
  elif [ -n "$(find "$o" -mindepth 1 -print -quit)" ]; then bad "schema at $s: something was written"
  else ok "a schema at $s, which gen writes, is refused and nothing written"; fi
done
# a dangling link to a file gen is about to write, and a link followed by `..`
# (the link's `..`, as the OS takes it: the directory above its target)
mkdir -p "$d/a" "$d/b/sub"; (cd "$d" && ln -s a/rt.ts dangling && ln -s b/sub hop)
for c in "a:$d/dangling" "b:$d/hop/../rt.ts"; do
  out="$d/${c%%:*}"; s="${c#*:}"
  if leanto gen tests.fixtures.small.Fixtures.Pricing --to ts --out "$out" --emit-schema "$s" > "$d/clash.log" 2>&1; then
    bad "schema at $s: gen exited 0"
  elif ! grep -q "give the schema a path of its own" "$d/clash.log"; then bad "schema at $s: not the collision refusal"; cat "$d/clash.log"
  elif [ -n "$(find "$out" -type f -print -quit)" ]; then bad "schema at $s: something was written"
  else ok "a schema at $s, which is $out/rt.ts, is refused and nothing written"; fi
done

# 4. leanto api: Except (Pricing.quote) and Map (bestSellers' result, made one here) keep their names
python - "$expected" "$d/map.json" <<'PY'
import json, sys
s = json.load(open(sys.argv[1]))
f = next(f for f in s["functions"] if f["lean"] == "Small.Fixtures.Pricing.bestSellers")
f["returns"] = {"map": ["string", {"list": "nat"}]}
json.dump(s, open(sys.argv[2], "w"))
PY
leanto api "$d/map.json" > "$d/api.txt"
if ! grep -q "Except Small.Fixtures.Pricing.PriceError Small.Fixtures.Pricing.Quote" "$d/api.txt"; then bad "api: no 'Except PriceError Quote'"; grep -n 'output' "$d/api.txt"
elif ! grep -q "Map String (List Nat)" "$d/api.txt"; then bad "api: no 'Map String (List Nat)'"; grep -n '×' "$d/api.txt"
else ok "leanto api prints Except and Map by name"; fi

[ $fail = 0 ] && echo "genout-audit: ok"
exit $fail
