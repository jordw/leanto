#!/usr/bin/env bash
# Review repro, NOT part of bin/test: a host that returns a value of the wrong type from a callback
# (a negative Nat, a number for a string, a truthy non-Bool, a lone surrogate) must make the generated
# code stop with an error. Each line a host prints is `ok ...` (error) or `WRONG ...` (it returned).
# Fails if any line is WRONG. Run from the repository root inside the dev container (bin/dev --dev bash Small/Fixtures/CallbacksBadHost/run.sh).
set -uo pipefail
root="$(cd "$(dirname "$0")/../../.." && pwd)"
h="$root/Small/Fixtures/CallbacksBadHost"
out="$(mktemp -d "${TMPDIR:-/tmp}/cbbad.XXXXXX")"; trap 'rm -rf "$out"' EXIT
(cd "$root/dev" && lake build -q leanto Small.Fixtures.Callbacks) || exit 2
to=""; for l in ts py rb java; do to="$to --to $l --out $out/gen$l"; done
(cd "$root/dev" && lake exe leanto --root .. gen Small.Fixtures.Callbacks $to --no-codecs >/dev/null) || exit 2
cp "$h/main.ts" "$out/gents/bad_host.ts"
(cd "$out/gents" && tsc bad_host.ts --outDir "$out/ts-out" --module nodenext --target es2022 --moduleResolution nodenext --rewriteRelativeImportExtensions --strict --skipLibCheck) || exit 2
echo "-- ts"; node "$out/ts-out/bad_host.js" 2>&1 | tee "$out/ts.txt"
mkdir -p "$out/pyhost"; ln -s "$out/genpy" "$out/pyhost/genpy"; cp "$h/main.py" "$out/genpy/bad_host.py"
echo "-- py"; (cd "$out/pyhost" && PYTHONPATH="$out/pyhost" python -m genpy.bad_host) 2>&1 | tee "$out/py.txt"
cp "$h/main.rb" "$out/genrb/bad_host.rb"
echo "-- rb"; (cd "$out/genrb" && ruby bad_host.rb) 2>&1 | tee "$out/rb.txt"
cp "$h/Main.java" "$out/genjava/Main.java"; mkdir -p "$out/cls"
javac --release 21 -d "$out/cls" $(find "$out/genjava" -name '*.java') || exit 2
echo "-- java"; java -cp "$out/cls" Main 2>&1 | tee "$out/java.txt"
! grep -h '^WRONG' "$out"/*.txt >/dev/null
