#!/usr/bin/env bash
# Models that use models that use models. G uses A, and A uses B: G's file
# imports A's, which imports B's. H uses A, and B's type only inside its
# function; I uses B, and its type only inside. In one language: each is
# generated and proved, compiles, and answers a host as Lean does
# (ChainAnswers.lean). G's proof covers B's code: so gen of G refuses a B file
# that this leanto doesn't generate.
# Usage: chain-check.sh <scratch dir> ts|py|rb|go|java|rs   (from tests/fixtures/small/fixtures.sh)
set -euo pipefail
lang="${2:?usage: chain-check.sh <scratch dir> ts|py|rb|go|java|rs}"
work="$1/models-chain-$lang"; rm -rf "$work"; mkdir -p "$work"
root="$(cd "$(dirname "$0")/../../../../.." && pwd)"
host="$root/tests/fixtures/small/Fixtures/Models/chain"; at=tests.fixtures.small.Fixtures.Models
gen() { (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen "$@"); }
(cd "$root/dev" && lake build -q $at.ChainAnswers && lake env lean --run ../${at//.//}/ChainAnswers.lean) > "$work/lean"
[ "$(wc -l < "$work/lean")" = 9 ] || { echo "models chain: Lean has no answers"; exit 1; }
for m in B A G H I; do gen "$at.$m.Api" --to "$lang" --out "$work/ok" > "$work/$m.log" 2>&1 || { cat "$work/$m.log"; exit 1; }; done
cp -r "$work/ok" "$work/stale"
run() {
  cd "$work/ok"
  case $lang in
    ts) cp "$host/main.ts" . && echo '{"type":"module"}' > package.json &&
        tsc main.ts --outDir ../js --module nodenext --target es2022 --moduleResolution nodenext --rewriteRelativeImportExtensions --strict --noUnusedLocals --skipLibCheck && node ../js/main.js ;;
    py) cp "$host/main.py" . && ln -s ok ../genpy && cd .. && PYTHONPATH=. python -m genpy.main && mypy --strict --no-incremental -m genpy.main >&2 ;;
    rb) cp "$host/main.rb" . && ruby -w main.rb ;;
    go) mkdir host && cp "$host/main.go" host && go vet ./... && [ -z "$(gofmt -l .)" ] && go run ./host ;;
    java) cp "$host/Main.java" . && javac --release 21 -Xlint:all -Werror -d ../classes $(find . -name "*.java") && java -cp ../classes Main ;;
    rs) mkdir examples && cp "$host/host.rs" examples && CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$work/target}" RUSTFLAGS="-D warnings" cargo run -q --example host ;;
  esac
}
(run) > "$work/answers" 2> "$work/run.log" || { echo "models chain: $lang doesn't run"; cat "$work/run.log"; exit 1; }
diff -u "$work/lean" "$work/answers" || { echo "models chain: $lang doesn't answer as Lean does"; exit 1; }
# (a line more, at the end of B's file)
b="$(find "$work/stale" -type f -ipath "*/models/b/*" -name "*.$lang" -not -name "__init__*")"
case $lang in
  ts) more="export const stale = 1;" ;; py) more="stale = 1" ;; rb) more="STALE = 1" ;; go) more="var Stale = 1" ;; java) more="class Stale {}" ;; rs) more="pub const STALE: u8 = 1;" ;;
esac
[ -f "$b" ] || { echo "models chain: which is B's file? $b"; exit 1; }
echo "$more" >> "$b"
if gen $at.G.Api --to "$lang" --out "$work/stale" > "$work/stale.log" 2>&1; then
  echo "models chain: gen of G accepted a stale B file two models down"; exit 1
fi
grep -q "differs from what this leanto generates for $at.B.Api" "$work/stale.log" || { cat "$work/stale.log"; exit 1; }
echo "models chain: $lang answers as Lean does, and G's gen checks B's file through A"
