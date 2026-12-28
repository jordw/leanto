#!/usr/bin/env bash
# Projects of three models that use each other, each model generated in six languages, in one directory per language: what gen writes
# compiles with the language's strictest checks, and says what Lean says. In the dev image:
#   bin/dev bash tests/projects/run.sh <first seed> <how many> [<scratch dir>]   random ones (make.py): gen may refuse a model; that is printed
#   bin/dev bash tests/projects/run.sh cases [<scratch dir>]                     those in cases/: gen takes every one
# KEEP_GOING=1 prints every failure's log in full; the files stay in the scratch directory.
set -euo pipefail
cd "$(dirname "$0")/../.."
root="$(pwd)"; first="${1:-1}"
if [ "$first" = cases ]; then out="${2:-}"; else count="${2:-10}"; out="${3:-}"; fi
out="${out:-${TMPDIR:-/tmp}/leanto-projects}"
rm -rf "$out"; mkdir -p "$out/lean" "$out/log"; out="$(cd "$out" && pwd)"
py=$(command -v python3 || command -v python)
export LEANTO_KERNEL="${LEANTO_KERNEL-skip}" CARGO_TARGET_DIR="$out/rs-target" LEANTO_SCRATCH="$out" root out py
jobs="${JOBS:-$(nproc)}"
if [ "$first" = cases ]; then
  cp -r tests/projects/cases/P* "$out/lean/"; "$py" tests/projects/make.py "$out/lean" "$root"
  ids="$(ls tests/projects/cases | sed -n 's/^P\(.*\)A$/\1/p')"
else
  "$py" tests/projects/make.py "$out/lean" "$root" "$first" "$count"; ids="$(seq "$first" $((first + count - 1)))"
fi
cp lean-toolchain "$out/lean/"
echo "== projects: $(wc -w <<< "$ids"): Lean"
(cd "$out/lean" && lake build -q leanto/leanto $(ls -d P*)) > "$out/log/lean" 2>&1 || { tail -40 "$out/log/lean"; exit 1; }
langs="ts py rb go java rs"
project() {
  s=$1; cd "$out/lean"
  gen() { lake env "$root/.lake/build/bin/leanto" gen "$@"; }
  "$py" "$root/tests/projects/hosts.py" lean - P${s}A P${s}B P${s}C > "$out/log/P$s.lean"
  lake env lean --run "$out/log/P$s.lean" > "$out/log/P$s.expected" 2>&1 || { touch "$out/log/P$s-lean.bad"; cp "$out/log/P$s.expected" "$out/log/P$s-lean.compile"; return; }
  for x in A B C; do
    to=""; left=""
    for l in $langs; do [ -s "$out/log/P$s-$l.refused" ] || { to="$to --to $l --out $out/gen/P$s/$l"; left="$left $l"; }; done
    [ -n "$to" ] || break
    # (all at once; where one is refused, nothing is written, and each has a gen of its own)
    gen P$s$x.Api $to > "$out/log/P$s$x.gen" 2>&1 || for l in $left; do
      gen P$s$x.Api --to $l --out "$out/gen/P$s/$l" > "$out/log/P$s$x-$l.gen" 2>&1 || cp "$out/log/P$s$x-$l.gen" "$out/log/P$s-$l.refused"
    done
  done
  for l in $langs; do
    [ -d "$out/gen/P$s/$l" ] || continue
    (cd "$out/gen/P$s/$l" && compile_$l && says $l) > "$out/log/P$s-$l.compile" 2>&1 && touch "$out/log/P$s-$l.ok" || touch "$out/log/P$s-$l.bad"
  done
}
# What the generated code says, of the models that are there, is what Lean says.
says() {
  local models; models="$("$py" "$root/tests/projects/hosts.py" $1 . P${s}A P${s}B P${s}C)"
  grep -E "^(${models// /|}) " "$out/log/P$s.expected" > "$out/log/P$s-$1.expected"
  run_$1 > "$out/log/P$s-$1.said" || return 1
  diff "$out/log/P$s-$1.expected" "$out/log/P$s-$1.said" | cut -c1-600 | head -20
  [ "${PIPESTATUS[0]}" = 0 ] || { echo "the answers differ from Lean's"; return 1; }
}
compile_ts() { echo '{"type":"module"}' > package.json && sed 's#"include".*#"include": ["**/*.ts"]#' "$root/tests/fixtures/small/config/tsconfig.json" > tsconfig.json && tsc -p .; }
# Of an enumeration's value in a class of another's in a sum (`Except String (List Side)`), pyright alone makes a class of any `str`, though the
# function's type says which it is. mypy and Python take it: those are counted, by the rules that such a message can have.
compile_py() {
  cp "$root/tests/fixtures/small/config/pyrightconfig.json" .; timeout 600 mypy --strict --cache-dir "$out/mypy-$$" . || return 1
  timeout 600 pyright > pyright.log && return
  cat pyright.log
  ! grep -E '^  [^ ].* - error:' -A40 pyright.log | grep -oE '\(report[A-Za-z]+\)' | grep -qvE 'report(Argument|Assignment|Return|UnknownVariable|UnknownArgument)Type\)' || return 1
  grep -qE '"[^"]*\bstr\b[^"]*" is not assignable to' pyright.log || return 1
  touch "$out/log/P$s-py.widened"
}
compile_rb() { for f in $(find . -name '*.rb'); do o="$(ruby -w -e "require \"$f\"" 2>&1)"; [ -z "$o" ] || { echo "$o"; return 1; }; done; rbs -I sig validate; }
# (the first `go` of a day deletes what is old from its cache, and those beside it would find files missing)
[ ! -w "${GOCACHE:-/nonexistent}/trim.txt" ] || date +%s > "$GOCACHE/trim.txt"
compile_go() { [ -z "$(gofmt -l .)" ] || { gofmt -d .; return 1; }; go vet ./...; }
compile_java() { javac --release 21 -Xlint:all -Werror -d "$out/classes/$s" $(find . -name '*.java'); }
compile_rs() { RUSTFLAGS="-D warnings" cargo check -q; }
run_ts() { timeout 300 node --experimental-strip-types --no-warnings host.ts; }
run_py() { (cd .. && timeout 300 "$py" -m py.host); }
run_rb() { timeout 300 ruby host.rb; }
run_go() { timeout 600 go run ./host; }
run_java() { javac --release 21 -d "$out/classes/$s" -cp "$out/classes/$s" Host.java && timeout 300 java -cp "$out/classes/$s" Host; }
run_rs() { RUSTFLAGS="-D warnings" timeout 900 cargo run -q --example host; }
export -f project says compile_ts compile_py compile_rb compile_go compile_java compile_rs run_ts run_py run_rb run_go run_java run_rs; export langs
echo "== projects: gen, compile and run"
xargs -P "$jobs" -I{} bash -c 'project {}' <<< "$ids"
cd "$out/log"; shopt -s nullglob
refused=(*.refused); bad=(*.bad); ok=(*.ok); widened=(*.widened)
for f in "${refused[@]}"; do echo "refused: ${f%.refused}: $(grep -m1 -E 'error|leanto:' "$f" | cut -c1-${WIDTH:-300})"; done
for f in "${bad[@]}"; do echo "== FAILS: ${f%.bad}"; if [ -n "${KEEP_GOING:-}" ]; then cat "${f%.bad}.compile"; else head -20 "${f%.bad}.compile" | cut -c1-400; fi; done
[ ${#widened[@]} = 0 ] || echo "pyright alone takes an enumeration for any str in: ${widened[*]%.widened}"
echo "projects: ${#ok[@]} compile and say what Lean says, ${#refused[@]} refused, ${#bad[@]} fail"
[ ${#bad[@]} = 0 ] && [ ${#ok[@]} != 0 ] && { [ "$first" != cases ] || [ ${#refused[@]} = 0 ]; }
