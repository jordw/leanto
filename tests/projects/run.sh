#!/usr/bin/env bash
# Random projects of three models (make.py), each model generated in six languages, in one directory per language: what gen writes compiles
# with the language's strictest checks, and says what Lean says. gen may refuse a model; the refusals are printed. In the dev image:
#   bin/dev bash tests/projects/run.sh <first seed> <how many> [<scratch dir>]
# KEEP_GOING=1 prints every failure's log in full; the files stay in the scratch directory.
set -euo pipefail
cd "$(dirname "$0")/../.."
root="$(pwd)"; first="${1:-1}"; count="${2:-10}"; out="${3:-${TMPDIR:-/tmp}/leanto-projects}"
rm -rf "$out"; mkdir -p "$out/lean" "$out/log"; out="$(cd "$out" && pwd)"
py=$(command -v python3 || command -v python)
export LEANTO_KERNEL="${LEANTO_KERNEL-skip}" CARGO_TARGET_DIR="$out/rs-target" LEANTO_SCRATCH="$out" root out
jobs="${JOBS:-$(nproc)}"
"$py" tests/projects/make.py "$out/lean" "$root" "$first" "$count"
cp lean-toolchain "$out/lean/"
echo "== projects: $count from seed $first: Lean"
(cd "$out/lean" && lake build -q leanto/leanto $(ls -d P*)) > "$out/log/lean" 2>&1 || { tail -40 "$out/log/lean"; exit 1; }
langs="ts py rb go java rs"
project() {
  s=$1; cd "$out/lean"
  gen() { lake env "$root/.lake/build/bin/leanto" gen "$@"; }
  for l in $langs; do echo "" > "$out/log/P$s-$l.stop"; done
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
    (cd "$out/gen/P$s/$l" && compile_$l) > "$out/log/P$s-$l.compile" 2>&1 && touch "$out/log/P$s-$l.ok" || touch "$out/log/P$s-$l.bad"
  done
}
compile_ts() { echo '{"type":"module"}' > package.json && sed 's#"include".*#"include": ["**/*.ts"]#' "$root/tests/fixtures/small/config/tsconfig.json" > tsconfig.json && tsc -p .; }
compile_py() { cp "$root/tests/fixtures/small/config/pyrightconfig.json" . && { timeout 600 pyright > pyright.log || { cat pyright.log; return 1; }; } && timeout 600 mypy --strict --cache-dir "$out/mypy-$$" .; }
compile_rb() { for f in $(find . -name '*.rb'); do o="$(ruby -w -e "require \"$f\"" 2>&1)"; [ -z "$o" ] || { echo "$o"; return 1; }; done; rbs -I sig validate; }
compile_go() { [ -z "$(gofmt -l .)" ] || { gofmt -d .; return 1; }; go vet ./...; }
compile_java() { javac --release 21 -Xlint:all -Werror -d "$out/classes/$s" $(find . -name '*.java'); }
compile_rs() { RUSTFLAGS="-D warnings" cargo check -q; }
export -f project compile_ts compile_py compile_rb compile_go compile_java compile_rs; export langs
echo "== projects: gen and compile"
seq "$first" $((first + count - 1)) | xargs -P "$jobs" -I{} bash -c 'project {}'
cd "$out/log"; shopt -s nullglob
refused=(*.refused); bad=(*.bad); ok=(*.ok)
for f in "${refused[@]}"; do echo "refused: ${f%.refused}: $(grep -m1 -E 'error|leanto:' "$f" | cut -c1-${WIDTH:-300})"; done
for f in "${bad[@]}"; do echo "== DOES NOT COMPILE: ${f%.bad}"; if [ -n "${KEEP_GOING:-}" ]; then cat "${f%.bad}.compile"; else head -20 "${f%.bad}.compile" | cut -c1-400; fi; done
echo "projects: ${#ok[@]} compile, ${#refused[@]} refused, ${#bad[@]} do not compile"
[ ${#bad[@]} = 0 ] && [ ${#ok[@]} != 0 ]
