#!/bin/sh
# The Kani proofs of the Rust runtime's arithmetic islands (tests/kani/README.md).
# Run by slow.yml's job kani; also by hand: `tests/kani/run.sh [budget]`, with
# Kani 0.68.0 installed (README, "Running it").
#
#   proved.txt  every harness here must verify. A failure, a timeout or a
#               compile error fails the run.
#   open.txt    division and remainder: not proved yet (README, "Open"). They run
#               together under the budget (seconds, default 1800). A counterexample
#               fails the run. A harness that has no verdict when the budget ends
#               is reported as not finished: never as proved.
#
# Each list is one harness per line, by its full name (`cargo kani --list`).
# The logs go to $KANI_LOG_DIR (default: a new temporary directory, kept).
set -u
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here" || exit 2
budget="${1:-1800}"
logs="${KANI_LOG_DIR:-$(mktemp -d -t leanto-kani.XXXXXX)}"
mkdir -p "$logs"

# "name VERDICT" for each harness Kani finished, read from a log: a harness's
# verdict follows its "Checking harness" line.
verdicts() {
  awk '
    /^Checking harness /  { name = $3; sub(/\.\.\.$/, "", name) }
    /^VERIFICATION:-/     { if (name != "") { print name, ($0 ~ /SUCCESSFUL/ ? "SUCCESSFUL" : "FAILED"); name = "" } }
  ' "$1"
}

fail=0

echo "== proved: every harness must verify (proved.txt)"
set --
while IFS= read -r h; do [ -n "$h" ] && set -- "$@" --harness "$h"; done < proved.txt
cargo kani --exact "$@" > "$logs/proved.log" 2>&1
rc=$?
verdicts "$logs/proved.log" | sed 's/^/  /'
if [ "$rc" -ne 0 ]; then
  echo "  cargo kani exited $rc: see $logs/proved.log"; fail=1
fi
n_ok="$(verdicts "$logs/proved.log" | grep -c ' SUCCESSFUL$' || true)"
n_all="$(grep -c . proved.txt)"
echo "  $n_ok of $n_all proved harnesses SUCCESSFUL"
[ "$n_ok" -eq "$n_all" ] || fail=1

echo "== open: division and remainder, budget ${budget}s (open.txt)"
set --
while IFS= read -r h; do [ -n "$h" ] && set -- "$@" --harness "$h"; done < open.txt
timeout "$budget" cargo kani --exact "$@" > "$logs/open.log" 2>&1
rc=$?
if [ "$rc" -eq 124 ]; then
  echo "  the budget ended (${budget}s) before every harness had a verdict"
elif [ "$rc" -ne 0 ] && ! grep -q '^VERIFICATION:- FAILED' "$logs/open.log"; then
  echo "  cargo kani exited $rc without a verdict: see $logs/open.log"; fail=1
fi
verdicts "$logs/open.log" > "$logs/open.verdicts"
while IFS= read -r h; do
  v="$(awk -v n="$h" '$1 == n { print $2 }' "$logs/open.verdicts")"
  case "$v" in
    SUCCESSFUL) echo "  $h: SUCCESSFUL (proved)" ;;
    FAILED)     echo "  $h: FAILED (a counterexample: the spec or the island is wrong)"; fail=1 ;;
    *)          echo "  $h: not finished in the budget (not proved)" ;;
  esac
done < open.txt

echo "logs: $logs"
exit "$fail"
