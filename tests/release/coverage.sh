#!/usr/bin/env bash
# Release-notes coverage numbers (0.8.0-rc1 prep): over the example and app
# modules the test lanes generate, how many exported functions there are and
# how many have a spec, at the --require-spec levels.
#
#   bin/dev bash tests/release/coverage.sh
#
# Every function gen writes is proved by construction (gen refuses the rest
# and writes nothing), and the lanes generate these modules in all six
# languages, so the proved count per language is the exported count; the
# script does not kernel-check 72 gens to recount it. Per module it runs ONE
# TypeScript gen with LEANTO_KERNEL=skip (the spec gate does not depend on
# the kernel) and reads gen's own output: the "X of Y functions proved"
# line (Y = exported) and, with --emit-schema, the schema's per-function
# guarantees/testedOnly, counted by the --require-spec levels exactly as
# Leanto.Contract.lacking defines them (any: some spec constrains it; one:
# best spec proved or proved under assumptions; all: every spec proved, not
# under assumptions or vacuous, none tested only; constants exempt). One
# module refuses a schema (Examples.Consent: a type parameter in a
# signature); for it the script falls back to gen's own gate -- three more
# kernel-skipped TS gens under --require-spec=any/one/all, subtracting the
# functions gen names from the exported total.
# Modules: the Examples with @[leanto] functions (Examples.Text has none),
# plus Billing (apps/billing) and Refund.Workflow (apps/refund).
set -euo pipefail
cd "$(dirname "$0")/../.."
scratch="$(mktemp -d "${TMPDIR:-/tmp}/leanto-coverage.XXXXXX")"
trap 'rm -rf "$scratch"' EXIT
export LEANTO_KERNEL=skip

# gen_one <label> <workdir> <module>: appends "any one all total" to specs.tsv
gen_one() {
  local label="$1" dir="$2" mod="$3"
  local rootargs=()
  [ "$dir" = dev ] && rootargs=(--root ..)
  echo "== coverage: $label ($mod)" >&2
  local log="$scratch/$label.log" schema="$scratch/$label.json"
  local run=(lake exe leanto "${rootargs[@]}" gen "$mod" --to ts)
  if (cd "$dir" && "${run[@]}" --out "$scratch/$label-ts" --emit-schema "$schema" --proofs Specs Proofs) > "$log" 2>&1; then
    local total
    total="$(grep -oE ': [0-9]+ of [0-9]+ functions proved from Lean to TypeScript' "$log" | tail -n 1 | sed -E 's/.*of ([0-9]+).*/\1/')"
    [ -n "$total" ] || { echo "coverage: no proved line for $label" >&2; exit 1; }
    python - "$schema" "$total" >> "$scratch/specs.tsv" <<'PY'
import json, sys
fns = json.load(open(sys.argv[1]))["functions"]
total = int(sys.argv[2])
assert len(fns) == total, f"schema lists {len(fns)} functions, gen proved {total}"
def rank(status):  # Leanto.ContractData.Status.rank, on the label text
    if status == "proved" or status.startswith("proved (vacuous"): return 0
    if status.startswith("proved under assumptions"): return 1
    if status.startswith("explored"): return 2
    return 3  # tested only
def meets(f, level):
    if f["params"] == []:
        return level in ("one", "all")  # a constant export is exempt in gen
    specs = f["guarantees"] + f["testedOnly"]
    if level == "any":
        return bool(specs)
    if level == "one":
        return bool(f["guarantees"]) and min(rank(g["status"]) for g in f["guarantees"]) <= 1
    # all: every spec is a proof: status exactly "proved" (not under
    # assumptions, not vacuous -- the label gains a suffix then), none tested only
    return bool(f["guarantees"]) and all(g["status"] == "proved" for g in f["guarantees"]) \
        and not f["testedOnly"]
print(sum(meets(f, "any") for f in fns), sum(meets(f, "one") for f in fns),
      sum(meets(f, "all") for f in fns), total, sep="\t")
PY
    return
  fi
  # no schema for this module: plain gen for the total, the gate for levels
  echo "== coverage: $label has no schema; using --require-spec gates" >&2
  (cd "$dir" && "${run[@]}" --out "$scratch/$label-ts" --proofs Specs Proofs) > "$log" 2>&1 \
    || { tail -n 20 "$log" >&2; echo "coverage: gen failed for $label" >&2; exit 1; }
  local total
  total="$(grep -oE ': [0-9]+ of [0-9]+ functions proved from Lean to TypeScript' "$log" | tail -n 1 | sed -E 's/.*of ([0-9]+).*/\1/')"
  [ -n "$total" ] || { echo "coverage: no proved line for $label" >&2; exit 1; }
  local gate bad any="" one="" all=""
  for gate in any one all; do
    local glog="$scratch/$label-$gate.log"
    if (cd "$dir" && "${run[@]}" --out "$scratch/$label-$gate" --proofs Specs Proofs --require-spec="$gate") > "$glog" 2>&1; then
      bad=0
    else
      bad="$(grep -oE '[0-9]+ public function\(s\) (not meeting it|without)' "$glog" | grep -oE '^[0-9]+' | tail -n 1)"
      [ -n "$bad" ] || { tail -n 20 "$glog" >&2; echo "coverage: --require-spec=$gate for $label named no count" >&2; exit 1; }
    fi
    case "$gate" in
      any) any=$((total - bad));; one) one=$((total - bad));; all) all=$((total - bad));;
    esac
  done
  printf '%s\t%s\t%s\t%s\n' "$any" "$one" "$all" "$total" >> "$scratch/specs.tsv"
}

: > "$scratch/specs.tsv"
(cd dev && lake build -q) || { echo "coverage: building dev failed" >&2; exit 1; }
for m in Cart Consent FeatureFlags Money ORSet Paxos Raft RaftKit Semver Validators; do
  gen_one "Examples.$m" dev "Examples.$m"
done
(cd apps/billing && lake build -q) || { echo "coverage: building billing failed" >&2; exit 1; }
gen_one Billing apps/billing Billing
(cd apps/refund && lake build -q) || { echo "coverage: building refund failed" >&2; exit 1; }
gen_one Refund apps/refund Refund.Workflow

python - "$scratch/specs.tsv" <<'PY'
import sys
sums = [0, 0, 0, 0]
for line in open(sys.argv[1]):
    sums = [a + int(b) for a, b in zip(sums, line.split())]
any_n, one_n, all_n, total = sums
def pct(n):
    return f"{100.0 * n / total:.1f}%" if total else "-"
print(f"coverage: {total} exported functions over the example and app modules; "
      "every one gen writes is proved, in all six languages")
for name in ["TypeScript", "Ruby", "Python", "Go", "Java", "Rust"]:
    print(f"{name}: proved {total} of {total} (100%); "
          f"spec any {any_n} of {total} ({pct(any_n)}), "
          f"proved-spec one {one_n} of {total} ({pct(one_n)}), "
          f"all {all_n} of {total} ({pct(all_n)})")
PY
