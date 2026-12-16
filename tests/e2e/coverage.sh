#!/usr/bin/env bash
# Proved end to end (docs/end-to-end.md; Leanto/EndToEnd.lean):
# how many exported functions of a module (default Fixtures, which imports
# Examples) are proved end to end in TypeScript, Rust, Go, Java and Ruby, and, for the
# rest, the first link of the chain that fails, bucketed. A measurement, not
# a pass/fail check: run by hand, from the repository root, after the dev
# package is built (`bin/dev --dev lake build`):
#   bin/dev bash tests/e2e/coverage.sh [<Module>]
# One `leanto batch` (one import, one lowering, one --validate for both
# languages) writes each function's verdict to LEANTO_E2E_LOG; the generated
# code goes to a scratch directory and is removed.
set -euo pipefail
cd "$(dirname "$0")/../.."
mod="${1:-Fixtures}"
work="$(mktemp -d -t leanto-e2e.XXXXXX)"
trap 'rm -rf "$work"' EXIT
log="$work/e2e.log"
{
  printf '%s\t%s\t%s\n' "" "" "gen $mod --to ts --out $work/ts --validate"
  printf '%s\t%s\t%s\n' "" "" "gen $mod --to rs --out $work/rs --validate --borrow-params"
  printf '%s\t%s\t%s\n' "" "" "gen $mod --to go --out $work/go --validate"
  printf '%s\t%s\t%s\n' "" "" "gen $mod --to java --out $work/java --validate"
  printf '%s\t%s\t%s\n' "" "" "gen $mod --to rb --out $work/rb --validate"
} > "$work/jobs"
(cd dev && LEANTO_E2E_LOG="$log" lake exe leanto batch "$work/jobs") > "$work/codes"
if grep -qv '^0	' "$work/codes"; then
  echo "tests/e2e/coverage.sh: a gen job failed:" >&2; cat "$work/codes" >&2; exit 1
fi
py="$(command -v python3 || command -v python)"
"$py" - "$log" "$mod" <<'PY'
import collections, re, sys
log, mod = sys.argv[1], sys.argv[2]
rows = collections.defaultdict(list)
for line in open(log):
    parts = line.rstrip("\n").split("\t")
    rows[parts[0]].append(parts[1:])
names = {"ts": "TypeScript", "rs": "Rust", "go": "Go", "java": "Java", "rb": "Ruby"}
for lang in ("ts", "rs", "go", "java", "rb"):
    rs = rows.get(lang, [])
    ok = [r for r in rs if r[1] == "proved"]
    print(f"{names[lang]}: {len(ok)} of {len(rs)} exported functions of {mod} proved end to end")
    gaps = [r for r in rs if r[1] != "proved"]
    by_link = collections.Counter(r[1] for r in gaps)
    for link, n in by_link.most_common():
        print(f"  {n:5d}  {link}")
        # the reason, without the function it names
        why = collections.Counter(re.sub(r"changed \S+$", "changed it", re.sub(r"^\S+: ", "", r[2]))
                                  for r in gaps if r[1] == link)
        for w, k in why.most_common(8):
            print(f"         {k:5d}  {w}")
PY
