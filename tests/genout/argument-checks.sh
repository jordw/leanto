#!/bin/bash
# The contract's line on what is checked at the call is true in each language: TypeScript, Python, Ruby and Java test the arguments.
#   bash tests/genout/argument-checks.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/argument-checks"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$2"; exit 1; }
M=tests.fixtures.machine.ArgumentChecks
dev_build $M
a=(); for l in ts go py rb java rs; do a+=(--to $l --out "$d/$l"); done
leanto gen $M "${a[@]}" --proofs $M > "$d/log" 2>&1 || fail "gen failed" "$d/log"
for l in ts go py rb java rs; do
  f="$(grep -rl "Contract:" "$d/$l" | grep "\.$l$")"
  want="checked at the call: argument types only"
  if [ $l = rb ]; then
    # (the method for callers that have checked says that it doesn't, and only that one)
    grep -B8 "def unchecked_most" "$f" | grep -q "checked at the call: nothing; \`most\` checks the arguments" || fail "rb: unchecked_most says that it checks" "$f"
    [ "$(grep -c "checked at the call: nothing" "$f")" = 1 ] || fail "rb: another method says that it doesn't check" "$f"
    sed -i "/checked at the call: nothing/d" "$f"
  fi
  [ "$(grep -c "\(  \|	\)checked at the call: " "$f")" = "$(grep -c "$want" "$f")" ] || fail "$l: it says something else of the arguments" "$f"
  grep -q "$want" "$f" || fail "$l: it doesn't say: $want" "$f"
  grep -q "refined argument types (not checked at the call.*ok : opens ≤ closes" "$f" || fail "$l: it doesn't say that the window's proof isn't checked" "$f"
  ! grep -qi "JSON" "$f" || fail "$l: it speaks of decoders" "$f"
  # that the function has such checks, or has none
  case $l in rb) grep -qF 'Rt.one_of(r, [:broken, :late], "r")' "$f" || fail "rb: no check of the reason" "$f";;
    ts|py|java) grep -q "pay: r\|Reason" <(grep -i "refused\|one_of" "$f") || fail "$l: no check of the reason" "$f";;
    go) grep -A1 "if !isReason(r)" "$f" | grep -q 'panic("Pay: r: expected' || fail "go: no check of the reason" "$f";;
    rs) ! grep -qi "refused" "$f" || fail "rs: it has a check: its compiler does that" "$f";; esac
done
echo "genout argument checks: passed"
