#!/usr/bin/env bash
# The verdict cache of the end-to-end measurement (Leanto/E2eCache.lean): a
# stale hit would be a false proof claim, so this checks that what a verdict
# depends on is in its key:
#   - nothing changed: every verdict is read;
#   - a callee changed: the callee and its caller are proved again, an
#     unrelated function is not;
#   - a lemma of the module changed: every function is proved again;
#   - the validator's own code changed (its sources are read from
#     LEANTO_E2E_SRC_ROOT, here a copy with one comment more): every function;
#   - a library module's .olean changed, and the toolchain (the unit test
#     tests/e2e/CacheUnit.lean);
#   - gen --validate, without --e2e-count, does not read or write the cache.
# Run from the repository root:  bin/dev bash tests/e2e/cache.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
root="$PWD"
probe=Fixtures/E2eCacheProbe
work="$(mktemp -d -t leanto-e2e-cache.XXXXXX)"
cleanup() {
  rm -f "$root/$probe.lean" "$root"/.lake/build/lib/lean/Fixtures/E2eCacheProbe.* \
    "$root"/dev/.lake/build/lib/lean/Fixtures/E2eCacheProbe.* 2>/dev/null || true
  rm -rf "$work"
}
trap cleanup EXIT
cache="$work/cache"
fail=0
say() { echo "cache.sh: $*"; }
check() { # check <what> <expected hits> <expected misses> <stderr file>
  local line; line="$(grep 'e2e cache' "$4" | head -1)"
  if [[ "$line" == *": $2 hit(s), $3 miss(es)"* ]]; then say "ok: $1 ($2 hit(s), $3 miss(es))"
  else say "FAIL: $1: wanted $2 hit(s), $3 miss(es); got: ${line:-nothing}"; fail=1; fi
}
write_probe() { # write_probe <helper's constant> <extra>
  cat > "$root/$probe.lean" <<LEAN
import Leanto
namespace Fixtures.E2eCacheProbe
@[leanto] def helper (n : Nat) : Nat := n + $1
@[leanto] def caller (n : Nat) : Nat := helper n * 2
@[leanto] def other (n : Nat) : Nat := n * 3 + 1
$2
end Fixtures.E2eCacheProbe
LEAN
  (cd dev && lake build Fixtures.E2eCacheProbe >"$work/build.log" 2>&1) || { cat "$work/build.log"; exit 1; }
}
measure() { # measure <name> [env...]: one gen --e2e-count of the probe, its stderr in $work/<name>.err
  local name=$1; shift
  printf '\t%s\tgen Fixtures.E2eCacheProbe --to go --out %s/out --e2e-count %s\n' "$work/$name.err" "$work" "$cache" > "$work/$name.jobs"
  (cd dev && env "$@" LEANTO_E2E_LOG="$work/$name.log" lake exe leanto batch "$work/$name.jobs" >"$work/$name.codes" 2>&1)
  grep -q '^0	' "$work/$name.codes" || { say "FAIL: $name: gen failed"; cat "$work/$name.codes" "$work/$name.err"; fail=1; }
}

write_probe 1 ""
measure cold X=1;      check "first run proves everything" 0 3 "$work/cold.err"
measure warm X=1;      check "nothing changed" 3 0 "$work/warm.err"
[ ! -e "$work/out" ] || { say "FAIL: --e2e-count wrote generated code"; fail=1; }
cmp -s "$work/cold.log" "$work/warm.log" || { say "FAIL: the cached verdicts differ from the proved ones"; diff "$work/cold.log" "$work/warm.log"; fail=1; }

write_probe 2 ""
measure callee X=1;    check "a callee changed (it and its caller miss, the unrelated one hits)" 1 2 "$work/callee.err"

write_probe 2 "theorem probe_lemma : 1 + 1 = 2 := rfl"
measure lemma X=1;     check "a theorem of the module was added" 0 3 "$work/lemma.err"
write_probe 2 "theorem probe_lemma : 2 + 2 = 4 := rfl"
measure lemma2 X=1;    check "a theorem of the module changed" 0 3 "$work/lemma2.err"
measure lemma3 X=1;    check "…and then nothing changed" 3 0 "$work/lemma3.err"

rm -rf "$work/src"; mkdir -p "$work/src"
cp -r Leanto "$work/src/Leanto"; mkdir -p "$work/src/Correctness"; cp -r Correctness/Validate "$work/src/Correctness/Validate" 2>/dev/null || true
echo "-- a change to the validator" >> "$work/src/Leanto/Validate.lean"
measure validator LEANTO_E2E_SRC_ROOT="$work/src"; check "the validator's source changed" 0 3 "$work/validator.err"
echo "-- a change to what the validator imports" >> "$work/src/Leanto/Denote.lean"
rm -rf "$cache"; measure d1 LEANTO_E2E_SRC_ROOT="$work/src"
echo "-- one more" >> "$work/src/Leanto/Denote.lean"
measure d2 LEANTO_E2E_SRC_ROOT="$work/src"; check "a module the validator imports changed (Denote.lean)" 0 3 "$work/d2.err"

# the cache serves the measurement only: gen --validate never reads it
before="$(ls "$cache" | wc -l)"
printf '\t%s\tgen Fixtures.E2eCacheProbe --to go --out %s/out2 --validate\n' "$work/v.err" "$work" > "$work/v.jobs"
(cd dev && lake exe leanto batch "$work/v.jobs" >"$work/v.codes" 2>&1)
[ "$(ls "$cache" | wc -l)" = "$before" ] && ! grep -q 'e2e cache' "$work/v.err" \
  && say "ok: gen --validate does not use the cache" || { say "FAIL: gen --validate touched the cache"; fail=1; }

(cd dev && lake env lean --run "$root/tests/e2e/CacheUnit.lean") || { say "FAIL: the unit test"; fail=1; }
[ $fail = 0 ] && say "all checks passed" || { say "FAILED"; exit 1; }
