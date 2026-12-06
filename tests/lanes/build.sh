# Lane build: runs first, alone; every other lane uses what it leaves.
#   lake build of leanto and of the dev package (dev/: the examples,
#   fixtures, specs and proofs; it also runs the @[leanto] elaboration-time
#   checks and Proofs/Axioms.lean), leanto check and summary of Specs,
#   proposals and Proofs, the Lean-side tests (tests/lean), then generation:
#   every `leanto gen` and `dump-ir` of the Fixtures roots, one process per
#   module (leanto batch), into $LEANTO_SCRATCH/gen; then the snapshots
#   (tests/ir, tests/errors, tests/<lang>/gen) must match,
#   docs/costs.md must list every primitive, and @[leanto] must be the API
#   (tests/visibility.sh).
# Only the languages of the run's lanes are generated and compared (all six
# when fuzz runs: it runs every language; Ruby for rbs too).
. tests/lanes/lib.sh

# The backends embed runtime/*/, and `leanto init` templates/, with
# include_str, which Lake's content hashes don't track: rebuild them whenever
# one of those files changes.
sum="$(find runtime templates -type f | sort | xargs cat | cksum)"
if [ "$(cat .lake/runtime.cksum 2>/dev/null)" != "$sum" ]; then
  rm -rf .lake/build/lib/lean/Leanto/Backend .lake/build/ir/Leanto/Backend .lake/build/bin
  rm -f .lake/build/lib/lean/Leanto/Scaffold.* .lake/build/ir/Leanto/Scaffold.*
  mkdir -p .lake && echo "$sum" > .lake/runtime.cksum
fi

# The package hosts require (lakefile.toml) is the `Leanto` library and the
# `leanto` command only: everything else is in dev/, so its module names
# (Specs.*, Examples.*) never clash with a host's.
libs="$(sed -n 's/^name = "\(.*\)"$/\1/p' lakefile.toml | LC_ALL=C sort | tr '\n' ' ')"
if [ "$libs" != "Leanto leanto leanto " ]; then
  echo "lakefile.toml declares more than the Leanto library and the leanto command: $libs" >&2; exit 1
fi

# Before dev/ existed these were built into the root package's output, where
# a host's `lake env` still finds them: remove any left from then.
for m in Examples Fixtures Specs Proofs Corpus Explore; do
  rm -rf ".lake/build/lib/lean/$m" ".lake/build/lib/lean/$m".* ".lake/build/ir/$m" ".lake/build/ir/$m".*
done
rm -f .lake/build/bin/leanto-explore*

step "lake build (leanto, then dev/)"
lake build 2>&1 | grep -v '^✔' || true
(cd dev && lake build 2>&1 | grep -v '^✔') || true
(cd dev && lake build > /dev/null)

checks=true; [ "${LEANTO_BUILD_CHECKS:-1}" = 0 ] && checks=false
if $checks; then
step "leanto check Specs proposals Proofs (every spec proved, no sorry, standard axioms)"
if out="$(leanto --root .. check Specs proposals Proofs)"; then echo "$out" | tail -n 1
else echo "$out"; exit 1; fi
leanto --root .. summary Specs proposals Proofs > /dev/null

step "Lean-side tests (tests/lean: the JSON decoder, workflow runs and replay)"
for f in tests/lean/*.lean; do (cd dev && lake env lean "/work/$f"); done
fi

# --- generation ---
langs=""
for l in ts rb py java go rs; do
  if has_lane "$l" || has_lane fuzz || { [ $l = rb ] && has_lane rbs; }; then langs="$langs $l"; fi
done
g="$S/gen"; e="$S/errors"
rm -rf "$g" "$e" "$S/batch"; mkdir -p "$g" "$e" "$S/batch"
# job <module> <expected exit> <stdout> <stderr> <command...>: a line of the
# module's `leanto batch` file, and of the exit codes it must print
job() {
  local f; f="$S/batch/$(echo "$1" | tr . _)"
  printf '%s\t%s\t%s\n' "$3" "$4" "${*:5}" >> "$f.jobs"
  printf '%s\t%s\n' "$2" "${*:5}" >> "$f.want"
}
# Every language is generated from one root, Fixtures (the test inputs and
# the Examples), so each gets one tree: $g/<lang>, compared with tests/<lang>/gen.
job Fixtures 0 "$S/Fixtures.json" "" dump-ir Fixtures
for l in $langs; do job Fixtures 0 "" "" gen Fixtures --to "$l" --out "$g/$l"; done
# located errors of lowering
job Fixtures.Unsupported 1 "" "$e/Unsupported.txt" dump-ir Fixtures.Unsupported
# codecs that could not check what the types promise are refused, with
# located errors; --no-codecs generates the rest
job Fixtures.CodecUnsupported 1 "" "$e/CodecUnsupported.txt" gen Fixtures.CodecUnsupported --to ts --out "$S/cu"
job Fixtures.CodecUnsupported 0 "" "" gen Fixtures.CodecUnsupported --to ts --out "$S/cu" --no-codecs
# two modules that get one file in some languages (Fixtures/ModuleClash.lean)
for l in ts rb py go java rs; do
  job Fixtures.ModuleClash.Root - "" "$e/clash-$l.err" gen Fixtures.ModuleClash.Root --to "$l" --out "$S/clash/$l"
done
if has_lane java; then
  # Java only: types named like type parameters (Fixtures/JavaTypeVars.lean)
  job Fixtures.JavaTypeVars 0 "" "" gen Fixtures.JavaTypeVars --to java --out "$g/javatv"
fi
if has_lane py; then
  # shapes only Python is tested on so far (Fixtures/PyOnly.lean)
  job Fixtures.PyOnly 0 "" "" gen Fixtures.PyOnly --to py --out "$g/pyonly"
  # two modules that would be one Python file: an error, not one file over
  # the other (Fixtures/PyClash.lean)
  job Fixtures.PyClash 1 "" "$e/PyClash.txt" gen Fixtures.PyClash --to py --out "$S/pyclash"
fi
if has_lane rs; then
  # a type parameter named like a type of the crate (α is A_ next to struct A)
  job Fixtures.PyOnly 0 "" "" gen Fixtures.PyOnly --to rs --out "$g/pyonlyrs"
  # a crate of plain numbers has no bignum dependency; string positions
  # alone still turn on Nat
  job Fixtures.PlainNumbers 0 "" "" gen Fixtures.PlainNumbers --to rs --out "$g/plainrs"
  job Fixtures.PlainStrPos 0 "" "" gen Fixtures.PlainStrPos --to rs --out "$g/plainposrs"
fi
step "generate: leanto batch, one process per module ($(ls "$S"/batch/*.jobs | wc -l) modules)"
ls "$S"/batch/*.jobs | sed 's/\.jobs$//' | xargs -P "$jobs" -I{} sh -c \
  '(cd /work/dev && lake exe leanto batch {}.jobs) > {}.got 2> {}.err || echo "leanto batch exited $?" >> {}.err'
for want in "$S"/batch/*.want; do
  b="${want%.want}"
  # ModuleClash's exit codes go into its snapshot, not this comparison
  if ! diff <(grep -v '^-' "$want") <(grep -v 'ModuleClash.Root' "$b.got") > /dev/null || [ -s "$b.err" ]; then
    echo "leanto batch $(basename "$b"): exit codes (want, got):" >&2
    diff "$want" "$b.got" >&2 || true; cat "$b.err" >&2
    for f in "$e"/*; do echo "--- $f" >&2; cat "$f" >&2; done
    exit 1
  fi
done
grep 'ModuleClash.Root' "$S/batch/Fixtures_ModuleClash_Root.got" | while IFS="$(printf '\t')" read -r code cmd; do
  l="$(echo "$cmd" | sed 's/.* --to \([a-z]*\) .*/\1/')"
  if [ "$code" = 0 ]; then echo "$l: ok"; else echo "$l: failed"; fi
  cat "$e/clash-$l.err"
done > "$e/ModuleClash.txt"

step "snapshots"
check "$S/Fixtures.json" tests/ir/Fixtures.json
for f in Unsupported CodecUnsupported ModuleClash; do check "$e/$f.txt" "tests/errors/$f.txt"; done
for l in $langs; do check "$g/$l" "tests/$l/gen"; done
if has_lane py; then
  check "$g/pyonly" tests/py/pyonly
  check "$e/PyClash.txt" tests/errors/PyClash.txt
fi
end_snapshots
# --- end generation ---

if $checks; then
step "docs/costs.md lists every primitive (tests/perf/check_costs.py)"
python tests/perf/check_costs.py
step "visibility (@[leanto] is the API: tests/visibility.sh)"
bash tests/visibility.sh
fi

if has_lane runtimes; then
  # the networked half of the runtimes lane, which runs with no network
  step "the crates leanto-rt depends on, into Cargo's registry (tests/runtimes/fetch.sh)"
  sh tests/runtimes/fetch.sh "$S"
fi
