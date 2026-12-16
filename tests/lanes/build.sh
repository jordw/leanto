# Lane build: runs first, alone; every other lane uses what it leaves.
#   lake build of leanto and of the dev package (dev/: the examples,
#   fixtures, specs and proofs; it also runs the @[leanto] elaboration-time
#   checks and Proofs/Axioms.lean), leanto check and summary of Specs,
#   proposals and Proofs, the Lean-side tests (tests/lean); then generation
#   (tests/lanes/gen.sh): the core trees in place, the other lanes' extra
#   trees in the scratch directory, the located errors, and the vectors,
#   whose checksums must match tests/vectors/SHA256SUMS; the error snapshots
#   (tests/errors) and the public API snapshots (tests/abi, tests/abi.sh)
#   must match; docs/costs.md lists every primitive, and every primitive
#   the lowering emits has a symbol in each backend's runtime (tests/prims/),
#   bin/bump-version --check passes for the next patch version, and
#   @[leanto] is the API (tests/visibility.sh).
# Only the languages the run's lanes use are generated (all six when bin/test
# runs every lane, or with --lang build).
# LEANTO_BUILD_CHECKS=0 (bin/test --no-build-checks: CI's lane jobs, after
# the build job ran them) skips the specs, tests/lean, docs/costs.md,
# bin/bump-version --check and visibility.
. tests/lanes/lib.sh
. tests/lanes/gen.sh
checks=true; [ "${LEANTO_BUILD_CHECKS:-1}" = 0 ] && checks=false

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
# `leanto` commands (`leanto`, `leanto-init`, `leanto-<lang>`) only:
# everything else is in dev/, so its module names (Specs.*, Examples.*)
# never clash with a host's.
libs="$(sed -n 's/^name = "\(.*\)"$/\1/p' lakefile.toml | LC_ALL=C sort | tr '\n' ' ')"
if [ "$(echo "$libs" | tr ' ' '\n' | grep -v '^$' | grep -cvx 'Leanto\|leanto\|leanto-[a-z]*')" != 0 ]; then
  echo "lakefile.toml declares more than the Leanto library and the leanto commands: $libs" >&2; exit 1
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

if $checks; then
  step "leanto check Specs proposals Proofs (every spec proved, no sorry, standard axioms)"
  if out="$(leanto --root .. check Specs proposals Proofs)"; then echo "$out" | tail -n 1
  else echo "$out"; exit 1; fi
  leanto --root .. summary Specs proposals Proofs > /dev/null

  step "Correctness/ (proofs about leanto itself): no sorry or axiom, runtime quotes current"
  bash tests/correctness/run.sh

  step "Correctness/Validate: the printed typed transcriptions regenerate unchanged (leanto dump-ir --lean)"
  bash tests/correctness/transcribe.sh

  step "Translation labels (gen --validate): proved and tested-only doc lines in six languages; a wrong transcription is not proved"
  bash tests/validate/run.sh

  step "The provable subset (leanto list --subset): In rows in and generated, Out rows out with their reasons"
  bash tests/subset/run.sh

  step "Lean-side tests (tests/lean: the JSON decoder, workflow runs and replay)"
  for f in tests/lean/*.lean; do (cd dev && lake env lean "/work/$f"); done
fi

# --- generation ---
# the languages the lanes of this run use
if [ "${LEANTO_GEN_ALL:-}" = 1 ] || has_lane fuzz || has_lane perf; then langs="ts rb py java go rs"
else
  langs=""
  for l in ts rb py java go rs; do has_lane "$l" && langs="$langs $l"; done
  has_lane rbs && [[ " $langs " != *" rb "* ]] && langs="$langs rb"
  # the demo site (lane apps) compiles the generated TypeScript
  has_lane apps && [[ " $langs " != *" ts "* ]] && langs="$langs ts"
fi
gen_core $langs
g="$S/gen"; e="$S/errors"
rm -rf "$g" "$e"; mkdir -p "$g" "$e"
# located errors of lowering
gen_job Fixtures.Unsupported 1 "" "$e/Unsupported.txt" dump-ir Fixtures.Unsupported
# codecs that could not check what the types promise are refused, with
# located errors; --no-codecs generates the rest
gen_job Fixtures.CodecUnsupported 1 "" "$e/CodecUnsupported.txt" gen Fixtures.CodecUnsupported --to ts --out "$S/cu"
gen_job Fixtures.CodecUnsupported 0 "" "" gen Fixtures.CodecUnsupported --to ts --out "$S/cu" --no-codecs
# ordered maps refused (`Std.TreeMap` keys, comparators, values; docs/design.md §3.3.1)
gen_job Fixtures.OrderedMapUnsupported 1 "" "$e/OrderedMapUnsupported.txt" dump-ir Fixtures.OrderedMapUnsupported
# types with no constructors refused, Empty and PEmpty included (Fixtures/UnsupportedEmpty.lean)
gen_job Fixtures.UnsupportedEmpty 1 "" "$e/UnsupportedEmpty.txt" dump-ir Fixtures.UnsupportedEmpty
# two modules that get one file in some languages (Fixtures/ModuleClash.lean)
for l in ts rb py go java rs; do
  # Rust opts in to &-borrowed read-only parameters (the default is by value)
  if [ "$l" = rs ]; then rs_opts=--borrow-params; else rs_opts=; fi
  gen_job Fixtures.ModuleClash.Root - "" "$e/clash-$l.err" gen Fixtures.ModuleClash.Root --to "$l" --out "$S/clash/$l" $rs_opts
done
# (Fixtures.JavaTypeVars, Java only, is generated by lane java itself: see tests/lanes/java.sh)
if has_lane go; then
  # Go: names that collide are chosen deterministically, with a warning naming
  # the Lean declarations (audit/go G19, Fixtures/GoNames.lean)
  gen_job Fixtures.GoNames 0 "" "$e/GoNames.txt" gen Fixtures.GoNames --to go --out "$S/gonames"
fi
# the cost lint (Leanto/CostLint.lean, Fixtures/CostLint.lean): its
# must-warn cases warn (exit 0, code generated), --cost-lint=error
# fails with the same hits as errors and writes nothing, and
# --cost-lint=off is silent; the near-miss and opted-out cases in the
# fixture never appear in any of the three snapshots
if has_lane ts; then
  gen_job Fixtures.CostLint 0 "" "$e/CostLint.txt" gen Fixtures.CostLint --to ts --out "$S/costlint"
  gen_job Fixtures.CostLint 1 "" "$e/CostLintError.txt" gen Fixtures.CostLint --to ts --out "$S/costlint-error" --cost-lint=error
  gen_job Fixtures.CostLint 0 "" "$e/CostLintOff.txt" gen Fixtures.CostLint --to ts --out "$S/costlint-off" --cost-lint=off
fi
if has_lane py; then
  # two modules that would be one Python file: an error, not one file over
  # the other (Fixtures/PyClash.lean)
  gen_job Fixtures.PyClash 1 "" "$e/PyClash.txt" gen Fixtures.PyClash --to py --out "$S/pyclash"
fi
# --json api with --runtime package is refused in every language (the
# installed runtime has no API helpers; Go, Java and Rust already refuse)
if has_lane ts; then
  gen_job Fixtures.ApiJson 1 "" "$e/ApiRuntimePackage-ts.txt" gen Fixtures.ApiJson --to ts --out "$S/apirt/ts" --json api --runtime package
fi
if has_lane rb; then
  gen_job Fixtures.ApiJson 1 "" "$e/ApiRuntimePackage-rb.txt" gen Fixtures.ApiJson --to rb --out "$S/apirt/rb" --json api --runtime package
fi
if has_lane py; then
  gen_job Fixtures.ApiJson 1 "" "$e/ApiRuntimePackage-py.txt" gen Fixtures.ApiJson --to py --out "$S/apirt/py" --json api --runtime package
fi
if has_lane rs; then
  # a type parameter named like a type of the crate (α is A_ next to struct A)
  gen_job Fixtures.PyOnly 0 "" "" gen Fixtures.PyOnly --to rs --out "$g/pyonlyrs" --borrow-params
  # a crate of plain numbers has no bignum dependency; string positions
  # alone still turn on Nat
  gen_job Fixtures.PlainNumbers 0 "" "" gen Fixtures.PlainNumbers --to rs --out "$g/plainrs" --borrow-params
  gen_job Fixtures.PlainStrPos 0 "" "" gen Fixtures.PlainStrPos --to rs --out "$g/plainposrs" --borrow-params
  # read-only parameters: by-value ABI by default (leanto gen --to rs), and
  # `&`-borrowed with --borrow-params (tests/lanes/rs.sh checks both compile
  # and that only --borrow-params emits `&T`/`&str`)
  gen_job Fixtures.BorrowRegress 0 "" "" gen Fixtures.BorrowRegress --to rs --out "$g/borrow_val"
  gen_job Fixtures.BorrowRegress 0 "" "" gen Fixtures.BorrowRegress --to rs --out "$g/borrow_ref" --borrow-params
  # the Float/IntN examples (Examples/Money.lean, Examples/Validators.lean)
  # also compile and lint clean under both read-only-parameter ABIs: the
  # by-value default and --borrow-params (tests/lanes/rs.sh lints them)
  gen_job Examples.Money 0 "" "" gen Examples.Money --to rs --out "$g/money_val"
  gen_job Examples.Money 0 "" "" gen Examples.Money --to rs --out "$g/money_ref" --borrow-params
  gen_job Examples.Validators 0 "" "" gen Examples.Validators --to rs --out "$g/validators_val"
  gen_job Examples.Validators 0 "" "" gen Examples.Validators --to rs --out "$g/validators_ref" --borrow-params
  # a type named T_api beside T: no two generated functions share a name
  # (the duplicates, if any, are listed in the snapshots step below)
  gen_job Fixtures.ApiNameClash 0 "" "" gen Fixtures.ApiNameClash --to rs --out "$g/apinameclash" --json api
fi
# contracted exports (proposals/rpc-interface.md, tests/contract/): the
# contract of Fixtures.Contract as JSON and Markdown, its doc block in every
# language, the refusals and --require-spec cases (located errors), and the
# plain output without --proofs
ct="$S/contract"; rm -rf "$ct"; mkdir -p "$ct"
gen_job Fixtures.Contract 0 "$ct/Fixtures.Contract.json" "" contract Fixtures.Contract --proofs Fixtures.Contract
gen_job Fixtures.Contract 0 "$ct/Fixtures.Contract.md" "" contract Fixtures.Contract --proofs Fixtures.Contract --md
for l in ts rb py java go rs; do
  gen_job Fixtures.Contract 0 "" "" gen Fixtures.Contract --to "$l" --out "$ct/gen/$l" --proofs Fixtures.Contract
done
gen_job Fixtures.Contract 0 "" "" gen Fixtures.Contract --to ts --out "$ct/plain"
gen_job Fixtures.ContractCovered 0 "" "" gen Fixtures.ContractCovered --to ts --out "$ct/covered" --proofs Fixtures.ContractCovered --require-spec=any
gen_job Fixtures.ContractRefused 1 "" "$e/ContractRefused.txt" gen Fixtures.ContractRefused --to ts --out "$ct/refused" --proofs Fixtures.ContractRefused
gen_job Fixtures.Contract 1 "" "$e/ContractRequire.txt" gen Fixtures.Contract --to ts --out "$ct/require" --proofs Fixtures.Contract --require-spec
gen_job Fixtures.Contract 1 "" "$e/ContractRequireAny.txt" gen Fixtures.Contract --to ts --out "$ct/require-any" --proofs Fixtures.Contract --require-spec=any
gen_job Fixtures.ContractCovered 1 "" "$e/ContractCoveredStrict.txt" gen Fixtures.ContractCovered --to ts --out "$ct/covered-strict" --proofs Fixtures.ContractCovered --require-spec
# the public API that host code sees (tests/abi.sh, tests/abi/): each module
# generated alone, in every language, Rust by value and with --borrow-params
rm -rf "$S/abi"
for m in Examples.Money Examples.Validators Examples.Cart Examples.FeatureFlags; do
  for l in ts rb py java go rs; do gen_job $m 0 "" "" gen $m --to $l --out "$S/abi/$m/$l"; done
  gen_job $m 0 "" "" gen $m --to rs --out "$S/abi/$m/rs-borrow" --borrow-params
done
gen_run
while IFS=$'\t' read -r code cmd; do
  l="$(echo "$cmd" | sed 's/.* --to \([a-z]*\) .*/\1/')"
  if [ "$code" = 0 ]; then echo "$l: ok"; else echo "$l: failed"; fi
  cat "$e/clash-$l.err"
done < "$S/batch/Fixtures_ModuleClash_Root.got" > "$e/ModuleClash.txt"

step "snapshots (located errors), vectors (tests/vectors/SHA256SUMS)"
for f in Unsupported CodecUnsupported ModuleClash OrderedMapUnsupported UnsupportedEmpty; do check "$e/$f.txt" "tests/errors/$f.txt"; done
has_lane py && check "$e/PyClash.txt" tests/errors/PyClash.txt
has_lane ts && check "$e/ApiRuntimePackage-ts.txt" tests/errors/ApiRuntimePackage-ts.txt
has_lane rb && check "$e/ApiRuntimePackage-rb.txt" tests/errors/ApiRuntimePackage-rb.txt
has_lane py && check "$e/ApiRuntimePackage-py.txt" tests/errors/ApiRuntimePackage-py.txt
if has_lane rs; then
  grep -oE 'pub fn [a-z_][a-z0-9_]*_codec(_json)*' "$g/apinameclash/src/fixtures/api_name_clash.rs" | sort | uniq -d > "$e/ApiNameClash.txt" || true
  check "$e/ApiNameClash.txt" tests/errors/ApiNameClash.txt
fi
has_lane go && check "$e/GoNames.txt" tests/errors/GoNames.txt
if has_lane ts; then
  check "$e/CostLint.txt" tests/errors/CostLint.txt
  check "$e/CostLintError.txt" tests/errors/CostLintError.txt
  check "$e/CostLintOff.txt" tests/errors/CostLintOff.txt
  if [ -e "$S/costlint-error" ]; then
    echo "cost lint: --cost-lint=error wrote $S/costlint-error (it must write nothing)" >&2; exit 1
  fi
fi
for f in ContractRefused ContractRequire ContractRequireAny ContractCoveredStrict; do check "$e/$f.txt" "tests/errors/$f.txt"; done
for d in refused require require-any covered-strict; do
  if [ -e "$ct/$d" ]; then echo "contract: a refused gen wrote $ct/$d (it must write nothing)" >&2; exit 1; fi
done
# the contract block of each language (tests/contract/blocks.sh), the JSON
# and the Markdown (tests/contract/)
step "contracted exports: contract JSON/Markdown, the doc block in six languages, no drift, --check"
sh tests/contract/blocks.sh "$ct/gen" "$ct/snap"
cp "$ct/Fixtures.Contract.json" "$ct/Fixtures.Contract.md" "$ct/snap/"
check "$ct/snap" tests/contract/snapshots
# the text is the same in every language
for l in rb py java go rs; do
  cmp "$ct/snap/Fixtures.Contract.ts.txt" "$ct/snap/Fixtures.Contract.$l.txt" \
    || { echo "contract: the block in $l differs from TypeScript's (one renderer: Backend/Common.lean)" >&2; exit 1; }
done
# no label without a check: the listed checks are the ones the entry points run
python tests/contract/drift.py "$ct/Fixtures.Contract.json" "$ct/gen"
# a function only in a hypothesis, however written (inline, a helper, a negation): none, never proved
for f in succeeds viaImplies viaNot; do
  grep -A3 "^## \`Fixtures.Contract.$f\` (.*): none\$" "$ct/Fixtures.Contract.md" | grep -q "^- assumes \`Fixtures.Contract.$f\`" \
    || { echo "contract: $f is only in a hypothesis but is not listed as assumed:" >&2; grep -A3 "^## \`Fixtures.Contract.$f\`" "$ct/Fixtures.Contract.md" >&2; exit 1; }
done
# without --proofs, no block (and gen-diff shows the rest is unchanged)
if grep -rq "Contract:" "$ct/plain"; then echo "contract: output without --proofs has a contract block" >&2; exit 1; fi
# --check: a tree as generated is current; a changed or removed block is stale
bash tests/contract/stale.sh "$ct"
# explored models (M2): records from `leanto explore --record`, read only while current
bash tests/contract/records.sh "$ct"
# exact states, guards, vacuous runs (tests/contract/records-strict.sh)
bash tests/contract/records-strict.sh "$ct"
check "$ct/records" tests/contract/records-snapshots
# assumption kits (M3): "proved under assumptions" and its unresolved tier
bash tests/contract/kits.sh "$ct"
# positions through let, lambdas, if and helpers outside the spec modules
bash tests/contract/positions.sh "$ct"
# the five-line cap says what it leaves out
bash tests/contract/cap.sh "$ct"
# --require-spec=all (every spec proved) and the vacuous-spec warning
# (proofs in Leanto/Vacuous.lean): tests/contract/spec-gate.sh, vacuous.sh
bash tests/contract/spec-gate.sh "$ct"
bash tests/contract/vacuous.sh "$ct"
check "$ct/kits" tests/contract/kits-snapshots
# the public API of the modules above, per language (CONTRIBUTING.md, "The
# public API snapshot"): a change here is a change host code sees
rm -rf "$S/abi-snap"
sh tests/abi.sh "$S/abi" "$S/abi-snap" > /dev/null
check "$S/abi-snap" tests/abi
(cd tests/vectors && export LC_ALL=C && sha256sum *.json) > "$S/SHA256SUMS"
if $update; then cp "$S/SHA256SUMS" tests/vectors/SHA256SUMS
elif ! diff -u tests/vectors/SHA256SUMS "$S/SHA256SUMS"; then
  echo "tests/vectors: Lean's results differ from tests/vectors/SHA256SUMS (above; a toolchain bump? bin/test --update rewrites it)" >&2
  snapshots_differ="$snapshots_differ tests/vectors/SHA256SUMS"
fi
end_snapshots
# --- end generation ---

if $checks; then
  step "the cost lint's opt-out requires a reason (@[leanto_cost_lint] alone is rejected)"
  printf 'import Leanto\n@[leanto_cost_lint]\ndef bare : Nat := 1\n' > "$S/BareAttr.lean"
  if (cd dev && lake env lean "$S/BareAttr.lean") 2>/dev/null; then
    echo "cost lint: @[leanto_cost_lint] without a reason was accepted" >&2; exit 1
  fi
  step "docs/costs.md lists every primitive (tests/perf/check_costs.py)"
  python tests/perf/check_costs.py
  step "every primitive the lowering emits has a symbol in each backend's runtime (tests/prims/check.py)"
  python tests/prims/check.py
  step "the Rust runtime crate is leanto-runtime (tests/rust-crate-name/check.py)"
  python tests/rust-crate-name/check.py
  step "relative links in tracked markdown (tests/links/check.py)"
  python tests/links/check.py
  step "the link checker itself, on synthesized anchors (tests/links/test_check.py)"
  python tests/links/test_check.py
  step "release.yml: workflow_dispatch cannot publish (tests/workflows/check_release_gates.py)"
  python tests/workflows/check_release_gates.py
  step "the primitive reader itself, on commented constructor lines (tests/prims/test_primnames.py)"
  python tests/prims/test_primnames.py
  step "gen_run's failure modes are loud (tests/genrun/run.sh)"
  bash tests/genrun/run.sh
  step "gen never overwrites a file it did not write; a refusal changes nothing (tests/genout/run.sh)"
  bash tests/genout/run.sh "$ct"
  step "bin/bump-version --check (the next patch version: every file that names the version is in PLACES or EXCLUDE)"
  v="$(sed -n 's/^version = "\(.*\)"$/\1/p' lakefile.toml)"
  sh bin/bump-version --check "${v%.*}.$((${v##*.} + 1))" > /dev/null
  if [ "$langs" = "ts rb py java go rs" ]; then
    step "visibility (@[leanto] is the API: tests/visibility.sh)"
    bash tests/visibility.sh
  fi
fi

if has_lane runtimes; then
  # the networked half of the runtimes lane, which runs with no network
  step "the crates leanto-runtime depends on, into Cargo's registry (tests/runtimes/fetch.sh)"
  sh tests/runtimes/fetch.sh "$S"
fi
