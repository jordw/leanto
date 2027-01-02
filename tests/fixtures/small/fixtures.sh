#!/usr/bin/env bash
# tests/fixtures/small/Fixtures in all six languages: generated (two modules into one
# directory too: the second keeps the first's files) and compiled with each
# language's strictest checks. In the dev image: tests/lanes/fixtures.sh, or
#   bin/dev bash tests/fixtures/small/fixtures.sh [<scratch dir>]
set -euo pipefail
cd "$(dirname "$0")/../../.."
root="$(pwd)"
out="$(cd "${1:-.lake/small-fixtures}" 2>/dev/null && pwd || { mkdir -p "${1:-.lake/small-fixtures}"; cd "${1:-.lake/small-fixtures}"; pwd; })"
rm -rf "$out/gen"; mkdir -p "$out/gen"
export LEANTO_SCRATCH="${LEANTO_SCRATCH:-$out}"
. tests/lanes/lib.sh
# (all that the steps below need, so that none of them has to build)
dev_build leanto tests.fixtures.small.Fixtures.ForRecursion tests.fixtures.small.Fixtures.ForRecursionCheck.Answers tests.fixtures.small.Fixtures.RefusedLoopRecursion tests.fixtures.small.Fixtures.RefusedCallbackLoops tests.fixtures.small.Fixtures.CallbackLoopAdvice tests.fixtures.small.Fixtures.RefusedNestedTwins tests.fixtures.small.Fixtures.OptionLists tests.fixtures.small.Fixtures.OptionListsCheck.Answers tests.fixtures.small.Fixtures.GenericFields tests.fixtures.small.Fixtures.GenericFieldsCheck.Answers tests.fixtures.small.Fixtures.OddNames tests.fixtures.small.Fixtures.OddNamesCheck.Answers tests.fixtures.small.Fixtures.Negative tests.fixtures.small.Fixtures.Pricing tests.fixtures.small.Fixtures.Names tests.fixtures.small.Fixtures.OwnKey tests.fixtures.small.Fixtures.Builtins tests.fixtures.small.Fixtures.Trial tests.fixtures.small.Fixtures.Lists tests.fixtures.small.Fixtures.NatRecursion tests.fixtures.small.Fixtures.TypeArguments tests.fixtures.small.Fixtures.Foldr tests.fixtures.small.Fixtures.Unions tests.fixtures.small.Fixtures.LocalFns tests.fixtures.small.Fixtures.Models.B.Api tests.fixtures.small.Fixtures.Models.B.Internal tests.fixtures.small.Fixtures.Models.A.Api tests.fixtures.small.Fixtures.NestedOption tests.fixtures.small.Fixtures.RecursiveTypes tests.fixtures.small.Fixtures.RecursiveShapes tests.fixtures.small.Fixtures.NestedTypes tests.fixtures.small.Fixtures.NestedTypesCheck.Answers tests.fixtures.small.Fixtures.NestedShapes tests.fixtures.small.Fixtures.NestedShapesCheck.Answers tests.fixtures.small.Fixtures.ForLoops tests.fixtures.small.Fixtures.ForLoopsCheck.Answers tests.fixtures.small.Fixtures.ListMaking tests.fixtures.small.Fixtures.CountsUp tests.fixtures.small.Fixtures.DeepFree tests.fixtures.small.Fixtures.DeepFreeCheck.Answers tests.fixtures.small.Fixtures.ListMakingCheck.Answers tests.fixtures.small.Fixtures.Models.Uses.Api tests.fixtures.small.Fixtures.OptionalFields tests.fixtures.small.Fixtures.SetAndList tests.fixtures.small.Fixtures.NestedOptionCheck.Answers tests.fixtures.small.Fixtures.HostTwins tests.fixtures.small.Fixtures.HostTwinsCheck.Answers tests.fixtures.small.Fixtures.Callbacks tests.fixtures.small.Fixtures.CallbacksCheck.Answers tests.fixtures.small.Fixtures.CallbacksCountCheck.Answers tests.fixtures.small.Fixtures.CallbacksOrder tests.fixtures.small.Fixtures.CallbacksOrderCheck.Answers tests.fixtures.small.Fixtures.CallbacksDead tests.fixtures.small.Fixtures.CallbacksDeadCheck.Answers tests.fixtures.small.Fixtures.CallbacksRepr tests.fixtures.small.Fixtures.CallbacksReprCheck.Answers tests.fixtures.machine.MachineCounter tests.fixtures.machine.MachineBuggy tests.fixtures.small.Fixtures.HigherOrder tests.fixtures.small.Fixtures.HigherOrderCheck.Answers tests.fixtures.small.Fixtures.NameClashRoots tests.fixtures.small.Fixtures.NameClashTypes tests.fixtures.small.Fixtures.Refused tests.fixtures.small.Fixtures.RefusedCallbackOrder tests.fixtures.small.Fixtures.RefusedCallbackRepeat tests.fixtures.small.Fixtures.RefusedCallbacks tests.fixtures.small.Fixtures.HigherOrderRefused tests.fixtures.small.Fixtures.Models.C.Bad tests.fixtures.small.Fixtures.Models.D.Private tests.fixtures.small.Fixtures.Models.Answers tests.fixtures.small.Fixtures.Models.C.Install tests.fixtures.small.Fixtures.Models.G.Api tests.fixtures.small.Fixtures.Models.Review.Use tests.fixtures.small.Fixtures.Models.Stray.Use tests.fixtures.small.Fixtures.Models.Field.Read tests.fixtures.small.Fixtures.LongLines tests.fixtures.small.Fixtures.CheckedFields tests.fixtures.small.Fixtures.CheckedFieldsCheck.Answers tests.fixtures.small.Fixtures.OptionalParameter tests.fixtures.small.Fixtures.OptionalParameterCheck.Answers tests.fixtures.small.Fixtures.BranchingLoops tests.fixtures.small.Fixtures.BranchingLoopsCheck.Answers tests.fixtures.small.Fixtures.SameFields tests.fixtures.small.Fixtures.SameFieldsCheck.Answers tests.fixtures.small.Fixtures.RecursiveShapesReport tests.fixtures.small.Fixtures.RecursiveShapesCheck.Answers tests.fixtures.small.Fixtures.Models.Uses.Report tests.fixtures.small.Fixtures.Models.UsesAnswers tests.fixtures.small.Fixtures.CrateName.Api
gen() { (cd dev && ../bin/slot lake exe leanto --root .. gen "$@" > /dev/null); }
langs="ts py rb go java rs"
to() { for l in $langs; do printf -- '--to %s --out %s ' "$l" "$out/gen/$1$l"; done; }
dev_build tests.fixtures.small.Fixtures.RecursiveElements tests.fixtures.small.Fixtures.RecursiveElementsCheck.Answers
dev_build tests.fixtures.small.Fixtures.RecursiveTwoTypes tests.fixtures.small.Fixtures.RecursiveTwoTypesCheck.Answers
dev_build tests.fixtures.small.Fixtures.TypeParameters tests.fixtures.small.Fixtures.TypeParametersCheck.Answers tests.fixtures.small.Fixtures.Models.HeldUsed.Api tests.fixtures.small.Fixtures.Models.HeldUsedAnswers
dev_build tests.fixtures.small.Fixtures.CallbacksDecide tests.fixtures.small.Fixtures.CallbacksDecideCheck.Answers tests.fixtures.small.Fixtures.RefusedCallbackDecide tests.fixtures.small.Fixtures.RefusedLibrary tests.fixtures.small.Fixtures.MapEquality tests.fixtures.small.Fixtures.MapEqualityCheck.Answers
dev_build tests.fixtures.small.Fixtures.MatchBeside tests.fixtures.small.Fixtures.MatchBesideCheck.Answers tests.fixtures.small.Fixtures.TakenWords tests.fixtures.small.Fixtures.TakenWordsCheck.Answers tests.fixtures.small.Fixtures.MapsInside tests.fixtures.small.Fixtures.MapsInsideCheck.Answers tests.fixtures.small.Fixtures.CallbacksHelper tests.fixtures.small.Fixtures.CallbacksHelperCheck.Answers tests.fixtures.small.Fixtures.NamedOps tests.fixtures.small.Fixtures.NamedOpsCheck.Answers tests.fixtures.small.Fixtures.Arithmetic tests.fixtures.small.Fixtures.ArithmeticCheck.Answers tests.fixtures.small.Fixtures.MapBeside tests.fixtures.small.Fixtures.MapBesideCheck.Answers tests.fixtures.small.Fixtures.Models.SharedUsed.Api tests.fixtures.small.Fixtures.Models.SharedUsedAnswers tests.fixtures.small.Fixtures.Models.SharedMapUsed.Api tests.fixtures.small.Fixtures.Models.SharedMapUsedAnswers
dev_build tests.fixtures.small.Fixtures.ConstantConditions tests.fixtures.small.Fixtures.ConstantConditionsCheck.Answers
dev_build tests.fixtures.small.Fixtures.TakenTypes tests.fixtures.small.Fixtures.TakenTypesCheck.Answers
dev_build tests.fixtures.small.Fixtures.OpenTypes tests.fixtures.small.Fixtures.OpenTypesCheck.Answers
# each gen does all six languages at once (the shared proofs once); the chain
# into one directory per language keeps its order, Names runs beside it
# Negative then Pricing then Negative again into one directory (a
# module's gen keeps the other's files); every other fixture into its own,
# side by side (bin/slot bounds how many gens run at once)
solo="OpenTypes ConstantConditions TakenTypes NamedOps MatchBeside TakenWords MapsInside CallbacksHelper CallbacksDecide MapEquality TypeParameters RecursiveTwoTypes ForRecursion OptionLists GenericFields OddNames Builtins Trial Lists NatRecursion TypeArguments Foldr Unions LocalFns NestedOption OptionalFields SetAndList HostTwins HigherOrder Callbacks CallbacksOrder CallbacksDead CallbacksRepr LongLines RecursiveTypes RecursiveShapes RecursiveShapesReport NestedTypes NestedShapes ForLoops ListMaking CountsUp DeepFree CheckedFields SameFields BranchingLoops OptionalParameter Arithmetic MapBeside"
pids=""
( for m in Negative Pricing Negative; do gen tests.fixtures.small.Fixtures.$m $(to ""); done ) & pids="$pids $!"
gen tests.fixtures.small.Fixtures.Names $(to names_) & pids="$pids $!"
for m in $solo; do gen tests.fixtures.small.Fixtures.$m $(to "${m}_") & pids="$pids $!"; done
# Machines: the step functions of the @[leanto_machine] fixtures
# (tests.fixtures.machine.MachineCounter, tests.fixtures.machine.MachineBuggy) are ordinary @[leanto]
# functions, so each is generated and proved like any other exported
# function, in all six languages, into its own directory
for m in MachineCounter MachineBuggy; do gen tests.fixtures.machine.$m $(to "${m}_") & pids="$pids $!"; done
# Models: B (its own model) generated beside A (another model, importing B)
# into one directory per language; A's gen exports only A's operations
( gen tests.fixtures.small.Fixtures.Models.B.Api $(to models_) && gen tests.fixtures.small.Fixtures.Models.A.Api $(to models_) ) & pids="$pids $!"
# Rules, whose types have fields of their own type, beside Uses, which uses them
( gen tests.fixtures.small.Fixtures.Models.Rules.Api $(to uses_) && gen tests.fixtures.small.Fixtures.Models.Uses.Api $(to uses_) && gen tests.fixtures.small.Fixtures.Models.Uses.Report $(to uses_) ) & pids="$pids $!"
# Held, whose types' parameters stand for more than one thing there, beside HeldUsed, which has no such use of them itself
( gen tests.fixtures.small.Fixtures.Models.Held.Api $(to held_) && gen tests.fixtures.small.Fixtures.Models.HeldUsed.Api $(to held_) ) & pids="$pids $!"
# Shared, whose functions' results or names SharedUsed's file can't have from Shared's
( gen tests.fixtures.small.Fixtures.Models.Shared.Api $(to shared_) && gen tests.fixtures.small.Fixtures.Models.SharedUsed.Api $(to shared_) ) & pids="$pids $!"
( gen tests.fixtures.small.Fixtures.Models.SharedMap.Api $(to sharedmap_) && gen tests.fixtures.small.Fixtures.Models.SharedMapUsed.Api $(to sharedmap_) ) & pids="$pids $!"
st=0; for p in $pids; do wait $p || st=1; done
[ $st = 0 ] || { echo "fixtures: a gen failed (its output above)"; exit 1; }
for l in $langs; do
  grep -q "tests.fixtures.small.Fixtures.Negative" "$out/gen/$l/.leanto-files" && grep -q "tests.fixtures.small.Fixtures.Pricing" "$out/gen/$l/.leanto-files" ||
    { echo "$l: the second module's gen removed the first's files"; exit 1; }
done
# models: A's file exports A's operations, not B's (B's are in B's file)
a_ts="$out/gen/models_ts/tests/fixtures/small/Fixtures/Models/A/Api.ts"
b_ts="$out/gen/models_ts/tests/fixtures/small/Fixtures/Models/B/Api.ts"
grep -q "export function score" "$a_ts" && grep -q "export function bumped" "$a_ts" || { echo "models: A's gen does not export A's operations"; exit 1; }
grep -q "export function total" "$a_ts" && { echo "models: A's gen also exports B's total"; exit 1; }
grep -q "export function bump(" "$a_ts" && { echo "models: A's gen also exports B's bump"; exit 1; }
grep -q "export function total" "$b_ts" || { echo "models: B's gen does not export B's total"; exit 1; }
# machines: each fixture's gen exports its step function
for m in MachineCounter MachineBuggy; do
  grep -q "export function step(" "$out/gen/${m}_ts/tests/fixtures/machine/$m.ts" || { echo "machines: $m's gen does not export its step"; exit 1; }
done
cd "$out/gen"
# (joined by &&: what runs before `||` doesn't stop at a failure)
check() {
  p=$1
  (cd ${p}ts && echo '{"type":"module"}' > package.json &&
    sed 's#"include".*#"include": ["**/*.ts"]#' /work/tests/fixtures/small/config/tsconfig.json > tsconfig.json && tsc -p .) &&
  (cd ${p}py && cp /work/tests/fixtures/small/config/pyrightconfig.json . && { timeout 600 pyright > pyright.log || { cat pyright.log; exit 1; }; } && timeout 600 mypy --strict --no-incremental .) &&
  (cd ${p}rb && for f in $(find . -name "*.rb"); do o="$(ruby -w -e "require \"$f\"" 2>&1)"; [ -z "$o" ] || { echo "$o"; exit 1; }; done) &&
  (cd ${p}go && { [ -z "$(gofmt -l .)" ] || { gofmt -d .; exit 1; }; } && go vet ./...) &&
  (cd ${p}java && javac --release 21 -Xlint:all -Werror -d "$out/${p}classes" $(find . -name "*.java")) &&
  (cd ${p}rs && CARGO_TARGET_DIR=/work/.lake/rs-target-$p RUSTFLAGS="-D warnings" cargo check -q)
}
# sequentially: the two chains' checkers (mypy, cargo, javac) in parallel
# can OOM the container silently (exit 1, no diagnostics)
# each directory's compilers side by side, 12 directories at a time (fifty at once need more memory than most machines have); a failure
# names its directory
rm -f "$out/check-failed" "$out"/check-*.ok
for p in "" names_ models_ uses_ held_ shared_ sharedmap_ MachineCounter_ MachineBuggy_ $(for m in $solo; do printf '%s_ ' "$m"; done); do
  while [ "$(jobs -rp | wc -l)" -ge 12 ]; do wait -n || true; done
  (check "$p" > "$out/check-${p:-main}.log" 2>&1 && touch "$out/check-${p:-main}.ok" ||
    { echo "fixtures: ${p:-main} failed:"; cat "$out/check-${p:-main}.log"; touch "$out/check-failed"; }) &
done
wait
for p in main names_ models_ uses_ held_ shared_ sharedmap_ MachineCounter_ MachineBuggy_ $(for m in $solo; do printf '%s_ ' "$m"; done); do
  [ -e "$out/check-$p.ok" ] || { echo "fixtures: $p was not checked, or failed"; touch "$out/check-failed"; }
done
[ ! -e "$out/check-failed" ] || exit 1
# hosts call the generated code in each language, and their answers equal
# Lean's (each fixture's Answers.lean); then what gen refuses. The steps that
# write a host into the same tree are one step.
cd "$root"; export root out
side_by_side <<'STEPS'
callbacks: a host passes functions to exported functions that call them; as often as Lean calls them; a host that breaks a callback's type is stopped (one tree: one after another) | set -e; bash tests/fixtures/small/Fixtures/host-run.sh callbacks tests.fixtures.small.Fixtures.CallbacksCheck.Answers "$root/tests/fixtures/small/Fixtures/CallbacksCheck/host" "$out/gen" Callbacks_; bash tests/fixtures/small/Fixtures/host-run.sh callbacks_count tests.fixtures.small.Fixtures.CallbacksCountCheck.Answers "$root/tests/fixtures/small/Fixtures/CallbacksCountCheck/host" "$out/gen" Callbacks_; bash tests/fixtures/small/Fixtures/CallbacksBadHost/run.sh "$out/gen" Callbacks_
callbacks: every type, boundary values, in and out; a result outside the type stops the generated code | set -e; bash tests/fixtures/small/Fixtures/host-run.sh callbacks_repr tests.fixtures.small.Fixtures.CallbacksReprCheck.Answers "$root/tests/fixtures/small/Fixtures/CallbacksReprCheck/host" "$out/gen" CallbacksRepr_; bash tests/fixtures/small/Fixtures/CallbacksReprBadHost/run.sh "$out/gen" CallbacksRepr_
models: one Decision from B's API into A's; strings kept; a missing or stale B file is refused | set -e; bash tests/fixtures/small/Fixtures/Models/host-check.sh "$out/gen" models_; bash tests/fixtures/small/Fixtures/Models/text-check.sh "$out/gen" models_; bash tests/fixtures/small/refusals.sh "$out" models-stale
models: types in a sibling file with no functions | bash tests/fixtures/small/Fixtures/Models/sibling-check.sh "$out"
models: a tagged type in a file with no function | bash tests/fixtures/small/Fixtures/Models/tagged-check.sh "$out"
models: a chain of three, and types that only a function's inside has: ts | bash tests/fixtures/small/Fixtures/Models/chain-check.sh "$out" ts
models: a chain of three, and types that only a function's inside has: py | bash tests/fixtures/small/Fixtures/Models/chain-check.sh "$out" py
models: a chain of three, and types that only a function's inside has: rb | bash tests/fixtures/small/Fixtures/Models/chain-check.sh "$out" rb
models: a chain of three, and types that only a function's inside has: go | bash tests/fixtures/small/Fixtures/Models/chain-check.sh "$out" go
models: a chain of three, and types that only a function's inside has: java | bash tests/fixtures/small/Fixtures/Models/chain-check.sh "$out" java
models: a chain of three, and types that only a function's inside has: rs | bash tests/fixtures/small/Fixtures/Models/chain-check.sh "$out" rs
models: a function with the name of an import | bash tests/fixtures/small/Fixtures/Models/clash-check.sh "$out"
Rust: the crate's name, by the module's and by --crate-name | bash tests/fixtures/small/Fixtures/CrateName-check.sh "$out"
Java: what is in a type made of itself, with a type parameter | bash tests/fixtures/small/Fixtures/RecursiveElements-check.sh "$out"
Python, Ruby, Java: a type made of itself, used at two types | bash tests/fixtures/small/Fixtures/RecursiveTwoTypes-check.sh "$out"
nested options, built by a host | bash tests/fixtures/small/Fixtures/host-run.sh nested_option tests.fixtures.small.Fixtures.NestedOptionCheck.Answers "$root/tests/fixtures/small/Fixtures/NestedOptionCheck/host" "$out/gen" NestedOption_
recursive types, built by a host | bash tests/fixtures/small/Fixtures/host-run.sh recursive_types tests.fixtures.small.Fixtures.RecursiveTypesCheck.Answers "$root/tests/fixtures/small/Fixtures/RecursiveTypesCheck/host" "$out/gen" RecursiveTypes_
types inside of lists, arrays and options of themselves, and made of each other, built by a host | bash tests/fixtures/small/Fixtures/host-run.sh nested_types tests.fixtures.small.Fixtures.NestedTypesCheck.Answers "$root/tests/fixtures/small/Fixtures/NestedTypesCheck/host" "$out/gen" NestedTypes_
types inside of themselves in more ways: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh nested_shapes tests.fixtures.small.Fixtures.NestedShapes tests.fixtures.small.Fixtures.NestedShapesCheck.Answers "$out/gen" NestedShapes_
values a million deep, of each recursive type, freed on a small stack: Rust; and structure updates, which copy their fields: Lean's answers | set -e; bash tests/fixtures/small/Fixtures/report-run.sh deep_free tests.fixtures.small.Fixtures.DeepFree tests.fixtures.small.Fixtures.DeepFreeCheck.Answers "$out/gen" DeepFree_; bash tests/fixtures/small/Fixtures/DeepFreeCheck/run.sh "$out/gen" DeepFree_
`for` loops: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh for_loops tests.fixtures.small.Fixtures.ForLoops tests.fixtures.small.Fixtures.ForLoopsCheck.Answers "$out/gen" ForLoops_
functions that make a list, as loops: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh list_making tests.fixtures.small.Fixtures.ListMaking tests.fixtures.small.Fixtures.ListMakingCheck.Answers "$out/gen" ListMaking_
functions that count up: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh counts_up tests.fixtures.small.Fixtures.CountsUp tests.fixtures.small.Fixtures.CountsUpCheck.Answers "$out/gen" CountsUp_
recursion from inside a for: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh for_recursion tests.fixtures.small.Fixtures.ForRecursion tests.fixtures.small.Fixtures.ForRecursionCheck.Answers "$out/gen" ForRecursion_
options of a type inside of its own lists, through its public functions | bash tests/fixtures/small/Fixtures/host-run.sh option_lists tests.fixtures.small.Fixtures.OptionListsCheck.Answers "$root/tests/fixtures/small/Fixtures/OptionListsCheck/host" "$out/gen" OptionLists_
types with parameters, each used at one type: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh generic_fields tests.fixtures.small.Fixtures.GenericFields tests.fixtures.small.Fixtures.GenericFieldsCheck.Answers "$out/gen" GenericFields_
what the lists and arrays of a record or a union hold is checked | bash tests/fixtures/small/Fixtures/host-run.sh checked_fields tests.fixtures.small.Fixtures.CheckedFieldsCheck.Answers "$root/tests/fixtures/small/Fixtures/CheckedFieldsCheck/host" "$out/gen" CheckedFields_
characters and numbers of fixed width in fields, compared | bash tests/fixtures/small/Fixtures/report-run.sh same_fields tests.fixtures.small.Fixtures.SameFields tests.fixtures.small.Fixtures.SameFieldsCheck.Answers "$out/gen" SameFields_
names in «», of fields and functions: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh odd_names tests.fixtures.small.Fixtures.OddNames tests.fixtures.small.Fixtures.OddNamesCheck.Answers "$out/gen" OddNames_
loops that go round with one of several constructors | bash tests/fixtures/small/Fixtures/report-run.sh branching_loops tests.fixtures.small.Fixtures.BranchingLoops tests.fixtures.small.Fixtures.BranchingLoopsCheck.Answers "$out/gen" BranchingLoops_
a field that is an option of a type's parameter | bash tests/fixtures/small/Fixtures/report-run.sh optional_parameter tests.fixtures.small.Fixtures.OptionalParameter tests.fixtures.small.Fixtures.OptionalParameterCheck.Answers "$out/gen" OptionalParameter_
type parameters: odd names, and options of them at types with null: Lean's answers, and Ruby's signatures | set -e; bash tests/fixtures/small/Fixtures/report-run.sh type_parameters tests.fixtures.small.Fixtures.TypeParameters tests.fixtures.small.Fixtures.TypeParametersCheck.Answers "$out/gen" TypeParameters_; cd "$out/gen/TypeParameters_rb"; rbs -I sig validate
models: another model's types, whose parameters stand for more than one thing there: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh held tests.fixtures.small.Fixtures.Models.HeldUsed.Api tests.fixtures.small.Fixtures.Models.HeldUsedAnswers "$out/gen" held_
models: functions of another model that a file has itself: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh shared tests.fixtures.small.Fixtures.Models.SharedUsed.Api tests.fixtures.small.Fixtures.Models.SharedUsedAnswers "$out/gen" shared_
models: a map whose values hold lists, in another model's type: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh shared_map tests.fixtures.small.Fixtures.Models.SharedMapUsed.Api tests.fixtures.small.Fixtures.Models.SharedMapUsedAnswers "$out/gen" sharedmap_
Lean's functions of numbers, as loops: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh arithmetic tests.fixtures.small.Fixtures.Arithmetic tests.fixtures.small.Fixtures.ArithmeticCheck.Answers "$out/gen" Arithmetic_
two matches beside each other on what calls give: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh match_beside tests.fixtures.small.Fixtures.MatchBeside tests.fixtures.small.Fixtures.MatchBesideCheck.Answers "$out/gen" MatchBeside_
maps in maps that hold lists: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh maps_inside tests.fixtures.small.Fixtures.MapsInside tests.fixtures.small.Fixtures.MapsInsideCheck.Answers "$out/gen" MapsInside_
conditions whose answer is known, and variables that are none anyway: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh constant_conditions tests.fixtures.small.Fixtures.ConstantConditions tests.fixtures.small.Fixtures.ConstantConditionsCheck.Answers "$out/gen" ConstantConditions_
types and comments that a compiler would take for its own: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh taken_types tests.fixtures.small.Fixtures.TakenTypes tests.fixtures.small.Fixtures.TakenTypesCheck.Answers "$out/gen" TakenTypes_
variables whose values leave their type open: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh open_types tests.fixtures.small.Fixtures.OpenTypes tests.fixtures.small.Fixtures.OpenTypesCheck.Answers "$out/gen" OpenTypes_
arguments and variables called as a word of a language: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh taken_words tests.fixtures.small.Fixtures.TakenWords tests.fixtures.small.Fixtures.TakenWordsCheck.Answers "$out/gen" TakenWords_
a helper that only a callback's argument calls, and types called List and Option: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh callbacks_helper tests.fixtures.small.Fixtures.CallbacksHelper tests.fixtures.small.Fixtures.CallbacksHelperCheck.Answers "$out/gen" CallbacksHelper_
Lean's functions by their own names: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh namedops tests.fixtures.small.Fixtures.NamedOps tests.fixtures.small.Fixtures.NamedOpsCheck.Answers "$out/gen" NamedOps_
a map of numbers beside a map whose values hold lists | bash tests/fixtures/small/Fixtures/host-run.sh map_beside tests.fixtures.small.Fixtures.MapBesideCheck.Answers "$root/tests/fixtures/small/Fixtures/MapBesideCheck/host" "$out/gen" MapBeside_
types of their own type in more shapes: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh recursive_shapes tests.fixtures.small.Fixtures.RecursiveShapesReport tests.fixtures.small.Fixtures.RecursiveShapesCheck.Answers "$out/gen" RecursiveShapesReport_
models: another model's recursive types: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh uses tests.fixtures.small.Fixtures.Models.Uses.Report tests.fixtures.small.Fixtures.Models.UsesAnswers "$out/gen" uses_
generic types as arguments and results of exported functions | bash tests/fixtures/small/Fixtures/host-run.sh host_twins tests.fixtures.small.Fixtures.HostTwinsCheck.Answers "$root/tests/fixtures/small/Fixtures/HostTwinsCheck/host" "$out/gen" HostTwins_
callbacks: called in Lean's order | bash tests/fixtures/small/Fixtures/host-run.sh callbacks_order tests.fixtures.small.Fixtures.CallbacksOrderCheck.Answers "$root/tests/fixtures/small/Fixtures/CallbacksOrderCheck/host" "$out/gen" CallbacksOrder_
callbacks: a call inside of `decide`, as often as Lean calls it | bash tests/fixtures/small/Fixtures/host-run.sh callbacks_decide tests.fixtures.small.Fixtures.CallbacksDecideCheck.Answers "$root/tests/fixtures/small/Fixtures/CallbacksDecideCheck/host" "$out/gen" CallbacksDecide_
maps, sets and what holds them, compared by `==`: Lean's answers | bash tests/fixtures/small/Fixtures/report-run.sh map_equality tests.fixtures.small.Fixtures.MapEquality tests.fixtures.small.Fixtures.MapEqualityCheck.Answers "$out/gen" MapEquality_
callbacks: a call whose result Lean does not use is not made | bash tests/fixtures/small/Fixtures/host-run.sh callbacks_dead tests.fixtures.small.Fixtures.CallbacksDeadCheck.Answers "$root/tests/fixtures/small/Fixtures/CallbacksDeadCheck/host" "$out/gen" CallbacksDead_
higher-order definitions inside Lean | bash tests/fixtures/small/Fixtures/host-run.sh higher_order tests.fixtures.small.Fixtures.HigherOrderCheck.Answers "$root/tests/fixtures/small/Fixtures/HigherOrderCheck/host" "$out/gen" HigherOrder_
gen refuses, or leaves out: refused | bash tests/fixtures/small/refusals.sh "$out" refused
gen refuses, or leaves out: attach | bash tests/fixtures/small/refusals.sh "$out" attach
gen refuses, or leaves out: library | bash tests/fixtures/small/refusals.sh "$out" library
gen refuses, or leaves out: mixed | bash tests/fixtures/small/refusals.sh "$out" mixed
gen refuses, or leaves out: callback-order | bash tests/fixtures/small/refusals.sh "$out" callback-order
gen refuses, or leaves out: callback-repeat | bash tests/fixtures/small/refusals.sh "$out" callback-repeat
gen refuses, or leaves out: callback-decide | bash tests/fixtures/small/refusals.sh "$out" callback-decide
gen refuses, or leaves out: callbacks | bash tests/fixtures/small/refusals.sh "$out" callbacks
gen refuses, or leaves out: callback-loops | bash tests/fixtures/small/refusals.sh "$out" callback-loops
gen refuses, or leaves out: loop-recursion | bash tests/fixtures/small/refusals.sh "$out" loop-recursion
gen refuses, or leaves out: nested-twins | bash tests/fixtures/small/refusals.sh "$out" nested-twins
gen refuses, or leaves out: changing | bash tests/fixtures/small/refusals.sh "$out" changing
gen refuses, or leaves out: name-clash | bash tests/fixtures/small/refusals.sh "$out" name-clash
gen refuses, or leaves out: callbacks-schema | bash tests/fixtures/small/refusals.sh "$out" callbacks-schema
gen refuses, or leaves out: models-internal | bash tests/fixtures/small/refusals.sh "$out" models-internal
gen refuses, or leaves out: models-private | bash tests/fixtures/small/refusals.sh "$out" models-private
STEPS

echo "fixtures: six languages generated and compiled"
