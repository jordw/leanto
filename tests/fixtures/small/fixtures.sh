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
(cd dev && lake build -q leanto tests.fixtures.small.Fixtures.NegativeJson tests.fixtures.small.Fixtures.Pricing tests.fixtures.small.Fixtures.Names tests.fixtures.small.Fixtures.OwnKey tests.fixtures.small.Fixtures.Builtins tests.fixtures.small.Fixtures.Trial tests.fixtures.small.Fixtures.Lists tests.fixtures.small.Fixtures.NatRecursion tests.fixtures.small.Fixtures.TypeArguments tests.fixtures.small.Fixtures.Foldr tests.fixtures.small.Fixtures.Unions tests.fixtures.small.Fixtures.LocalFns tests.fixtures.small.Fixtures.Models.B.Api tests.fixtures.small.Fixtures.Models.B.Internal tests.fixtures.small.Fixtures.Models.A.Api tests.fixtures.small.Fixtures.NestedOption tests.fixtures.small.Fixtures.OptionalFields tests.fixtures.small.Fixtures.NestedOptionCheck.Answers tests.fixtures.small.Fixtures.HostTwins tests.fixtures.small.Fixtures.HostTwinsCheck.Answers tests.fixtures.small.Fixtures.Callbacks tests.fixtures.small.Fixtures.CallbacksCheck.Answers tests.fixtures.small.Fixtures.CallbacksCountCheck.Answers tests.fixtures.small.Fixtures.CallbacksOrder tests.fixtures.small.Fixtures.CallbacksOrderCheck.Answers tests.fixtures.small.Fixtures.CallbacksDead tests.fixtures.small.Fixtures.CallbacksDeadCheck.Answers tests.fixtures.small.Fixtures.CallbacksRepr tests.fixtures.small.Fixtures.CallbacksReprCheck.Answers tests.fixtures.machine.MachineCounter tests.fixtures.machine.MachineBuggy tests.fixtures.small.Fixtures.HigherOrder tests.fixtures.small.Fixtures.HigherOrderCheck.Answers tests.fixtures.small.Fixtures.NameClashCodec tests.fixtures.small.Fixtures.NameClashRoots tests.fixtures.small.Fixtures.NameClashTypes)
gen() { (cd dev && ../bin/slot lake exe leanto --root .. gen "$@" > /dev/null); }
langs="ts py rb go java rs"
to() { for l in $langs; do printf -- '--to %s --out %s ' "$l" "$out/gen/$1$l"; done; }
# each gen does all six languages at once (the shared proofs once); the chain
# into one directory per language keeps its order, Names runs beside it
# NegativeJson then Pricing then NegativeJson again into one directory (a
# module's gen keeps the other's files); every other fixture into its own,
# side by side (bin/slot bounds how many gens run at once)
solo="Builtins Trial Lists NatRecursion TypeArguments Foldr Unions LocalFns NestedOption OptionalFields HostTwins HigherOrder Callbacks CallbacksOrder CallbacksDead CallbacksRepr"
pids=""
( for m in NegativeJson Pricing NegativeJson; do gen tests.fixtures.small.Fixtures.$m $(to ""); done ) & pids="$pids $!"
gen tests.fixtures.small.Fixtures.Names $(to names_) --no-codecs & pids="$pids $!"
for m in $solo; do gen tests.fixtures.small.Fixtures.$m $(to "${m}_") & pids="$pids $!"; done
# Machines: the step functions of the @[leanto_machine] fixtures
# (tests.fixtures.machine.MachineCounter, tests.fixtures.machine.MachineBuggy) are ordinary @[leanto]
# functions, so each is generated and proved like any other exported
# function, in all six languages, into its own directory
for m in MachineCounter MachineBuggy; do gen tests.fixtures.machine.$m $(to "${m}_") & pids="$pids $!"; done
# Models: B (its own model) generated beside A (another model, importing B)
# into one directory per language; A's gen exports only A's operations
( gen tests.fixtures.small.Fixtures.Models.B.Api $(to models_) && gen tests.fixtures.small.Fixtures.Models.A.Api $(to models_) ) & pids="$pids $!"
st=0; for p in $pids; do wait $p || st=1; done
[ $st = 0 ] || { echo "fixtures: a gen failed (its output above)"; exit 1; }
for l in $langs; do
  grep -q "tests.fixtures.small.Fixtures.NegativeJson" "$out/gen/$l/.leanto-files" && grep -q "tests.fixtures.small.Fixtures.Pricing" "$out/gen/$l/.leanto-files" ||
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
check() {
  p=$1
  (cd ${p}ts && echo '{"type":"module"}' > package.json &&
    sed 's#"include".*#"include": ["**/*.ts"]#' /work/tests/fixtures/small/config/tsconfig.json > tsconfig.json && tsc -p .)
  (cd ${p}py && cp /work/tests/fixtures/small/config/pyrightconfig.json . && timeout 600 pyright > /dev/null && timeout 600 mypy --strict --no-incremental .)
  (cd ${p}rb && for f in $(find . -name "*.rb"); do o="$(ruby -w -e "require \"$f\"" 2>&1)"; [ -z "$o" ] || { echo "$o"; exit 1; }; done)
  (cd ${p}go && { [ -z "$(gofmt -l .)" ] || { gofmt -d .; exit 1; }; } && go vet ./...)
  (cd ${p}java && javac --release 21 -Xlint:all -Werror -d "$out/${p}classes" $(find . -name "*.java"))
  (cd ${p}rs && CARGO_TARGET_DIR=/work/.lake/rs-target-$p RUSTFLAGS="-D warnings" cargo check -q)
}
# sequentially: the two chains' checkers (mypy, cargo, javac) in parallel
# can OOM the container silently (exit 1, no diagnostics)
# each directory's compilers side by side; a failure names its directory
pids=""
for p in "" names_ models_ MachineCounter_ MachineBuggy_ $(for m in $solo; do printf '%s_ ' "$m"; done); do
  (check "$p" > "$out/check-${p:-main}.log" 2>&1 || { echo "fixtures: ${p:-main} failed:"; cat "$out/check-${p:-main}.log"; exit 1; }) & pids="$pids $!"
done
st=0; for p in $pids; do wait $p || st=1; done
[ $st = 0 ] || exit 1
# models: a host passes one Decision (from B's API) into A's API, in all six
# languages, and the answers agree with Lean's (Models/Answers.lean)
bash "$root/tests/fixtures/small/Fixtures/Models/host-check.sh" "$out/gen" models_
bash "$root/tests/fixtures/small/Fixtures/Models/text-check.sh" "$out/gen" models_
bash "$root/tests/fixtures/small/Fixtures/Models/chain-check.sh" "$out"
bash "$root/tests/fixtures/small/Fixtures/Models/sibling-check.sh" "$out"
bash "$root/tests/fixtures/small/Fixtures/Models/tagged-check.sh" "$out"
# nested options: a host builds none, some none and some (some 5) in each language, and the
# answers equal Lean's (NestedOptionCheck/Answers.lean)
bash "$root/tests/fixtures/small/Fixtures/host-run.sh" nested_option tests.fixtures.small.Fixtures.NestedOptionCheck.Answers "$root/tests/fixtures/small/Fixtures/NestedOptionCheck/host" "$out/gen" NestedOption_
# generic host twins: a generic structure with a list field of its own (Trail) and a generic type
# with a list argument only (Leanto.Step), as arguments and results of exported functions, built
# and read by a host in each language; the answers equal Lean's (HostTwinsCheck/Answers.lean)
bash "$root/tests/fixtures/small/Fixtures/host-run.sh" host_twins tests.fixtures.small.Fixtures.HostTwinsCheck.Answers "$root/tests/fixtures/small/Fixtures/HostTwinsCheck/host" "$out/gen" HostTwins_
# callbacks: a host passes functions to exported functions that call them (twice, combine, pick,
# label, sumMapped, iterate, shift); the answers equal Lean's (CallbacksCheck/Answers.lean)
bash "$root/tests/fixtures/small/Fixtures/host-run.sh" callbacks tests.fixtures.small.Fixtures.CallbacksCheck.Answers "$root/tests/fixtures/small/Fixtures/CallbacksCheck/host" "$out/gen" Callbacks_
# the host is called as often as Lean calls it (the counts are Lean's: CallbacksCountCheck/Answers.lean)
bash "$root/tests/fixtures/small/Fixtures/host-run.sh" callbacks_count tests.fixtures.small.Fixtures.CallbacksCountCheck.Answers "$root/tests/fixtures/small/Fixtures/CallbacksCountCheck/host" "$out/gen" Callbacks_
# the host is called in Lean's order, on the same arguments (CallbacksOrderCheck/Answers.lean)
bash "$root/tests/fixtures/small/Fixtures/host-run.sh" callbacks_order tests.fixtures.small.Fixtures.CallbacksOrderCheck.Answers "$root/tests/fixtures/small/Fixtures/CallbacksOrderCheck/host" "$out/gen" CallbacksOrder_
# a call whose result Lean does not use is not made, and one used on one path is made on that path (CallbacksDeadCheck/Answers.lean)
bash "$root/tests/fixtures/small/Fixtures/host-run.sh" callbacks_dead tests.fixtures.small.Fixtures.CallbacksDeadCheck.Answers "$root/tests/fixtures/small/Fixtures/CallbacksDeadCheck/host" "$out/gen" CallbacksDead_
# every callback type (Nat, Int, UInt8..64, Char, String, Bool) with boundary values, in and out (CallbacksReprCheck/Answers.lean)
bash "$root/tests/fixtures/small/Fixtures/host-run.sh" callbacks_repr tests.fixtures.small.Fixtures.CallbacksReprCheck.Answers "$root/tests/fixtures/small/Fixtures/CallbacksReprCheck/host" "$out/gen" CallbacksRepr_
# a result outside each callback type stops the generated code
bash "$root/tests/fixtures/small/Fixtures/CallbacksReprBadHost/run.sh" "$out/gen" CallbacksRepr_
# a host that breaks the type of what a callback returns: every language stops with an error
bash "$root/tests/fixtures/small/Fixtures/CallbacksBadHost/run.sh" "$out/gen" Callbacks_
# higher-order definitions inside Lean, specialised to the known functions they
# are called with; the answers are Lean's (HigherOrderCheck/Answers.lean)
bash "$root/tests/fixtures/small/Fixtures/host-run.sh" higher_order tests.fixtures.small.Fixtures.HigherOrderCheck.Answers "$root/tests/fixtures/small/Fixtures/HigherOrderCheck/host" "$out/gen" HigherOrder_
# models: A's gen refuses when B's file is missing, or differs from what this
# leanto generates for B (its proof covers B's code; the reference to B's
# file is sound only for that file)
rm -rf "$out/gen/models-missing"; mkdir -p "$out/gen/models-missing"
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.Models.A.Api --to ts --out "$out/gen/models-missing" > "$out/models-missing.log" 2>&1); then
  echo "models-missing: gen accepted A without B's file beside it"; exit 1
fi
grep -q "depends on tests.fixtures.small.Fixtures.Models.B.Api" "$out/models-missing.log" && grep -q "is missing" "$out/models-missing.log" || { cat "$out/models-missing.log"; exit 1; }
grep -q "is a model: a folder of the Lean project" "$out/models-missing.log" || { cat "$out/models-missing.log"; exit 1; }
cp -r "$out/gen/models_ts" "$out/gen/models-tampered"
echo "export const tampered = 1;" >> "$out/gen/models-tampered/tests/fixtures/small/Fixtures/Models/B/Api.ts"
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.Models.A.Api --to ts --out "$out/gen/models-tampered" > "$out/models-tampered.log" 2>&1); then
  echo "models-tampered: gen accepted a B file it did not generate"; exit 1
fi
grep -q "differs from what this leanto generates for tests.fixtures.small.Fixtures.Models.B.Api" "$out/models-tampered.log" || { cat "$out/models-tampered.log"; exit 1; }
# foldr-shaped recursion rewrites (Foldr above); other non-tail list
# recursion is still refused with the stack-safety message
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Refused) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.Refused --to ts --out "$out/gen/refused" > "$out/refused.log" 2>&1); then
  echo "refused: gen accepted a non-foldr recursive definition"; exit 1
fi
grep -q "recursive call not in tail position" "$out/refused.log" || { cat "$out/refused.log"; exit 1; }
# a non-tail recursion over a list that calls a callback would call the host in the reverse order: refused
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.RefusedCallbackOrder) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.RefusedCallbackOrder --to ts --out "$out/gen/refused-callback-order" > "$out/refused-callback-order.log" 2>&1); then
  echo "refused-callback-order: gen accepted a recursion that would call the host in another order"; exit 1
fi
grep -q "call a function passed in as a parameter in another order than Lean" "$out/refused-callback-order.log" || { cat "$out/refused-callback-order.log"; exit 1; }
# the same host call twice on one path is refused (Lean merges equal calls); the same call in two branches is accepted
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.RefusedCallbackRepeat) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.RefusedCallbackRepeat --to ts --out "$out/gen/refused-callback-repeat" > "$out/refused-callback-repeat.log" 2>&1); then
  echo "refused-callback-repeat: gen accepted a repeated host call"; exit 1
fi
for fn in nested sumTwice; do
  grep -q "RefusedCallbackRepeat.$fn: .*the host function call" "$out/refused-callback-repeat.log" || { echo "refused-callback-repeat: $fn"; cat "$out/refused-callback-repeat.log"; exit 1; }
done
grep -q "can run more than once on one path" "$out/refused-callback-repeat.log" && grep -q "Bind the result with .let r :=" "$out/refused-callback-repeat.log" || { echo "refused-callback-repeat: the advice is missing"; exit 1; }
if grep -q "RefusedCallbackRepeat.branches: " "$out/refused-callback-repeat.log"; then echo "refused-callback-repeat: equal calls in two branches were refused"; cat "$out/refused-callback-repeat.log"; exit 1; fi
# a function passed in as a parameter may be called, not stored or partly applied
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.RefusedCallbacks) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.RefusedCallbacks --to ts --out "$out/gen/refused-callbacks" > "$out/refused-callbacks.log" 2>&1); then
  echo "refused-callbacks: gen accepted a stored or partly applied callback"; exit 1
fi
grep -q "RefusedCallbacks.stored: no encoding for" "$out/refused-callbacks.log" || { cat "$out/refused-callbacks.log"; exit 1; }
grep -q "RefusedCallbacks.storedOpt: no encoding for" "$out/refused-callbacks.log" || { cat "$out/refused-callbacks.log"; exit 1; }
for fn in listArg listRes arrayArg mapRes setArg structArg; do
  grep -q "RefusedCallbacks.$fn: .*a callback's arguments and result must be numbers, characters, strings or booleans" "$out/refused-callbacks.log" || { echo "refused-callbacks: $fn"; cat "$out/refused-callbacks.log"; exit 1; }
done
grep -q "RefusedCallbacks.returned: " "$out/refused-callbacks.log" || { cat "$out/refused-callbacks.log"; exit 1; }
grep -q "applies it to only some of its arguments: a callback may only be called on all of its arguments" "$out/refused-callbacks.log" || { cat "$out/refused-callbacks.log"; exit 1; }
# recursion where the function argument changes between calls has no finite
# specialisation: refused, by name, rather than specialised forever
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.HigherOrderRefused) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.HigherOrderRefused --to ts --out "$out/gen/refused-changing" > "$out/refused-changing.log" 2>&1); then
  echo "refused-changing: gen accepted a function argument that changes between recursive calls"; exit 1
fi
grep -q "called recursively with a different function argument" "$out/refused-changing.log" || { cat "$out/refused-changing.log"; exit 1; }
grep -q "no finite specialisation" "$out/refused-changing.log" || { cat "$out/refused-changing.log"; exit 1; }
# per-language name clashes: a codec against a root (NameClashCodec: `decodeFoo`
# against `decode_foo`), roots against roots (NameClashRoots: `fooBar` against
# `foo_bar`) and types against types (NameClashTypes: `BarBaz` against
# `Bar_Baz`, generated --no-codecs so the types clash, not their codecs). The
# Lean names differ, but each printer's spelling collides, so gen refuses by
# name in every language whose spelling collides; TypeScript's names are the
# Lean ones, so there the codec module still generates cleanly
(cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.NameClashCodec --to ts --out "$out/gen/nameclash-ts" > "$out/nameclash-ts.log" 2>&1) || { cat "$out/nameclash-ts.log"; exit 1; }
grep -q "export function encodeFoo" "$out/gen/nameclash-ts/tests/fixtures/small/Fixtures/NameClashCodec.ts" && grep -q "export function decode_foo" "$out/gen/nameclash-ts/tests/fixtures/small/Fixtures/NameClashCodec.ts" || { echo "nameclash-ts: TypeScript does not keep both names"; exit 1; }
for l in py rb go java rs; do
  if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.NameClashCodec --to $l --out "$out/gen/nameclash-codec-$l" > "$out/nameclash-codec-$l.log" 2>&1); then
    echo "nameclash-codec: gen accepted a codec against a root in $l"; exit 1
  fi
done
grep -q "exported functions are both called encode_foo in Python" "$out/nameclash-codec-py.log" || { cat "$out/nameclash-codec-py.log"; exit 1; }
grep -q "exported functions are both called encode_foo in Ruby" "$out/nameclash-codec-rb.log" || { cat "$out/nameclash-codec-rb.log"; exit 1; }
grep -q "exported functions are both called EncodeFoo in Go" "$out/nameclash-codec-go.log" || { cat "$out/nameclash-codec-go.log"; exit 1; }
grep -q "exported functions are both called encodeFoo in Java" "$out/nameclash-codec-java.log" || { cat "$out/nameclash-codec-java.log"; exit 1; }
grep -q "exported functions are both called encode_foo in Rust" "$out/nameclash-codec-rs.log" || { cat "$out/nameclash-codec-rs.log"; exit 1; }
for l in py go; do
  if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.NameClashRoots --to $l --out "$out/gen/nameclash-roots-$l" > "$out/nameclash-roots-$l.log" 2>&1); then
    echo "nameclash-roots: gen accepted two roots with one name in $l"; exit 1
  fi
done
grep -q "exported functions are both called foo_bar in Python" "$out/nameclash-roots-py.log" || { cat "$out/nameclash-roots-py.log"; exit 1; }
grep -q "exported functions are both called FooBar in Go" "$out/nameclash-roots-go.log" || { cat "$out/nameclash-roots-go.log"; exit 1; }
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.NameClashTypes --to py --out "$out/gen/nameclash-types-py" --no-codecs > "$out/nameclash-types-py.log" 2>&1); then
  echo "nameclash-types: gen accepted two types with one name in Python"; exit 1
fi
grep -q "types are both called BarBaz in Python" "$out/nameclash-types-py.log" || { cat "$out/nameclash-types-py.log"; exit 1; }
# a function with a callback has no JSON form: the schema is written without it
(cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.Callbacks --to ts --out "$out/gen/callbacks-schema" --emit-schema "$out/callbacks-schema.json" > "$out/callbacks-schema.log" 2>&1) || { cat "$out/callbacks-schema.log"; exit 1; }
test -s "$out/callbacks-schema.json" || { echo "callbacks-schema: no schema written"; exit 1; }
if grep -q '"twice"' "$out/callbacks-schema.json"; then echo "callbacks-schema: a function with a callback is in the schema"; exit 1; fi
# models: C calling B's internal helper (not B's public API) is refused
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Models.C.Bad) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.Models.C.Bad --to ts --out "$out/gen/models-bad" > "$out/models-bad.log" 2>&1); then
  echo "models-bad: gen accepted a cross-model call to a non-public declaration"; exit 1
fi
grep -q "calls Small.Fixtures.Models.B.helper, which is not part of tests.fixtures.small.Fixtures.Models.B's public API" "$out/models-bad.log" || { cat "$out/models-bad.log"; exit 1; }
grep -q "is a model: a folder of the Lean project" "$out/models-bad.log" || { cat "$out/models-bad.log"; exit 1; }
# models: D's public operations expose private types; gen refuses each
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Models.D.Private) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.Models.D.Private --to ts --out "$out/gen/models-private" > "$out/models-private.log" 2>&1); then
  echo "models-private: gen accepted a private type in a public signature"; exit 1
fi
grep -q "useHidden.*Hidden.*private type" "$out/models-private.log" || { cat "$out/models-private.log"; exit 1; }

echo "fixtures: six languages generated and compiled"
