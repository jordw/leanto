#!/usr/bin/env bash
# What gen refuses, or leaves out, among the fixtures: a case of
# tests/fixtures/small/fixtures.sh, which runs them side by side.
#   bash tests/fixtures/small/refusals.sh <fixtures.sh's scratch dir> <case>
set -euo pipefail
out="${1:?usage: refusals.sh <scratch dir> <case>}"
root="$(cd "$(dirname "$0")/../../.." && pwd)"
case "${2:-}" in
models-stale)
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
;;
refused)
# foldr-shaped recursion rewrites (Foldr above); other non-tail list
# recursion is still refused with the stack-safety message
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Refused) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.Refused --to ts --out "$out/gen/refused" > "$out/refused.log" 2>&1); then
  echo "refused: gen accepted a non-foldr recursive definition"; exit 1
fi
grep -q "recursive call not in tail position" "$out/refused.log" || { cat "$out/refused.log"; exit 1; }
;;
callback-order)
# a non-tail recursion over a list that calls a callback would call the host in the reverse order: refused
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.RefusedCallbackOrder) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.RefusedCallbackOrder --to ts --out "$out/gen/refused-callback-order" > "$out/refused-callback-order.log" 2>&1); then
  echo "refused-callback-order: gen accepted a recursion that would call the host in another order"; exit 1
fi
grep -q "call a function passed in as a parameter in another order than Lean" "$out/refused-callback-order.log" || { cat "$out/refused-callback-order.log"; exit 1; }
;;
attach)
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.RefusedAttach) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.RefusedAttach --to ts --out "$out/gen/refused-attach" > "$out/refused-attach.log" 2>&1); then
  echo "refused-attach: gen accepted a type that depends on a value"; exit 1
fi
grep -q "xs.attach. makes one" "$out/refused-attach.log" || { cat "$out/refused-attach.log"; exit 1; }
;;
library)
# one of Lean's own functions whose inside has a type that depends on a value: the message says which function, and why
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.RefusedLibrary) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.RefusedLibrary --to ts --out "$out/gen/refused-library" > "$out/refused-library.log" 2>&1); then
  echo "refused-library: gen accepted a type that depends on a value"; exit 1
fi
{ grep -q '`Array.idxOf?` comes with Lean' "$out/refused-library.log" && grep -q "depends on a value, .xs." "$out/refused-library.log" && ! grep -q "free variables" "$out/refused-library.log"; } ||
  { cat "$out/refused-library.log"; exit 1; }
;;
mixed)
# two models' files that each declare a type of Lean's own: a file that takes both is refused, and TypeScript's compiles. Two with a map of
# lists have one type of it, the runtime's, and a file that takes both compiles in every language
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Models.RefusedMixed.Api tests.fixtures.small.Fixtures.Models.MixedMaps.Api) || exit 1
mixed() (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen "tests.fixtures.small.Fixtures.Models.$1.Api" "${@:2}")
to="--to ts --out $out/gen/mixed_ts --to go --out $out/gen/mixed_go --to java --out $out/gen/mixed_java --to rs --out $out/gen/mixed_rs --to py --out $out/gen/mixed_py --to rb --out $out/gen/mixed_rb"
for m in SharedMap SharedMapOther; do mixed $m $to > "$out/mixed.log" 2>&1 || { cat "$out/mixed.log"; exit 1; }; done
mixed MixedMaps $to --compile > "$out/mixed.log" 2>&1 || { cat "$out/mixed.log"; exit 1; }
for l in go java rs py rb; do
  if mixed RefusedMixed --to $l --out "$out/gen/mixed_$l" > "$out/mixed-$l.log" 2>&1; then echo "mixed: gen accepted two files' types of a sum as one, in $l"; exit 1; fi
  grep -q "has to do with those of .*SharedMap.* and .*SharedMapOther" "$out/mixed-$l.log" || { cat "$out/mixed-$l.log"; exit 1; }
done
mixed RefusedMixed --to ts --out "$out/gen/mixed_ts" > "$out/mixed.log" 2>&1 || { cat "$out/mixed.log"; exit 1; }
(cd "$out/gen/mixed_ts" && echo '{"type":"module"}' > package.json &&
  sed 's#"include".*#"include": ["**/*.ts"]#' "$root/tests/fixtures/small/config/tsconfig.json" > tsconfig.json && tsc -p .)
;;
callback-repeat)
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
;;
callback-decide)
# calls in a `decide` that are made twice, or that Lean may make otherwise than the generated code; and a refusal names its function once
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.RefusedCallbackDecide) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.RefusedCallbackDecide --to ts --out "$out/gen/refused-callback-decide" > "$out/refused-callback-decide.log" 2>&1); then
  echo "refused-callback-decide: gen accepted a repeated host call"; exit 1
fi
for fn in $(sed -n 's/^@\[leanto\] def \([A-Za-z]*\).*/\1/p' "$root/tests/fixtures/small/Fixtures/RefusedCallbackDecide.lean"); do
  grep -q "error: Small.Fixtures.RefusedCallbackDecide.$fn: the host function call" "$out/refused-callback-decide.log" || { echo "refused-callback-decide: $fn"; cat "$out/refused-callback-decide.log"; exit 1; }
done
;;
callback-loops)
# a call of a function passed in, in the body of a \`for\` or in a function that makes a list: refused, saying why; what the
# messages say to write is translated
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.RefusedCallbackLoops tests.fixtures.small.Fixtures.CallbackLoopAdvice) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.RefusedCallbackLoops --to ts --out "$out/gen/refused-callback-loops" > "$out/refused-callback-loops.log" 2>&1); then
  echo "refused-callback-loops: gen accepted them"; exit 1
fi
# (the message prints the call over two lines)
grep -q "RefusedCallbackLoops.forSum: .*the host function call" "$out/refused-callback-loops.log" && grep -q 'is in the body of a `for` and reads none of the variables that the loop changes' "$out/refused-callback-loops.log" || { cat "$out/refused-callback-loops.log"; exit 1; }
grep -q "RefusedCallbackLoops.mapped makes a list by calling itself for the rest of it" "$out/refused-callback-loops.log" || { cat "$out/refused-callback-loops.log"; exit 1; }
(cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.CallbackLoopAdvice --to ts --out "$out/gen/callback-loop-advice" > "$out/callback-loop-advice.log" 2>&1) || { cat "$out/callback-loop-advice.log"; exit 1; }
;;
loop-recursion)
# a function that calls itself from inside a loop
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.RefusedLoopRecursion) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.RefusedLoopRecursion --to ts --out "$out/gen/refused-loop-recursion" > "$out/refused-loop-recursion.log" 2>&1); then
  echo "refused-loop-recursion: gen accepted them"; exit 1
fi
for fn in inFor inFold; do
  grep -q "RefusedLoopRecursion.$fn: $fn calls itself from inside a loop" "$out/refused-loop-recursion.log" || { echo "refused-loop-recursion: $fn"; cat "$out/refused-loop-recursion.log"; exit 1; }
done
;;
nested-twins)
# a type made of itself that holds what holds it: the refusal gives that reason
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.RefusedNestedTwins) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.RefusedNestedTwins --to ts --out "$out/gen/refused-nested-twins" > "$out/refused-nested-twins.log" 2>&1); then
  echo "refused-nested-twins: gen accepted them"; exit 1
fi
for why in 'boxed: .*`Leanto.Map` is a type made of itself, and here it holds'; do
  grep -q "RefusedNestedTwins.$why" "$out/refused-nested-twins.log" || { echo "refused-nested-twins: $why"; cat "$out/refused-nested-twins.log"; exit 1; }
done
;;
callbacks)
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
;;
changing)
# recursion where the function argument changes between calls has no finite
# specialisation: refused, by name, rather than specialised forever
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.HigherOrderRefused) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.HigherOrderRefused --to ts --out "$out/gen/refused-changing" > "$out/refused-changing.log" 2>&1); then
  echo "refused-changing: gen accepted a function argument that changes between recursive calls"; exit 1
fi
grep -q "called recursively with a different function argument" "$out/refused-changing.log" || { cat "$out/refused-changing.log"; exit 1; }
grep -q "no finite specialisation" "$out/refused-changing.log" || { cat "$out/refused-changing.log"; exit 1; }
;;
name-clash)
# per-language name clashes: roots against roots (NameClashRoots: `fooBar`
# against `foo_bar`) and types against types (NameClashTypes: `BarBaz` against
# `Bar_Baz`). The Lean names differ, but each printer's spelling collides, so
# gen refuses by name in every language whose spelling collides; TypeScript's
# names are the Lean ones, so there the module still generates cleanly
(cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.NameClashRoots --to ts --out "$out/gen/nameclash-ts" > "$out/nameclash-ts.log" 2>&1) || { cat "$out/nameclash-ts.log"; exit 1; }
grep -q "export function fooBar" "$out/gen/nameclash-ts/tests/fixtures/small/Fixtures/NameClashRoots.ts" && grep -q "export function foo_bar" "$out/gen/nameclash-ts/tests/fixtures/small/Fixtures/NameClashRoots.ts" || { echo "nameclash-ts: TypeScript does not keep both names"; exit 1; }
for l in py rb go java rs; do
  if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.NameClashRoots --to $l --out "$out/gen/nameclash-roots-$l" > "$out/nameclash-roots-$l.log" 2>&1); then
    echo "nameclash-roots: gen accepted two roots with one name in $l"; exit 1
  fi
done
grep -q "exported functions are both called foo_bar in Python" "$out/nameclash-roots-py.log" || { cat "$out/nameclash-roots-py.log"; exit 1; }
grep -q "exported functions are both called foo_bar in Ruby" "$out/nameclash-roots-rb.log" || { cat "$out/nameclash-roots-rb.log"; exit 1; }
grep -q "exported functions are both called FooBar in Go" "$out/nameclash-roots-go.log" || { cat "$out/nameclash-roots-go.log"; exit 1; }
grep -q "exported functions are both called fooBar in Java" "$out/nameclash-roots-java.log" || { cat "$out/nameclash-roots-java.log"; exit 1; }
grep -q "exported functions are both called foo_bar in Rust" "$out/nameclash-roots-rs.log" || { cat "$out/nameclash-roots-rs.log"; exit 1; }
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.NameClashTypes --to py --out "$out/gen/nameclash-types-py" > "$out/nameclash-types-py.log" 2>&1); then
  echo "nameclash-types: gen accepted two types with one name in Python"; exit 1
fi
grep -q "types are both called BarBaz in Python" "$out/nameclash-types-py.log" || { cat "$out/nameclash-types-py.log"; exit 1; }
;;
callbacks-schema)
# a function with a callback: the schema is written without it
(cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.Callbacks --to ts --out "$out/gen/callbacks-schema" --emit-schema "$out/callbacks-schema.json" > "$out/callbacks-schema.log" 2>&1) || { cat "$out/callbacks-schema.log"; exit 1; }
test -s "$out/callbacks-schema.json" || { echo "callbacks-schema: no schema written"; exit 1; }
if grep -q '"twice"' "$out/callbacks-schema.json"; then echo "callbacks-schema: a function with a callback is in the schema"; exit 1; fi
;;
models-internal)
# models: C calling B's internal helper (not B's public API) is refused
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Models.C.Bad) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.Models.C.Bad --to ts --out "$out/gen/models-bad" > "$out/models-bad.log" 2>&1); then
  echo "models-bad: gen accepted a cross-model call to a non-public declaration"; exit 1
fi
grep -q "calls Small.Fixtures.Models.B.helper, which is not part of tests.fixtures.small.Fixtures.Models.B's public API" "$out/models-bad.log" || { cat "$out/models-bad.log"; exit 1; }
grep -q "is a model: a folder of the Lean project" "$out/models-bad.log" || { cat "$out/models-bad.log"; exit 1; }
;;
models-private)
# models: D's public operations expose private types; gen refuses each
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Models.D.Private) || exit 1
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.Models.D.Private --to ts --out "$out/gen/models-private" > "$out/models-private.log" 2>&1); then
  echo "models-private: gen accepted a private type in a public signature"; exit 1
fi
grep -q "useHidden.*Hidden.*private type" "$out/models-private.log" || { cat "$out/models-private.log"; exit 1; }
;;
*) echo "refusals.sh: no case '${2:-}'"; exit 2 ;;
esac
