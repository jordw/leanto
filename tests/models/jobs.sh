#!/usr/bin/env bash
# `leanto models` with several models at once: what it writes and says is what it does one by one, in every language, with the files that the
# models share; a model waits for those that it uses; and what is wrong with one is said, with the others' outcome.
#   bash tests/models/jobs.sh <scratch>   (lane models)
set -euo pipefail
. tests/lanes/lib.sh
root="$PWD"; d="$1/jobs"; rm -rf "$d"; mkdir -p "$d/one"; cd "$d/one"
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
cp "$root/lean-toolchain" .
models="Base Left Right Top Alone"
for m in $models; do
  mkdir $m
  case $m in Base|Alone) uses= ;; Left|Right) uses=Base ;; Top) uses="Left Right" ;; esac
  { echo "import Leanto"; for u in $uses; do echo "import $u.Api"; done; echo "namespace $m"
    [ $m != Base ] || printf '@[leanto] structure Box where\n  xs : List Nat\n@[leanto] def empty : Box := ⟨[]⟩\n'
    body="n + 1"; for u in $uses; do body="$u.step ($body)"; done
    echo "@[leanto] def step (n : Nat) : Nat := $body"
    [ $m != Left ] || echo "@[leanto] def put (b : Base.Box) (n : Nat) : Base.Box := ⟨n :: b.xs⟩"
    echo "end $m"; } > $m/Api.lean
  case $m in Base|Alone) by=$m.step ;; Top) by="Base.step, Left.step, Right.step, Top.step" ;; *) by="Base.step, $m.step" ;; esac
  printf 'import %s.Api\nnamespace %s.Spec\n/-- It grows. -/\ndef grows : Prop := ∀ n : Nat, n < %s.step n\nend %s.Spec\n' $m $m $m $m > $m/Spec.lean
  printf 'import %s.Spec\nnamespace %s\ntheorem grows : Spec.grows := by intro n; simp only [%s]; omega\nend %s\n' $m $m "$by" $m > $m/Proof.lean
done
{ printf 'name = "jobs"\n[[require]]\nname = "leanto"\npath = "%s"\n' "$root"
  for m in $models; do printf '[[lean_lib]]\nname = "%s"\nglobs = ["%s.+"]\n' $m $m; done; } > lakefile.toml
{ echo '[out]'; for l in ts py rb go java rs; do echo "$l = \"gen/$l\""; done; } > leanto.toml
sed -i 's/^end Left.Spec/\/-- It is in front. -\/\ndef puts : Prop := ∀ (b : Base.Box) (n : Nat), (Left.put b n).xs = n :: b.xs\n&/' Left/Spec.lean
sed -i 's/^end Left/theorem puts : Spec.puts := fun _ _ => rfl\n&/' Left/Proof.lean
cp -r . "$d/many"
export LEANTO_GEN_CACHE_DIR="$d/cache"
(cd "$d/one" && lake exe leanto models update --jobs 1) > "$d/log" 2>&1 || fail "one by one"
grep '^model ' "$d/log" > "$d/one.says"
rm -rf "$d/cache"
(cd "$d/many" && lake exe leanto models update --jobs 4) > "$d/log" 2>&1 || fail "four at once"
grep '^model ' "$d/log" > "$d/many.says"
diff "$d/one.says" "$d/many.says" > "$d/log" || fail "the models are in another order"
diff -r -x .lake "$d/one" "$d/many" > "$d/log" || fail "other files"
(cd "$d/many" && lake exe leanto models check --jobs 4) > "$d/log" 2>&1 || fail "check, four at once"
# one that is stale is named, and nothing else
echo "// changed" >> "$d/many/gen/ts/Right/Api.ts"
if (cd "$d/many" && lake exe leanto models check --jobs 4) > "$d/log" 2>&1; then fail "check took changed code"; fi
grep -q 'model Right: step generated code failed' "$d/log" || fail "the changed file's model"
# a file that can't be written is that model's failure, and the others are finished
mv "$d/many/Right/schema.json" "$d/right.json"; mkdir "$d/many/Right/schema.json"
if (cd "$d/many" && lake exe leanto models update --jobs 4) > "$d/log" 2>&1; then fail "a schema.json that can't be written"; fi
grep -q 'model Right: step files failed' "$d/log" || fail "the model whose file can't be written isn't named"
grep -q '^model Base: .* ok' "$d/log" || fail "what is right isn't said"
if ls -d "$d"/many/.lake/leanto-models-scratch-* > /dev/null 2>&1; then fail "scratch is left behind"; fi
rmdir "$d/many/Right/schema.json"; mv "$d/right.json" "$d/many/Right/schema.json"
# one that gen refuses: those that use it aren't begun
sed -i 's/^end Right/@[leanto] def bad (n : Nat) : IO Nat := pure n\nend Right/' "$d/many/Right/Api.lean"
if (cd "$d/many" && lake exe leanto models update --without-proofs --jobs 4) > "$d/log" 2>&1; then fail "update took IO"; fi
grep -q 'model Right: step gen failed' "$d/log" || fail "the refused model"
if grep -q '^model Top' "$d/log"; then fail "Top was generated after Right failed"; fi
for bad in 0 x ""; do
  if (cd "$d/many" && lake exe leanto models check --jobs $bad) > "$d/log" 2>&1; then fail "--jobs '$bad'"; fi
  grep -q -- '--jobs wants a number' "$d/log" || fail "--jobs '$bad' isn't named"
done
(cd "$d/many" && lake exe leanto models check --json --jobs 0) > "$d/log" 2>/dev/null && fail "--json --jobs 0"
grep -q '"ok":false' "$d/log" || fail "--json --jobs 0 gives no JSON"
# a control group's limit counts, and what the kernel keeps of files doesn't: 6 GiB, of which 2 are in use and 1 of those is files
g="$d/groups"; mkdir -p "$g/a/b" "$d/v1/memory/c"
echo 6442450944 > "$g/a/memory.max"; echo 2147483648 > "$g/a/memory.current"; printf 'file 5\ninactive_file 1073741824\n' > "$g/a/memory.stat"
echo max > "$g/a/b/memory.max"
echo 1000 > "$d/v1/memory/c/memory.limit_in_bytes"; echo 400 > "$d/v1/memory/c/memory.usage_in_bytes"
cat > "$d/groups.lean" <<E
import Leanto.Cli.ModelsCmd
open Leanto.Cli.ModelsCmd
#eval groupMemory "0::/a/b" "$g"
#eval groupMemory "3:cpu:/c\n4:memory:/c" "$d/v1"
#eval groupMemory "0::/not/there" "$g"
E
lake env lean "$d/groups.lean" > "$d/log" 2>&1 || fail "groupMemory"
[ "$(cat "$d/log")" = "some 5368709120
some 600
none" ] || fail "what control groups leave"
echo "models: several at once: passed"
