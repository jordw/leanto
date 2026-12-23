#!/usr/bin/env bash
# The gen cache never serves a result that was not proved on the inputs of this gen
# (Leanto/Cli/Gen/Cache.lean, "The gen cache"). Each case writes an entry, changes one input the proof
# depended on and expects the next gen to prove again ("proved before on these exact inputs"
# is the cache hit). Host projects of its own in scratch, requiring leanto by path.
set -euo pipefail
base="${1:?usage: bash tests/genout/cache-audit.sh <scratch> [project|proofs|dependency|shared]}"
part="${2:-all}"   # one part, with a directory and a cache of its own; default: all
. tests/lanes/lib.sh
d="$base/genout-cache-audit-$part"; rm -rf "$d"; mkdir -p "$d"
root=/work
fail() { echo "FAIL: $*" >&2; exit 1; }
hit() { grep -q "proved before on these exact inputs" "$1"; }
lakefile() { # lakefile <name> <libs...>: requires leanto by path (and $EXTRA_REQUIRE)
  local n=$1; shift
  local all; all=$(printf '"%s", ' "$@"); all=${all%, }
  printf 'name = "%s"\ndefaultTargets = [%s]\n\n[[require]]\nname = "leanto"\npath = "%s"\n%s\n' "$n" "$all" "$root" "${EXTRA_REQUIRE:-}"
  for l in "$@"; do
    case $l in
      Specs|Proofs|Lemmas) printf '[[lean_lib]]\nname = "%s"\nglobs = ["%s.+"]\n\n' "$l" "$l" ;;
      *) printf '[[lean_lib]]\nname = "%s"\n\n' "$l" ;;
    esac
  done
}
logic() { # logic <dir> <spec doc>: the model, its spec and proof
  mkdir -p "$1/Specs" "$1/Proofs"
  cp "$root/lean-toolchain" "$1/lean-toolchain"
  printf 'import Leanto\nnamespace Logic\n@[leanto] def inc (n : Nat) : Nat := n + 1\nend Logic\n' > "$1/Logic.lean"
  printf 'import Logic\nnamespace Logic.Spec\n/-- %s -/\ndef incGrows : Prop := ∀ n, n < inc n\nend Logic.Spec\n' "$2" > "$1/Specs/Logic.lean"
  printf 'import Specs.Logic\nnamespace Logic\ntheorem incGrows : Spec.incGrows := by intro n; unfold inc; omega\nend Logic\n' > "$1/Proofs/Logic.lean"
}
# a gen in project $1 (stderr to $2), the rest are leanto's arguments
g() { local p=$1 err=$2; shift 2; (cd "$p" && lake exe leanto "$@") > /dev/null 2> "$err" || { cat "$err" >&2; return 1; }; }
nohit() { if hit "$1"; then cat "$1"; fail "$2"; fi; }
yeshit() { hit "$1" || { cat "$1"; fail "$2"; }; }

export LEANTO_GEN_CACHE_DIR="$d/cache"
in_part() { [ "$part" = all ] || [ "$part" = "$1" ]; }
case "$part" in all|project|proofs|dependency|shared) ;; *) fail "no part '$part'" ;; esac

if in_part project; then
echo "== a project with a model, a spec and a proof"
p="$d/a"; logic "$p" "the first statement"
lakefile a Logic Specs Proofs > "$p/lakefile.toml"
(cd "$p" && lake build -q)
P=(--proofs Specs Proofs)

echo "== kernel: an entry written with LEANTO_KERNEL=skip is not served to a gen the kernel checks"
LEANTO_KERNEL=skip g "$p" "$d/k1.err" gen Logic --to ts --out "$d/k1" "${P[@]}"
nohit "$d/k1.err" "first gen hit"
LEANTO_KERNEL=skip g "$p" "$d/k2.err" gen Logic --to ts --out "$d/k2" "${P[@]}"
yeshit "$d/k2.err" "a second skip gen did not hit its own entry"
env -u LEANTO_KERNEL bash -c 'cd "$0" && lake exe leanto "$@"' "$p" gen Logic --to ts --out "$d/k3" "${P[@]}" > /dev/null 2> "$d/k3.err"
nohit "$d/k3.err" "a skip entry served to a kernel-checked gen"
grep -rq "translation: NOT checked by Lean's kernel" "$d/k1" || fail "a file whose proofs the kernel didn't check doesn't say so"
! grep -rq "NOT checked" "$d/k3" && grep -rq "translation: proved" "$d/k3" || fail "a file whose proofs the kernel checked doesn't say so"
env -u LEANTO_KERNEL bash -c 'cd "$0" && lake exe leanto "$@"' "$p" gen Logic --to ts --out "$d/k4" "${P[@]}" > /dev/null 2> "$d/k4.err"
yeshit "$d/k4.err" "a kernel-checked gen did not hit its own entry"
LEANTO_KERNEL=skip g "$p" "$d/k5.err" gen Logic --to ts --out "$d/k5" "${P[@]}"
yeshit "$d/k5.err" "the skip entry was replaced by a checked one"

echo "== options: --require-spec and another proofs list are other entries"
g "$p" "$d/o1.err" gen Logic --to ts --out "$d/o1" "${P[@]}" --require-spec
nohit "$d/o1.err" "--require-spec served an entry written without it"
g "$p" "$d/o2.err" gen Logic --to ts --out "$d/o2" --proofs Proofs Specs
nohit "$d/o2.err" "another --proofs list served an entry written with --proofs Specs Proofs"
g "$p" "$d/o3.err" gen Logic --to ts --out "$d/o3"
nohit "$d/o3.err" "a gen without --proofs served one written with them"

echo "== a changed spec (rebuilt) is proved again"
g "$p" "$d/s0.err" gen Logic --to ts --out "$d/s0" "${P[@]}"
yeshit "$d/s0.err" "setup: no hit before the change"
sed -i 's/the first statement/the second statement/' "$p/Specs/Logic.lean"
(cd "$p" && lake build -q)
g "$p" "$d/s1.err" gen Logic --to ts --out "$d/s1" "${P[@]}"
nohit "$d/s1.err" "a gen after the spec changed served the old entry"

echo "== a changed proof (rebuilt) is proved again"
g "$p" "$d/p0.err" gen Logic --to ts --out "$d/p0" "${P[@]}"
yeshit "$d/p0.err" "setup: no hit before the change"
sed -i 's/by intro n; unfold inc; omega/by intro n; unfold inc; exact Nat.lt_succ_self n/' "$p/Proofs/Logic.lean"
(cd "$p" && lake build -q)
g "$p" "$d/p1.err" gen Logic --to ts --out "$d/p1" "${P[@]}"
nohit "$d/p1.err" "a gen after the proof changed served the old entry"

echo "== an imported module changed: proved again, its .olean.hash missing too"
g "$p" "$d/i0.err" gen Logic --to ts --out "$d/i0"
g "$p" "$d/i0b.err" gen Logic --to ts --out "$d/i0b"
yeshit "$d/i0b.err" "setup: no hit before the change"
printf 'import Leanto\nnamespace Logic\n@[leanto] def inc (n : Nat) : Nat := n + 1\n@[leanto] def dec (n : Nat) : Nat := n - 1\nend Logic\n' > "$p/Logic.lean"
(cd "$p" && lake build -q)
rm -f "$p"/.lake/build/lib/lean/Logic.olean.hash
g "$p" "$d/i1.err" gen Logic --to ts --out "$d/i1"
nohit "$d/i1.err" "an imported module changed (its .olean.hash missing) and the old entry was served"
grep -rq "dec" "$d/i1" || fail "the gen after the change lacks the new function"
fi

if in_part dependency; then
echo "== a model in a dependency package, its spec and proof there too"
q="$d/dep"; logic "$q" "dependency first"
lakefile dep Logic Specs Proofs > "$q/lakefile.toml"
r="$d/root"; mkdir -p "$r"; cp "$root/lean-toolchain" "$r/lean-toolchain"
printf 'import Leanto\n' > "$r/Root.lean"
EXTRA_REQUIRE=$(printf '\n[[require]]\nname = "dep"\npath = "%s"\n' "$q") lakefile root Root > "$r/lakefile.toml"
(cd "$q" && lake build -q); (cd "$r" && lake build -q)
D=(--proofs Specs.Logic Proofs.Logic)
g "$r" "$d/d0.err" gen Logic --to ts --out "$d/d0" "${D[@]}" || { cat "$d/d0.err"; fail "setup: gen of the dependency's model"; }
g "$r" "$d/d1.err" gen Logic --to ts --out "$d/d1" "${D[@]}"
yeshit "$d/d1.err" "setup: no hit"
sed -i 's/dependency first/dependency second/' "$q/Specs/Logic.lean"
(cd "$q" && lake build -q)
g "$r" "$d/d2.err" gen Logic --to ts --out "$d/d2" "${D[@]}"
nohit "$d/d2.err" "a spec changed in a dependency package and the old entry was served"
fi

if in_part proofs; then
echo "== --proofs: another model's change is a hit; a change to anything the proofs import is not"
m="$d/two"; logic "$m" "two models"
mkdir -p "$m/Lemmas"
printf 'theorem Lemmas.base (n : Nat) : n < n + 1 := Nat.lt_succ_self n\n' > "$m/Lemmas/Base.lean"
printf 'import Lemmas.Base\ntheorem Lemmas.step (n : Nat) : n < n + 1 := Lemmas.base n\n' > "$m/Lemmas/Step.lean"
printf 'import Specs.Logic\nimport Lemmas.Step\nnamespace Logic\ntheorem incGrows : Spec.incGrows := by intro n; unfold inc; exact Lemmas.step n\nend Logic\n' > "$m/Proofs/Logic.lean"
printf 'import Leanto\nnamespace Other\n@[leanto] def twice (n : Nat) : Nat := n + n\nend Other\n' > "$m/Other.lean"
printf 'import Other\nnamespace Other.Spec\n/-- no less -/\ndef twiceGe : Prop := ∀ n, n ≤ twice n\nend Other.Spec\n' > "$m/Specs/Other.lean"
printf 'import Specs.Other\nnamespace Other\ntheorem twiceGe : Spec.twiceGe := by intro n; unfold twice; omega\nend Other\n' > "$m/Proofs/Other.lean"
lakefile two Logic Other Lemmas Specs Proofs > "$m/lakefile.toml"
(cd "$m" && lake build -q)
M=(--proofs Specs.Logic Proofs.Logic)
lib="$m/.lake/build/lib/lean"
g "$m" "$d/m0.err" gen Logic --to ts --out "$d/m0" "${M[@]}"
nohit "$d/m0.err" "first gen hit"
cat "$lib/Other.olean" "$lib/Specs/Other.olean" "$lib/Proofs/Other.olean" > "$d/other.before"
for f in Other Specs/Other Proofs/Other; do
  printf 'theorem probe%s : True := trivial\n' "${f%%/*}" >> "$m/$f.lean"
done
(cd "$m" && lake build -q)
if cat "$lib/Other.olean" "$lib/Specs/Other.olean" "$lib/Proofs/Other.olean" | cmp -s - "$d/other.before"; then
  fail "setup: the other model's build did not change"
fi
g "$m" "$d/m1.err" gen Logic --to ts --out "$d/m1" "${M[@]}"
yeshit "$d/m1.err" "a change to another model, its spec and its proof proved this one again"
LEANTO_GEN_CACHE=0 g "$m" "$d/m2.err" gen Logic --to ts --out "$d/m2" "${M[@]}"
diff -r "$d/m1" "$d/m2" || fail "the entry served after another model changed differs from a gen without the cache"
printf 'theorem Lemmas.probeStep : True := trivial\n' >> "$m/Lemmas/Step.lean"
(cd "$m" && lake build -q)
g "$m" "$d/m3.err" gen Logic --to ts --out "$d/m3" "${M[@]}"
nohit "$d/m3.err" "a module the proof imports changed and the old entry was served"
printf 'theorem Lemmas.probeBase : True := trivial\n' >> "$m/Lemmas/Base.lean"
(cd "$m" && lake build -q)
g "$m" "$d/m4.err" gen Logic --to ts --out "$d/m4" "${M[@]}"
nohit "$d/m4.err" "a module the proof imports through another changed and the old entry was served"
# not rebuilt by hand: gen brings the proofs' imports up to date before it looks in the cache
printf 'theorem Lemmas.probeUnbuilt : True := trivial\n' >> "$m/Lemmas/Base.lean"
g "$m" "$d/m5.err" gen Logic --to ts --out "$d/m5" "${M[@]}"
nohit "$d/m5.err" "an indirect import of the proof changed, not yet built, and the old entry was served"
g "$m" "$d/m6.err" gen Logic --to ts --out "$d/m6" "${M[@]}"
yeshit "$d/m6.err" "the same inputs were proved again"
fi

if in_part shared; then
echo "== one cache directory, two projects with the same module names and other sources"
for n in x y; do
  logic "$d/$n" "project $n"; lakefile $n Logic Specs Proofs > "$d/$n/lakefile.toml"
done
printf 'import Leanto\nnamespace Logic\n@[leanto] def inc (n : Nat) : Nat := n + 1\n@[leanto] def other (n : Nat) : Nat := n * 3\nend Logic\n' > "$d/y/Logic.lean"
for n in x y; do (cd "$d/$n" && lake build -q); done
g "$d/x" "$d/x.err" gen Logic --to ts --out "$d/xo"
g "$d/y" "$d/y.err" gen Logic --to ts --out "$d/yo"
nohit "$d/y.err" "project y was served project x's entry"
grep -rq "other" "$d/yo" || fail "project y's output lacks its own function"
if grep -rq "other" "$d/xo"; then fail "project x's output has y's function"; fi
fi

echo "gen cache audit ($part): kernel mode, options, specs, proofs, imports, dependency packages, other models, indirect imports, shared directory"
