# Lane build: runs first, alone; every other lane uses what it leaves.
#   lake build of leanto and of the dev package (dev/: the examples, specs,
#   proofs and the small core's tests, Small/; building Small.Show* writes the
#   generated samples the language lanes check), leanto check and summary of
#   Specs, proposals and Proofs, the runtime models' quotes, the Lean-side
#   tests (tests/lean), links, the release gates, bin/bump-version --check
#   and gen's writing rules (tests/genout).
# LEANTO_BUILD_CHECKS=0 (bin/test --no-build-checks) builds only.
. tests/lanes/lib.sh
checks=true; [ "${LEANTO_BUILD_CHECKS:-1}" = 0 ] && checks=false

# The package hosts require (lakefile.toml) is the `Leanto` library and the
# `leanto` command only: everything else is in dev/, so its module names
# (Specs.*, Examples.*) never clash with a host's.
libs="$(sed -n 's/^name = "\(.*\)"$/\1/p' lakefile.toml | LC_ALL=C sort | tr '\n' ' ')"
if [ "$(echo "$libs" | tr ' ' '\n' | grep -v '^$' | grep -cvx 'Leanto\|leanto')" != 0 ]; then
  echo "lakefile.toml declares more than the Leanto library and the leanto command: $libs" >&2; exit 1
fi

# include_str staleness guard: Lake does not rebuild a module when a file
# it embeds changes (moreDeps does not feed module traces in this Lake
# version). Touch each embedding source whose included file is newer
# than its olean, so the build below cannot ship stale templates/runtimes.
for src in $(grep -rl 'include_str "' Leanto --include='*.lean'); do
  mod=$(echo "$src" | sed 's/\.lean$//; s|/|.|g')
  olean=".lake/build/lib/lean/${mod}.olean"
  [ -f "$olean" ] || continue
  for inc in $(grep -o 'include_str "[^"]*"' "$src" | sed 's/include_str "//; s/"$//' | sort -u); do
    dep=$(realpath -m "$(dirname "$src")/$inc")
    rel=${dep#/work/}
    if [ "$rel" -nt "$olean" ]; then touch "$src"; break; fi
  done
done

step "lake build (leanto, then dev/ and the small core's tests)"
lake build 2>&1 | grep -v '^✔' || true
lake build > /dev/null
# the Show* modules write the generated samples when they build
rm -f dev/.lake/build/lib/lean/Small/Show*.trace dev/.lake/build/lib/lean/Small/Show*.olean
# and nothing a previous build wrote is left there for the lanes to test
# (a file, and the folder under .lake/<lang>-new it is in, if it is in one)
for f in $(grep -ho '"\.\./\.lake/[a-z]*-new/[^"]*"' Small/Show*.lean | tr -d '"' | sed 's#^\.\./##' | sort -u); do
  rm -f "$f"; case "$f" in .lake/*-new/*/*) rm -rf "$(echo "$f" | cut -d/ -f1-3)";; esac
done
(cd dev && lake build 2>&1 | grep -v '^✔') || true
(cd dev && lake build Small > /dev/null)

if $checks; then
  step "leanto check Specs proposals Proofs (every spec proved, no sorry, standard axioms)"
  if out="$(leanto --root .. check Specs proposals Proofs)"; then echo "$out" | tail -n 1
  else echo "$out"; exit 1; fi
  leanto --root .. summary Specs proposals Proofs > /dev/null
  step "Leanto/Runtime: no sorry or axiom, the quoted runtime source current (tests/runtime-quotes/run.sh)"
  bash tests/runtime-quotes/run.sh
  step "Lean-side tests (tests/lean: the JSON decoder, workflow runs and replay)"
  for f in tests/lean/*.lean; do (cd dev && lake env lean "/work/$f"); done
  step "relative links in tracked markdown (tests/links/check.py)"
  python tests/links/check.py
  step "the link checker itself, on synthesized anchors (tests/links/test_check.py)"
  python tests/links/test_check.py
  step "release.yml: workflow_dispatch cannot publish (tests/workflows/check_release_gates.py)"
  python tests/workflows/check_release_gates.py
  step "gen never overwrites a file it did not write; a refusal changes nothing (tests/genout/run.sh)"
  bash tests/genout/run.sh "$S"
  step "bin/bump-version --check (the next patch version: every file that names the version is in PLACES or EXCLUDE)"
  v="$(sed -n 's/^version = "\(.*\)"$/\1/p' lakefile.toml)"
  sh bin/bump-version --check "${v%.*}.$((${v##*.} + 1))" > /dev/null
fi
