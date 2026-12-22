# Lane build: runs first, alone; every other lane uses what it leaves.
#   lake build of leanto and of the dev package (dev/: the examples, specs,
#   proofs and the small core's tests, tests/fixtures/small/; building tests.fixtures.small.Show* writes the
#   generated samples the language lanes check). The checks that used to
#   follow are the checks lane (tests/lanes/checks.sh).
. tests/lanes/lib.sh

# The package hosts require (lakefile.toml) is the `Leanto` library and the
# `leanto` command only: everything else is in dev/, so its module names
# (Specs.*, Examples.*) never clash with a host's.
libs="$(sed -n 's/^name = "\(.*\)"$/\1/p' lakefile.toml | LC_ALL=C sort | tr '\n' ' ')"
if [ "$(echo "$libs" | tr ' ' '\n' | grep -v '^$' | grep -cvx 'Leanto\|leanto')" != 0 ]; then
  echo "lakefile.toml declares more than the Leanto library and the leanto command: $libs" >&2; exit 1
fi

# include_str staleness guard: Lake does not rebuild a module when a file
# it embeds changes (moreDeps does not feed module traces in this Lake
# version), nor when the module is touched: it compares contents. Remove what
# was built of each embedding module that is older than an included file, so
# the build below cannot ship stale templates/runtimes, or prove an old rt.ts.
for src in $(grep -rl 'include_str "' Leanto --include='*.lean'); do
  olean=".lake/build/lib/lean/${src%.lean}.olean"
  [ -f "$olean" ] || continue
  for inc in $(grep -o 'include_str "[^"]*"' "$src" | sed 's/include_str "//; s/"$//' | sort -u); do
    dep=$(realpath -m "$(dirname "$src")/$inc")
    rel=${dep#/work/}
    if [ "$rel" -nt "$olean" ]; then rm -f "${olean%.olean}".*; break; fi
  done
done

step "the runtime functions that the proofs quote"
"$(command -v python3 || command -v python)" tests/fixtures/small/quotes.py

step "lake build (leanto, then dev/ and the small core's tests)"
lake build 2>&1 | grep -v '^✔' || true
lake build > /dev/null
# The Show* modules write the generated samples when they build. Lake
# rebuilds them when what they import changes (the compiler, a sample); its
# trace does not hold the kernel mode, so a --verify run (LEANTO_KERNEL
# unset) rebuilds them to have the kernel check their proofs, and so does
# any run that finds a sample missing. A rebuild first removes what the last
# one wrote (a file, and the folder under .lake/<lang>-new it is in), so
# nothing stale is left for the lanes to test.
samples="$(grep -ho '"\.\./\.lake/[a-z]*-new/[^"]*"' tests/fixtures/small/Show*.lean | tr -d '"' | sed 's#^\.\./##' | sort -u)"
# (In CI each lane's job starts from the build job's output, and says so with
# --no-build-checks: samples that the kernel has checked are kept, if they and
# everything they were built from are what they were then: checked_key.)
checked_key() {
  { cat lean-toolchain tests/fixtures/small/Show*.lean
    find dev/.lake/build/lib/lean .lake/build/lib/lean -name '*.olean.hash' | LC_ALL=C sort | xargs cat
    for f in $samples; do cat "$f" || echo "missing $f"; done; } 2>&1 | sha256sum
}
checked=dev/.lake/samples-checked
again=true; [ "${LEANTO_BUILD_CHECKS:-1}" = 0 ] && again=false
regen=false
if [ "${LEANTO_KERNEL:-}" != skip ]; then
  regen=true
  if ! $again; then
    if [ "$(cat "$checked" 2>/dev/null)" = "$(checked_key)" ]; then regen=false; step "the samples are the ones the kernel has checked: not proved again"
    else step "the samples are not known to be checked: proving them"; fi
  fi
fi
for f in $samples; do [ -e "$f" ] || regen=true; done
# a Show module edited since it last built: what it writes may have changed
for m in tests/fixtures/small/Show*.lean; do
  o="dev/.lake/build/lib/lean/${m%.lean}.olean"; [ "$m" -nt "$o" ] && $again && regen=true
done
if $regen; then
  rm -f dev/.lake/build/lib/lean/tests/fixtures/small/Show*.trace dev/.lake/build/lib/lean/tests/fixtures/small/Show*.olean
  for f in $samples; do
    rm -f "$f"; case "$f" in .lake/*-new/*/*) rm -rf "$(echo "$f" | cut -d/ -f1-3)";; esac
  done
fi
# lake's own exit status decides: grep -v only trims the ✔ lines (and
# exits 1 when it prints nothing, which must not count as a failure)
(cd dev && lake build 2>&1 | { grep -v '^✔' || true; }; exit "${PIPESTATUS[0]}")
(cd dev && lake build SmallFixtures > /dev/null)
if [ "${LEANTO_KERNEL:-}" != skip ] && $regen; then checked_key > "$checked"; fi
# Lean's answers for the language lanes (each compares its generated code
# with them), computed once here, and again only when what they read changed:
# the two vector programs and every compiled module (Lake's .olean.hash)
step "Lean's answers (tests/fixtures/small/Vectors.lean, tests/fixtures/small/SampleVectors.lean -> .lake/vectors)"
vk="$( { cat lean-toolchain tests/fixtures/small/Vectors.lean tests/fixtures/small/SampleVectors.lean
  find dev/.lake/build/lib/lean .lake/build/lib/lean -name '*.olean.hash' | LC_ALL=C sort | xargs cat; } | sha256sum)"
if [ "$(cat .lake/vectors/key 2>/dev/null)" != "$vk" ] || [ ! -s .lake/vectors/ops.json ] || [ ! -s .lake/vectors/samples.json ]; then
  rm -rf .lake/vectors; mkdir -p .lake/vectors
  (cd dev && lake env lean --run ../tests/fixtures/small/Vectors.lean) > .lake/vectors/ops.json
  (cd dev && lake env lean --run ../tests/fixtures/small/SampleVectors.lean) > .lake/vectors/samples.json
  echo "$vk" > .lake/vectors/key
fi

$again || { step "the stale manifest tests ran in the build job"; exit 0; }

step "site parallel gens under a stale lake manifest (tests/site/stale-manifest.sh)"
bash tests/site/stale-manifest.sh

step "apps parallel gens under stale lake manifests (tests/apps/stale-manifest.sh)"
bash tests/apps/stale-manifest.sh
