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

# The Show* modules write the generated samples when they build. Lake
# rebuilds them when what they import changes (the compiler, a sample); its
# trace does not hold the kernel mode, so a --verify run (LEANTO_KERNEL
# unset) rebuilds them to have the kernel check their proofs, and so does
# any run that finds a sample missing. A rebuild first removes what the last
# one wrote (a file, and the folder under .lake/<lang>-new it is in), so
# nothing stale is left for the lanes to test.
samples="$(grep -ho '"\.\./\.lake/[a-z]*-new/[^"]*"' tests/fixtures/small/Show*.lean | tr -d '"' | sed 's#^\.\./##' | sort -u)"
regen=false; [ "${LEANTO_KERNEL:-}" = skip ] || regen=true
for f in $samples; do [ -e "$f" ] || regen=true; done
# a Show module edited since it last built: what it writes may have changed
for m in tests/fixtures/small/Show*.lean; do
  o="dev/.lake/build/lib/lean/${m%.lean}.olean"; [ "$m" -nt "$o" ] && regen=true
done
if $regen; then
  rm -f dev/.lake/build/lib/lean/tests/fixtures/small/Show*.trace dev/.lake/build/lib/lean/tests/fixtures/small/Show*.olean
  for f in $samples; do
    rm -f "$f"; case "$f" in .lake/*-new/*/*) rm -rf "$(echo "$f" | cut -d/ -f1-3)";; esac
  done
fi
step "lake build (leanto, dev/ and the small core's tests)"
# (in one build, so that dev/'s modules do not wait for the leanto binary.
# lake's own exit status decides: grep -v only trims the ✔ lines, and exits 1
# when it prints nothing, which must not count as a failure)
(cd dev && lake build @leanto @leanto-dev 2>&1 | { grep -v '^✔' || true; }; exit "${PIPESTATUS[0]}")
# a host's build shows leanto's warnings, each time
step "leanto builds without warnings"
if lake build 2>&1 | grep -A3 '^warning'; then echo "leanto's own modules have warnings, which a host's build would show" >&2; exit 1; fi
lake build > /dev/null
# Lean's answers for the language lanes (each compares its generated code
# with them), computed once here, and again only when what they read changed:
# the two vector programs and every compiled module (Lake's .olean.hash)
step "Lean's answers (tests/fixtures/small/Vectors.lean, tests/fixtures/small/SampleVectors.lean -> .lake/vectors)"
vk="$( { cat lean-toolchain tests/fixtures/small/Vectors.lean tests/fixtures/small/SampleVectors.lean
  find dev/.lake/build/lib/lean .lake/build/lib/lean -name '*.olean.hash' | LC_ALL=C sort | xargs cat; } | sha256sum)"
if [ "$(cat .lake/vectors/key 2>/dev/null)" != "$vk" ] || [ ! -s .lake/vectors/ops.json ] || [ ! -s .lake/vectors/samples.json ]; then
  rm -rf .lake/vectors; mkdir -p .lake/vectors
  (cd dev && lake env lean --run ../tests/fixtures/small/Vectors.lean) > .lake/vectors/ops.json & ops=$!
  (cd dev && lake env lean --run ../tests/fixtures/small/SampleVectors.lean) > .lake/vectors/samples.json
  wait $ops
  echo "$vk" > .lake/vectors/key
fi

step "the site's and apps/consent's parallel gens under a stale lake manifest (tests/site/stale-manifest.sh, tests/apps/stale-manifest.sh)"
bash tests/site/stale-manifest.sh
bash tests/apps/stale-manifest.sh consent
