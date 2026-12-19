#!/bin/sh
# The thin npm launcher (npm/leanto/bin/leanto.js), packed and run from a
# local tarball in an empty TypeScript host: `npx leanto init` provisions
# elan/Lean (here: a local fake elan tarball wrapping the dev image's
# real elan -- no registry, no live download), seeds logic/, and runs the
# checkout's leanto init; the host's own npm scripts then work in a fresh
# ELAN_HOME. Also: consent refusal, bad checksum, and the pinned-elan
# constants agreeing with docker/install-elan.sh, init.sh and the host
# bootstrap. Run in the dev image: bin/dev sh tests/init/npm.sh [<dir>].
set -eu
root=$(pwd)
t="${1:-${TMPDIR:-/tmp}/leanto-init-npm-test}"
rm -rf "$t" && mkdir -p "$t/home"
fail() { echo "tests/init/npm: $*" >&2; exit 1; }
[ -x "$root/.lake/build/bin/leanto" ] || fail "leanto was not built"
real_bin=$(dirname "$(command -v lake)")
nopath=$(printf '%s' "$PATH" | tr ':' '\n' | grep -v "^$real_bin\$" | paste -sd: -)
pin=$(sed -n '1p' lean-toolchain)

echo "== npm: pinned constants agree, and the launcher pins this repo's toolchain"
grep -o '[0-9a-f]\{64\}' docker/install-elan.sh | sort > "$t/docker.sums"
for f in init.sh templates/bootstrap.sh npm/leanto/bin/leanto.js; do
  grep -o '[0-9a-f]\{64\}' "$f" | sort > "$t/$(basename "$f").sums" || fail "no sums in $f"
done
for f in init.sh.sums bootstrap.sh.sums leanto.js.sums; do
  cmp "$t/docker.sums" "$t/$f" || fail "$f's elan checksums differ from docker/install-elan.sh"
done
grep -q "TOOLCHAIN = '$pin'" npm/leanto/bin/leanto.js || fail "the launcher's toolchain is not this repo's lean-toolchain ($pin)"
node --check npm/leanto/bin/leanto.js || fail "leanto.js does not parse"

echo "== npm: pack the launcher and run it from the tarball in an empty host"
mkdir -p "$t/pack"
(cd "$root/npm/leanto" && npm pack --pack-destination "$t/pack" --ignore-scripts >/dev/null 2>&1) \
  || { (cd "$root/npm/leanto" && npm pack --pack-destination "$t/pack"); fail "npm pack"; }
tgz=$(ls "$t"/pack/leanto-*.tgz) || fail "no tarball packed"
[ -n "$tgz" ] || fail "no tarball packed"

# a local fake elan tarball: its installer installs wrappers to the real elan
mkdir -p "$t/elan-src"
cat > "$t/elan-src/elan-init" <<EOF
#!/bin/sh
set -eu
sleep "\${FAKE_ELAN_SLEEP:-0}"
mkdir -p "\$ELAN_HOME/bin"
for x in lake elan lean; do
  printf '#!/bin/sh\\nELAN_HOME=%s exec %s/%s "\$@"\\n' "$real_bin/.." "$real_bin" "\$x" > "\$ELAN_HOME/bin/\$x"
  chmod +x "\$ELAN_HOME/bin/\$x"
done
EOF
chmod +x "$t/elan-src/elan-init"
tar -czf "$t/elan.tar.gz" -C "$t/elan-src" elan-init
elan_sum=$(shasum -a 256 "$t/elan.tar.gz" | cut -d' ' -f1)

h="$t/with space/app"; mkdir -p "$h"
printf '{"name": "shop", "private": true}\n' > "$h/package.json"
echo "== npm: without consent it refuses promptly and downloads nothing"
if (cd "$h" && env -u CI -u LEANTO_BOOTSTRAP_YES HOME="$t/home" ELAN_HOME="$t/refuse-elan" PATH="$nopath" \
    NPM_CONFIG_CACHE="$t/home/.npm" npm_config_audit=false \
    npx --yes --package "$tgz" leanto init --build --leanto-path "$root" < /dev/null) > "$t/refuse.out" 2>&1; then
  fail "the launcher ran without consent or an installation"
fi
grep -q 'LEANTO_BOOTSTRAP_YES=1' "$t/refuse.out" || { cat "$t/refuse.out"; fail "the refusal names no retry command"; }
[ ! -e "$t/refuse-elan/bin/lake" ] || fail "the refused run installed elan"
[ ! -e "$h/logic" ] || fail "the refused run seeded logic/ anyway"

echo "== npm: a bad checksum is refused before anything runs"
if (cd "$h" && env HOME="$t/home" ELAN_HOME="$t/bad-elan" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 \
    LEANTO_ELAN_TARBALL="$t/elan.tar.gz" LEANTO_ELAN_SUM=0000000000000000000000000000000000000000000000000000000000000000 \
    NPM_CONFIG_CACHE="$t/home/.npm" npm_config_audit=false \
    npx --yes --package "$tgz" leanto init --build --leanto-path "$root" < /dev/null) > "$t/bad.out" 2>&1; then
  fail "the launcher accepted a bad-checksum elan tarball"
fi
grep -q 'checksum' "$t/bad.out" || { cat "$t/bad.out"; fail "bad checksum not reported"; }
[ ! -e "$h/logic" ] || fail "the bad-checksum run seeded logic/ anyway"

echo "== npm: npx leanto init from the packed tarball (spaced path, no lake on PATH)"
(cd "$h" && env -u CI HOME="$t/home" ELAN_HOME="$t/npx-elan" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 \
  LEANTO_ELAN_TARBALL="$t/elan.tar.gz" LEANTO_ELAN_SUM="$elan_sum" \
  NPM_CONFIG_CACHE="$t/home/.npm" npm_config_audit=false \
  npx --yes --package "$tgz" leanto init --build --leanto-path "$root" < /dev/null) > "$t/init.out" 2>&1 \
  || { cat "$t/init.out"; fail "npx leanto init (local tarball)"; }
grep -q 'logic:gen' "$h/package.json" || { cat "$h/package.json"; fail "init through the launcher wrote no logic:gen script"; }
[ -x "$h/logic/bootstrap.sh" ] || fail "init through the launcher wrote no bootstrap.sh"
grep -q 'discountNeverRaises' "$h/src/logic/Logic/Api.ts" 2>/dev/null || fail "no generated TypeScript (or no approved spec in it)"
[ "$(sed -n '1p' "$h/logic/lean-toolchain")" = "$pin" ] || fail "the seeded lean-toolchain is not the pin"

echo "== npm: the host's own commands work afterwards with that ELAN_HOME"
(cd "$h" && env HOME="$t/home" ELAN_HOME="$t/npx-elan" PATH="$nopath" npm run logic:check) > "$t/check.out" 2>&1 \
  || { cat "$t/check.out"; fail "npm run logic:check after launcher init"; }

echo "== npm: --help installs nothing and asks nothing"
if (cd "$h" && env -u CI -u LEANTO_BOOTSTRAP_YES HOME="$t/home" ELAN_HOME="$t/help-elan" PATH="$nopath" \
    NPM_CONFIG_CACHE="$t/home/.npm" npm_config_audit=false \
    npx --yes --package "$tgz" leanto init --help < /dev/null) > "$t/help.out" 2>&1; then :; else
  cat "$t/help.out"; fail "npx leanto init --help failed"
fi
grep -q 'usage: npx leanto init' "$t/help.out" || { cat "$t/help.out"; fail "--help output is not the launcher usage"; }
[ ! -e "$t/help-elan" ] || fail "--help created an elan home"

echo "== npm: --dir outside the host is refused before anything is written"
if (cd "$h" && env HOME="$t/home" ELAN_HOME="$t/npx-elan" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 \
    NPM_CONFIG_CACHE="$t/home/.npm" npm_config_audit=false \
    npx --yes --package "$tgz" leanto init --build --leanto-path "$root" --dir ../escape < /dev/null) > "$t/dir.out" 2>&1; then
  fail "the launcher accepted --dir ../escape"
fi
grep -qF -- '--dir ../escape: give a directory inside the host project' "$t/dir.out" || { cat "$t/dir.out"; fail "outside-dir refusal not explained"; }
[ ! -e "$t/with space/escape" ] || fail "the launcher wrote outside the host project"

echo "== npm: presence is checked without invoking lake (no pre-consent download)"
mkdir -p "$t/stub-elan/bin"
printf '#!/bin/sh\necho "leanprover/lean4:v0.0.0"\n' > "$t/stub-elan/bin/elan"
printf '#!/bin/sh\necho invoked >> %s/lake-invoked.log\n' "$t" > "$t/stub-elan/bin/lake"
chmod +x "$t/stub-elan/bin/elan" "$t/stub-elan/bin/lake"
if (cd "$h" && env -u CI -u LEANTO_BOOTSTRAP_YES HOME="$t/home" ELAN_HOME="$t/stub-elan" PATH="$nopath" \
    NPM_CONFIG_CACHE="$t/home/.npm" npm_config_audit=false \
    npx --yes --package "$tgz" leanto init --build --leanto-path "$root" < /dev/null) > "$t/nolake.out" 2>&1; then
  fail "the launcher ran without consent (stub elan)"
fi
[ ! -e "$t/lake-invoked.log" ] || fail "lake was invoked before consent (it would download the toolchain)"

echo "== npm: a failed download cleans up its temp directory"
mkdir -p "$t/tmpdl"
before=$(ls "$t/tmpdl" | grep -c '^leanto-elan-' || true)
if (cd "$h" && env HOME="$t/home" ELAN_HOME="$t/fail-elan" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 TMPDIR="$t/tmpdl" \
    LEANTO_ELAN_TARBALL=/nonexistent/elan.tar.gz LEANTO_ELAN_SUM="$elan_sum" \
    NPM_CONFIG_CACHE="$t/home/.npm" npm_config_audit=false \
    npx --yes --package "$tgz" leanto init --build --leanto-path "$root" < /dev/null) > "$t/fail.out" 2>&1; then
  fail "the launcher accepted a missing elan tarball"
fi
after=$(ls "$t/tmpdl" | grep -c '^leanto-elan-' || true)
[ "$before" = "$after" ] || { ls "$t/tmpdl"; fail "the failed download left its temp directory behind"; }

echo "== npm: two concurrent first runs share one installation (lock held across the download)"
for i in 1 2; do mkdir -p "$t/race$i"; printf '{"name": "r%s", "private": true}\n' "$i" > "$t/race$i/package.json"; done
(cd "$t/race1" && env HOME="$t/home" ELAN_HOME="$t/race-elan" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 FAKE_ELAN_SLEEP=3 TMPDIR="$t/tmpdl" \
  LEANTO_ELAN_TARBALL="$t/elan.tar.gz" LEANTO_ELAN_SUM="$elan_sum" NPM_CONFIG_CACHE="$t/race-cache1" npm_config_audit=false \
  npx --yes --package "$tgz" leanto init --build --leanto-path "$root" < /dev/null) > "$t/race1.out" 2>&1 & r1=$!
(cd "$t/race2" && env HOME="$t/home" ELAN_HOME="$t/race-elan" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 FAKE_ELAN_SLEEP=3 TMPDIR="$t/tmpdl" \
  LEANTO_ELAN_TARBALL="$t/elan.tar.gz" LEANTO_ELAN_SUM="$elan_sum" NPM_CONFIG_CACHE="$t/race-cache2" npm_config_audit=false \
  npx --yes --package "$tgz" leanto init --build --leanto-path "$root" < /dev/null) > "$t/race2.out" 2>&1 & r2=$!
wait $r1 || { cat "$t/race1.out"; fail "concurrent launcher 1"; }
wait $r2 || { cat "$t/race2.out"; fail "concurrent launcher 2"; }
[ ! -e "$t/race-elan/.leanto-bootstrap.lock" ] || fail "the launcher lock was left behind"
[ -x "$t/race1/logic/bootstrap.sh" ] && [ -x "$t/race2/logic/bootstrap.sh" ] || fail "a concurrent run did not finish init"

echo "npm: packed launcher init in an empty spaced host, consent refusal, bad checksum ok"
