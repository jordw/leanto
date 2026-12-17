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
    npx --yes --package "$tgz" leanto init --leanto-path "$root" < /dev/null) > "$t/refuse.out" 2>&1; then
  fail "the launcher ran without consent or an installation"
fi
grep -q 'LEANTO_BOOTSTRAP_YES=1' "$t/refuse.out" || { cat "$t/refuse.out"; fail "the refusal names no retry command"; }
[ ! -e "$t/refuse-elan/bin/lake" ] || fail "the refused run installed elan"
[ ! -e "$h/logic" ] || fail "the refused run seeded logic/ anyway"

echo "== npm: a bad checksum is refused before anything runs"
if (cd "$h" && env HOME="$t/home" ELAN_HOME="$t/bad-elan" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 \
    LEANTO_ELAN_TARBALL="$t/elan.tar.gz" LEANTO_ELAN_SUM=0000000000000000000000000000000000000000000000000000000000000000 \
    NPM_CONFIG_CACHE="$t/home/.npm" npm_config_audit=false \
    npx --yes --package "$tgz" leanto init --leanto-path "$root" < /dev/null) > "$t/bad.out" 2>&1; then
  fail "the launcher accepted a bad-checksum elan tarball"
fi
grep -q 'checksum' "$t/bad.out" || { cat "$t/bad.out"; fail "bad checksum not reported"; }
[ ! -e "$h/logic" ] || fail "the bad-checksum run seeded logic/ anyway"

echo "== npm: npx leanto init from the packed tarball (spaced path, no lake on PATH)"
(cd "$h" && env -u CI HOME="$t/home" ELAN_HOME="$t/npx-elan" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 \
  LEANTO_ELAN_TARBALL="$t/elan.tar.gz" LEANTO_ELAN_SUM="$elan_sum" \
  NPM_CONFIG_CACHE="$t/home/.npm" npm_config_audit=false \
  npx --yes --package "$tgz" leanto init --leanto-path "$root" < /dev/null) > "$t/init.out" 2>&1 \
  || { cat "$t/init.out"; fail "npx leanto init (local tarball)"; }
grep -q 'logic:gen' "$h/package.json" || { cat "$h/package.json"; fail "init through the launcher wrote no logic:gen script"; }
[ -x "$h/logic/bootstrap.sh" ] || fail "init through the launcher wrote no bootstrap.sh"
grep -q 'discountNeverRaises' "$h/src/logic/Logic.ts" 2>/dev/null || fail "no generated TypeScript (or no approved spec in it)"
[ "$(sed -n '1p' "$h/logic/lean-toolchain")" = "$pin" ] || fail "the seeded lean-toolchain is not the pin"

echo "== npm: the host's own commands work afterwards with that ELAN_HOME"
(cd "$h" && env HOME="$t/home" ELAN_HOME="$t/npx-elan" PATH="$nopath" npm run logic:check) > "$t/check.out" 2>&1 \
  || { cat "$t/check.out"; fail "npm run logic:check after launcher init"; }

echo "npm: packed launcher init in an empty spaced host, consent refusal, bad checksum ok"
