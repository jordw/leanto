#!/bin/sh
# The managed Lean setup (templates/bootstrap.sh, written into a host as
# <dir>/bootstrap.sh): a fresh host checks/generates/evals with no Lean
# on PATH and no manual setup; a warm cache needs no network or consent.
# Run inside the dev image: bin/dev sh tests/init/bootstrap.sh [<dir>].
# No live registry is touched: the "elan installation" is a local
# tarball whose elan-init installs wrappers around the container's real
# elan, and the warm/conflicting cases use stub lake/elan binaries.
set -eu
root=$(pwd)
leanto="$root/.lake/build/bin/leanto"
t="${1:-${TMPDIR:-/tmp}/leanto-init-bootstrap-test}"
rm -rf "$t" && mkdir -p "$t/home"
fail() { echo "tests/init/bootstrap: $*" >&2; exit 1; }
[ -x "$leanto" ] || fail "leanto was not built"
real_lake=$(command -v lake) || fail "no real lake in the dev image to wrap"
real_bin=$(dirname "$real_lake")
real_home=$(dirname "$real_bin")
pin=$(sed -n '1p' lean-toolchain)
echo "# my profile" > "$t/home/.profile"
profile_sum=$(cksum < "$t/home/.profile")
# the pinned elan release and its three checksums agree everywhere they
# are written (the dev image, init.sh, the host bootstrap)
for f in docker/install-elan.sh init.sh templates/bootstrap.sh; do
  grep -o 'sum=[0-9a-f]\{64\}' "$f" | sort > "$t/$(basename "$f").sums"
done
cmp "$t/install-elan.sh.sums" "$t/init.sh.sums" || fail "init.sh's elan sums differ from docker/install-elan.sh"
cmp "$t/install-elan.sh.sums" "$t/bootstrap.sh.sums" || fail "bootstrap.sh's elan sums differ from docker/install-elan.sh"
grep -q '^ELAN_VERSION=v' docker/install-elan.sh init.sh templates/bootstrap.sh || fail "an elan version pin is missing"
v1=$(sed -n 's/^ELAN_VERSION=//p' docker/install-elan.sh); v2=$(sed -n 's/^ELAN_VERSION=//p' init.sh); v3=$(sed -n 's/^ELAN_VERSION=//p' templates/bootstrap.sh)
v4=$(sed -n "s/.*const ELAN_VERSION = '//p" npm/leanto/bin/leanto.js | tr -d "'" | tr -d ';')
[ "$v1" = "$v2" ] && [ "$v1" = "$v3" ] && [ "$v1" = "$v4" ] || fail "elan versions disagree: $v1 $v2 $v3 $v4"

# a fake-but-compatible elan home: wrappers delegating to the real elan,
# so the pinned toolchain is "already installed" without downloading it
make_warm() { # make_warm <elan_home>
  mkdir -p "$1/bin"
  for x in lake elan lean; do
    printf '#!/bin/sh\nELAN_HOME=%s exec %s/%s "$@"\n' "$real_home" "$real_bin" "$x" > "$1/bin/$x"
    chmod +x "$1/bin/$x"
  done
}
# a local elan tarball (pinned-format) whose installer makes the wrappers
make_tarball() { # make_tarball <out.tar.gz>
  d="$t/elan-src"; rm -rf "$d"; mkdir -p "$d"
  cat > "$d/elan-init" <<EOF
#!/bin/sh
set -eu
sleep "\${FAKE_ELAN_SLEEP:-0}"
mkdir -p "\$ELAN_HOME/bin"
for x in lake elan lean; do
  printf '#!/bin/sh\\nELAN_HOME=%s exec %s/%s "\$@"\\n' "$real_home" "$real_bin" "\$x" > "\$ELAN_HOME/bin/\$x"
  chmod +x "\$ELAN_HOME/bin/\$x"
done
EOF
  chmod +x "$d/elan-init"
  tar -czf "$1" -C "$d" elan-init
}
nopath=$(printf '%s' "$PATH" | tr ':' '\n' | grep -v "^$real_bin\$" | paste -sd: -)

echo "== bootstrap: a fresh host in a path with spaces, a wrong lake first on PATH"
make_warm "$t/warm elan"
mkdir -p "$t/wrongbin"
cat > "$t/wrongbin/lake" <<'EOF'
#!/bin/sh
echo "Lake version 0.0 (Lean version 0.0.0)"
EOF
chmod +x "$t/wrongbin/lake"
h="$t/with space/app"; mkdir -p "$h"
printf 'source "https://rubygems.org"\n' > "$h/Gemfile"
(cd "$h" && env -u CI -u LEANTO_BOOTSTRAP_YES HOME="$t/home" ELAN_HOME="$t/warm elan" \
  PATH="$t/wrongbin:$nopath" "$leanto" init --build --leanto-path "$root") > "$t/init.out" 2>&1 \
  || { cat "$t/init.out"; fail "init with a conflicting lake on PATH (spaced path)"; }
[ -x "$h/logic/bootstrap.sh" ] || fail "init did not write logic/bootstrap.sh"
grep -q 'specs: none\|discountNeverRaises' "$h/lib/logic/logic/api.rb" || fail "init did not generate through the bootstrap"
toolchain_sum=$(cksum < "$h/logic/lean-toolchain")

echo "== bootstrap: a fresh clone (no .lake) checks first, offline; gen/gen-dev/eval too"
clone="$t/clone"; mkdir -p "$clone"
(cd "$h" && find . -path './logic/.lake' -prune -o -type f -print | while IFS= read -r f; do
  mkdir -p "$clone/$(dirname "$f")"; cp "$f" "$clone/$f"
done)
[ ! -e "$clone/logic/.lake" ] || fail "the clone copy kept .lake (test bug)"
mkdir -p "$t/nocurl"
printf '#!/bin/sh\necho called >> %s/curl.log\nexit 99\n' "$t" > "$t/nocurl/curl"
chmod +x "$t/nocurl/curl"
(cd "$clone" && env -u CI -u LEANTO_BOOTSTRAP_YES HOME="$t/home" ELAN_HOME="$t/warm elan" \
  PATH="$t/wrongbin:$t/nocurl:$nopath" bin/logic check) > "$t/clone-check.out" 2>&1 \
  || { cat "$t/clone-check.out"; fail "first command in a fresh clone (check)"; }
[ ! -e "$t/curl.log" ] || fail "the warm clone downloaded something (curl was called)"
(cd "$clone" && env HOME="$t/home" ELAN_HOME="$t/warm elan" PATH="$t/nocurl:$nopath" bin/logic gen) >/dev/null 2>&1 \
  || fail "gen in the clone"
(cd "$clone" && env HOME="$t/home" ELAN_HOME="$t/warm elan" PATH="$t/nocurl:$nopath" bin/logic gen-dev) >/dev/null 2>&1 \
  || fail "gen-dev in the clone"
rm "$clone/lib/logic/logic/api.rb"
(cd "$clone" && env HOME="$t/home" ELAN_HOME="$t/warm elan" PATH="$t/nocurl:$nopath" bin/logic) > "$t/clone-bare.out" 2>&1 \
  || { cat "$t/clone-bare.out"; fail "bare bin/logic in the clone (the documented default is gen)"; }
[ -f "$clone/lib/logic/logic/api.rb" ] || fail "bare bin/logic did not regenerate (it exited without doing anything)"
evalout=$(cd "$clone" && env HOME="$t/home" ELAN_HOME="$t/warm elan" PATH="$t/nocurl:$nopath" bin/logic eval 'discounted 849 15' 2>/dev/null) \
  || fail "eval in the clone"
[ "$evalout" = '"722"' ] || fail "eval stdout is '$evalout', expected clean JSON \"722\""

echo "== bootstrap: no consent, no download (noninteractive refusal with retry command)"
mini="$t/mini"; mkdir -p "$mini"
cp "$h/logic/bootstrap.sh" "$h/logic/lean-toolchain" "$mini/"
if env -u CI -u LEANTO_BOOTSTRAP_YES HOME="$t/home" ELAN_HOME="$t/nope-elan" PATH="$nopath" \
    LEANTO_HOST_COMMAND='bin/logic check' sh "$mini/bootstrap.sh" lake --version < /dev/null > "$t/refuse.out" 2>&1; then
  fail "bootstrap ran without consent or an installation"
fi
grep -q 'LEANTO_BOOTSTRAP_YES=1 bin/logic check' "$t/refuse.out" || { cat "$t/refuse.out"; fail "refusal names no retry command"; }
[ ! -e "$t/nope-elan/bin/lake" ] || fail "the refused run installed elan anyway"

echo "== bootstrap: a bad-checksum local tarball is refused; the good one installs"
make_tarball "$t/elan.tar.gz"
good_sum=$(shasum -a 256 "$t/elan.tar.gz" | cut -d' ' -f1)
if env HOME="$t/home" ELAN_HOME="$t/bad-elan" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 \
    LEANTO_ELAN_TARBALL="$t/elan.tar.gz" LEANTO_ELAN_SUM=0000000000000000000000000000000000000000000000000000000000000000 \
    sh "$mini/bootstrap.sh" lake --version < /dev/null > "$t/bad.out" 2>&1; then
  fail "bootstrap accepted a bad-checksum elan tarball"
fi
grep -q 'checksum' "$t/bad.out" || { cat "$t/bad.out"; fail "bad checksum not reported"; }
[ ! -e "$t/bad-elan/bin/lake" ] || fail "the bad tarball's installer ran"
env HOME="$t/home" ELAN_HOME="$t/good-elan" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 \
  LEANTO_ELAN_TARBALL="$t/elan.tar.gz" LEANTO_ELAN_SUM="$good_sum" \
  sh "$mini/bootstrap.sh" lake --version < /dev/null > "$t/good.out" 2>&1 \
  || { cat "$t/good.out"; fail "bootstrap did not install from the verified local tarball"; }
grep -Fq "${pin##*v}" "$t/good.out" || { cat "$t/good.out"; fail "installed lake is not the pinned toolchain"; }

echo "== bootstrap: two concurrent first runs install once, both succeed"
rm -rf "$t/race-elan"
env HOME="$t/home" ELAN_HOME="$t/race-elan" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 FAKE_ELAN_SLEEP=3 \
  LEANTO_ELAN_TARBALL="$t/elan.tar.gz" LEANTO_ELAN_SUM="$good_sum" \
  sh "$mini/bootstrap.sh" lake --version < /dev/null > "$t/race1.out" 2>&1 & p1=$!
env HOME="$t/home" ELAN_HOME="$t/race-elan" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 FAKE_ELAN_SLEEP=3 \
  LEANTO_ELAN_TARBALL="$t/elan.tar.gz" LEANTO_ELAN_SUM="$good_sum" \
  sh "$mini/bootstrap.sh" lake --version < /dev/null > "$t/race2.out" 2>&1 & p2=$!
wait $p1 || { cat "$t/race1.out"; fail "concurrent bootstrap 1"; }
wait $p2 || { cat "$t/race2.out"; fail "concurrent bootstrap 2"; }
[ ! -e "$t/race-elan/.leanto-bootstrap.lock" ] || fail "the bootstrap lock was left behind"

echo "== bootstrap: an incompatible 'installed' toolchain is refused by name"
mkdir -p "$t/stub-elan/bin"
printf '#!/bin/sh\necho "%s"\n' "$pin" > "$t/stub-elan/bin/elan"; chmod +x "$t/stub-elan/bin/elan"
printf '#!/bin/sh\necho "Lake version 0.0 (Lean version 0.0.0)"\n' > "$t/stub-elan/bin/lake"; chmod +x "$t/stub-elan/bin/lake"
if env HOME="$t/home" ELAN_HOME="$t/stub-elan" PATH="$nopath" LEANTO_HOST_COMMAND='bin/logic check' \
    sh "$mini/bootstrap.sh" lake build < /dev/null > "$t/stub.out" 2>&1; then
  fail "bootstrap accepted the wrong Lean version"
fi
grep -q 'expected Lean' "$t/stub.out" || { cat "$t/stub.out"; fail "version mismatch not explained"; }
grep -q 'bin/logic check' "$t/stub.out" || fail "version mismatch does not name the host command"

echo "== bootstrap: pins and profiles untouched throughout"
[ "$profile_sum" = "$(cksum < "$t/home/.profile")" ] || fail "~/.profile changed"
[ "$toolchain_sum" = "$(cksum < "$h/logic/lean-toolchain")" ] || fail "lean-toolchain changed"

echo "bootstrap: fresh spaced host (conflicting PATH), clone check/gen/gen-dev/eval offline, consent refusal, bad/good checksum, concurrent install, incompatible pin ok"
