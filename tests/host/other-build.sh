#!/bin/bash
# The command refuses a project that was built with a leanto of other sources, and says what to run; and so where the project has
# no build of a language (Leanto/Host.lean, sameBuild). The project here is a copy of tests/host with a copy of leanto's build.
# Run inside the dev image after tests/host/run.sh:   bash tests/host/other-build.sh
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
fail() { echo "tests/host/other-build: $*" >&2; exit 1; }
mkdir -p "$tmp/leanto/.lake/build/lib"
cp -r "$root/Leanto" "$root/Leanto.lean" "$root/lakefile.toml" "$tmp/leanto/"
cp -rs "$root/.lake/build/lib/lean" "$tmp/leanto/.lake/build/lib/"      # (links: it is large)
# (no lakefile: this is what is built, and Lake doesn't bring it up to date)
mkdir "$tmp/host"; cp -r "$root/tests/host/.lake" "$root/tests/host/Shop" "$root/tests/host/Shop.lean" "$root/tests/host/lean-toolchain" "$tmp/host/"
sed "s|\"dir\": \"../..\"|\"dir\": \"$tmp/leanto\"|" "$root/tests/host/lake-manifest.json" > "$tmp/host/lake-manifest.json"
run() { (cd / && env -u LEAN_PATH -u LEAN_SYSROOT LEANTO_GEN_CACHE=0 "$root/.lake/build/bin/leanto" --root "$tmp/host" gen Shop --to rb --out "$tmp/out" 2>&1; echo "exit $?") || true; }
has() { case "$out" in *"$1"*) ;; *) fail "not said: $1: $out";; esac; }
lib="$tmp/leanto/.lake/build/lib/lean/Leanto"
other() { rm "$1"; printf '%s' "$2" > "$1"; }

out="$(run)"; has "exit 0"
# another source, or another build of the same source, is no other leanto
echo "-- a remark" >> "$tmp/leanto/Leanto/Core/Core.lean"; out="$(run)"; has "exit 0"
cp "$root/Leanto/Core/Core.lean" "$tmp/leanto/Leanto/Core/Core.lean"; other "$lib/Core/Core.olean.hash" 0123; out="$(run)"; has "exit 0"
# both
echo "-- a change" >> "$tmp/leanto/Leanto/Core/Core.lean"; sed -i 's/^version = .*/version = "0.0.9"/' "$tmp/leanto/lakefile.toml"; rm -rf "$tmp/out"
out="$(run)"; has "exit 1"; has "are of different sources: Leanto.Core.Core."; has "0.0.9"; has "lake build Leanto leanto"
[ ! -e "$tmp/out" ] || fail "something was written"
cp "$root/Leanto/Core/Core.lean" "$tmp/leanto/Leanto/Core/Core.lean"
rm "$lib/Backend/Ruby/RbText.olean"
out="$(run)"; has "exit 1"; has "no build of Leanto.Backend.Ruby.RbText"; has "lake build leanto"
echo "host: a leanto of other sources, and a build without a language, are refused with what to run"
