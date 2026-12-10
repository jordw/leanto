#!/bin/sh
# The networked half of tests/runtimes/run.sh, run by bin/test in the dev
# container just before it (run.sh itself has no network). Everything run.sh
# installs comes from the local git repository or from the image, except the
# crates.io crates leanto-runtime depends on: these are fetched here into Cargo's
# registry (the leanto-cargo-registry volume, /opt/cargo/registry), at the
# versions and checksums of tests/runtimes/rs/Cargo.lock.in, so the offline
# cargo build finds them on a clean machine (CI) as on one that built before.
#   Go: the runtime module from the local repository (GOPROXY=direct, git);
#     generated code needs nothing else; GOCACHE has std, from the image
#   Python: setuptools (the build backend) from the image, pip --no-index
#     --no-build-isolation; pyright from the image
#   Ruby: Bundler with only a git source (no gem server); the gemspec has no
#     dependencies
#   Java: javac and jar from the image (no Maven)
# Usage: fetch.sh <scratch dir>
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
d="$(mkdir -p "$1/runtimes-fetch" && cd "$1/runtimes-fetch" && pwd)"
rm -rf "$d"/*

# A crate with exactly the registry packages of Cargo.lock.in: its lock is
# Cargo.lock.in's registry entries (name, version, checksum) and fetching it
# --locked downloads those and nothing else.
mkdir -p "$d/src"
: > "$d/src/lib.rs"
{
  printf '[package]\nname = "runtimes-fetch"\nversion = "0.0.0"\nedition = "2024"\npublish = false\n\n[dependencies]\n'
  awk '/^\[\[package\]\]/ { n = ""; v = "" } /^name = / { n = $3 } /^version = / { v = $3 }
       /^source = "registry\+/ { gsub(/"/, "", n); print n " = \"=" substr(v, 2, length(v) - 2) "\"" }' \
    "$here/rs/Cargo.lock.in"
} > "$d/Cargo.toml"
cd "$d"
cargo generate-lockfile -q
# the resolved lock must be Cargo.lock.in's registry entries exactly
entries() {
  awk '/^\[\[package\]\]/ { if (s ~ /registry/) print n, v, c; n = v = s = c = "" }
       /^name = / { n = $3 } /^version = / { v = $3 } /^source = / { s = $3 } /^checksum = / { c = $3 }
       END { if (s ~ /registry/) print n, v, c }' "$1" | sort
}
entries "$here/rs/Cargo.lock.in" > want.txt
entries Cargo.lock > got.txt
if ! diff -u want.txt got.txt; then
  echo "runtimes: Cargo.lock.in's crates are not what crates.io resolves for them (above)"; exit 1
fi
cargo fetch -q --locked
echo "runtimes: fetched $(wc -l < want.txt) crates for leanto-runtime into Cargo's registry"
