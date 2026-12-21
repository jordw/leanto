#!/usr/bin/env bash
# Regression test for the verify.yml site flake ("missing key: 'version'"):
# put dev's lake manifest in the stale state a fresh checkout (or the CI
# lane jobs' artifact-over-checkout) has -- lakefile newer than manifest
# -- and run the site lane's parallel gens (tests/site/parallel-gen.sh).
# With `lake exe` processes this reliably failed: the first lakes rewrite
# the manifest and the rest read it mid-rewrite. The built binary is
# immune. Run by the build lane, which runs alone before the parallel
# lanes: the touch must not happen while sibling lanes have lake
# processes in this workspace. Settles the manifest again at the end (one
# serial lake run rewrites it), so later lanes find it settled.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
out="$(mktemp -d -t leanto-site-stale.XXXXXX)"
trap 'rm -rf "$out"' EXIT
touch "$root/dev/lakefile.toml"
bash "$root/tests/site/parallel-gen.sh" "$out/pagesgen"
for m in Cart Raft Paxos ORSet FeatureFlags Money Validators Semver; do
  [ -s "$out/pagesgen/ts/Examples/$m.ts" ] || { echo "stale-manifest: $m.ts missing or empty" >&2; exit 1; }
done
[ -s "$out/pagesgen/ts/rt.ts" ] || { echo "stale-manifest: rt.ts missing or empty" >&2; exit 1; }
(cd "$root/dev" && lake exe leanto --version > /dev/null)
echo "site parallel gens ok under a stale manifest"
