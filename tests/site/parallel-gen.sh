#!/usr/bin/env bash
# The site lane's parallel step: Examples/*.lean to TypeScript, one leanto
# process per module (bin/slot bounds how many run at once, by memory),
# collected into <out>/ts. Run by tests/lanes/site.sh inside the dev
# container, after the build lane has built leanto and the examples.
#
# The processes are the built leanto binary, not `lake exe leanto`:
# concurrent lake invocations in one workspace race on lake-manifest.json.
# When the manifest is stale -- its lakefile newer than it, which a fresh
# checkout has (the lakefile is written after it) and the CI lane jobs
# recreate by extracting the build artifact over a fresh checkout -- the
# first lake processes rewrite the manifest, and another reading it
# mid-rewrite dies with "missing key: 'version'". That made this step
# flaky in verify.yml while passing locally, where the build lane has
# already settled the manifest. The binary itself reads the manifest
# tolerantly (Leanto/Host.lean's packageDirs) and shares only the gen
# cache, whose writes are temp-file-plus-rename. The stale-manifest
# state is exercised deterministically by tests/site/stale-manifest.sh
# (run by the build lane, alone, before the parallel lanes start:
# making the manifest stale here would re-expose sibling lanes'
# lake processes to the same rewrite race).
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
bin="$root/.lake/build/bin/leanto"
[ -x "$bin" ] || { echo "site: $bin missing (the build lane builds leanto first)" >&2; exit 1; }
out="${1:?usage: parallel-gen.sh <outdir>}"
mods="Cart Raft Paxos ORSet FeatureFlags Money Validators Semver"
rm -rf "$out"; mkdir -p "$out/parts" "$out/ts/Examples"
for m in $mods; do
  ( "$root/bin/slot" sh -c "cd '$root/dev' && env -u LEAN_PATH -u LEAN_SYSROOT '$bin' gen Examples.$m --to ts --out '$out/parts/$m'" > "$out/parts/$m.log" 2>&1
    echo $? > "$out/parts/$m.exit" ) &
done
wait
for m in $mods; do
  [ -f "$out/parts/$m.exit" ] || { echo "site: leanto gen Examples.$m ended without recording an exit (killed?); log:" >&2; cat "$out/parts/$m.log" >&2; exit 1; }
  if [ "$(cat "$out/parts/$m.exit")" != 0 ]; then echo "site: leanto gen Examples.$m failed:" >&2; tail -n 20 "$out/parts/$m.log" >&2; exit 1; fi
  tail -n 3 "$out/parts/$m.log" | head -n 1
  cp "$out/parts/$m/Examples/$m.ts" "$out/ts/Examples/$m.ts"
  # every module's gen writes the same runtime next to its code
  if [ -f "$out/ts/rt.ts" ]; then cmp -s "$out/parts/$m/rt.ts" "$out/ts/rt.ts" || { echo "site: Examples.$m wrote a different rt.ts" >&2; exit 1; }
  else cp "$out/parts/$m/rt.ts" "$out/ts/rt.ts"; fi
done
rm -rf "$out/parts"
