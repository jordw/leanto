# Lane site: the demo site (demo/, GitHub Pages). The pages run the TypeScript
# that `leanto gen --to ts` writes from Examples/*.lean and apps/billing, which
# is not committed: this generates it into .lake/pagesgen, builds the site and
# checks that every page's script compiles against it (demo/check, tsc), that
# every built page's scripts parse, and that README.md's Cart example is what
# leanto writes. slow.yml uploads .lake/pagesgen as the `gen` artifact that
# pages.yml builds the site from; per-push test.yml builds nothing.
. tests/lanes/lib.sh
out=/work/.lake/pagesgen
mods="Cart Raft Paxos ORSet FeatureFlags Money Validators Semver"
rm -rf "$out"; mkdir -p "$out/parts" "$out/ts/Examples"

step "Examples/*.lean to TypeScript (leanto gen --to ts), one process per module, as memory allows (bin/slot)"
for m in $mods; do
  ( bin/slot sh -c "cd /work/dev && lake exe leanto gen Examples.$m --to ts --out $out/parts/$m" > "$out/parts/$m.log" 2>&1
    echo $? > "$out/parts/$m.exit" ) &
done
wait
for m in $mods; do
  if [ "$(cat "$out/parts/$m.exit")" != 0 ]; then echo "site: leanto gen Examples.$m failed:" >&2; tail -n 20 "$out/parts/$m.log" >&2; exit 1; fi
  tail -n 3 "$out/parts/$m.log" | head -n 1
  cp "$out/parts/$m/Examples/$m.ts" "$out/ts/Examples/$m.ts"
  # every module's gen writes the same runtime next to its code
  if [ -f "$out/ts/rt.ts" ]; then cmp -s "$out/parts/$m/rt.ts" "$out/ts/rt.ts" || { echo "site: Examples.$m wrote a different rt.ts" >&2; exit 1; }
  else cp "$out/parts/$m/rt.ts" "$out/ts/rt.ts"; fi
done
rm -rf "$out/parts"

step "apps/billing (module Billing) to TypeScript"
# the apps lane builds and regenerates in this Lake workspace: take turns
flock /work/.lake/billing.lock sh -c "cd /work/apps/billing && lake build -q Billing && lake exe leanto gen Billing --to ts --out $out/billing/ts"

step "demo/check: the site builds, every page's script type-checks and parses, README's example is leanto's output"
TSC=tsc demo/check "$S/site"
