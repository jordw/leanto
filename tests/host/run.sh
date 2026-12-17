#!/bin/sh
# End-to-end test of leanto as a Lake dependency (run inside the dev image,
# from the repo root: bin/dev sh tests/host/run.sh [--gen]). tests/host is a
# host Lean project requiring leanto by path; this does what a host repo's
# CI does: build, generate TypeScript and Ruby (gen/, not committed), then
# run the generated code. --gen stops after generating.
set -eu
cd "$(dirname "$0")"
lake build -q
out=.lake/regen
rm -rf "$out" gen
lake exe leanto gen Shop --to ts --out gen/ts > /dev/null
lake exe leanto gen Shop --to rb --out gen/rb > /dev/null
[ "${1:-}" = "--gen" ] && exit 0
# the leanto binary run outside Lake (as the release binary is), from
# another directory: --root, lake-manifest.json, lean --print-prefix
bin="$(pwd)/../../.lake/build/bin/leanto"
(cd / && env -u LEAN_PATH -u LEAN_SYSROOT "$bin" --root "$OLDPWD" gen Shop --to rb --out "$OLDPWD/$out/bin-rb" > /dev/null)
diff -ru gen/rb "$out/bin-rb"
# the expected values are Lean's: Shop/Cart.lean #guards them, so lake build checks them
cd gen
node --input-type=module -e '
  import assert from "node:assert/strict";
  import { subtotal, discounted } from "./ts/Shop.ts";
  const items = { head: { sku: "a", unitCents: 250n, qty: 3n }, tail: { head: { sku: "b", unitCents: 99n, qty: 1n }, tail: null } };
  assert.equal(subtotal(items), 849n);
  assert.equal(subtotal(null), 0n);
  assert.equal(discounted(849n, 15n), 722n);
  assert.equal(discounted(10n, 200n), 0n);'
ruby -w -e '
  require_relative "rb/shop"
  c = Shop
  items = Leanto::Rt::Cons.new(c::LineItem.new("a", 250, 3), Leanto::Rt::Cons.new(c::LineItem.new("b", 99, 1), nil))
  raise "subtotal" unless c.subtotal(items) == 849 && c.subtotal(nil) == 0
  raise "discounted" unless c.discounted(849, 15) == 722 && c.discounted(10, 200) == 0'
echo "host project: build, gen ts+rb, node and ruby checks ok"
