#!/bin/sh
# End-to-end test of leanto as a Lake dependency (run inside the dev image,
# from the repo root: bin/dev sh tests/host/run.sh). tests/host is a host
# Lean project requiring leanto by path; this does what a host repo's CI
# does: build, regenerate TypeScript and Ruby, fail if the committed
# generated code (tests/host/gen) differs, then run the generated code.
set -eu
cd "$(dirname "$0")"
lake build -q
out=.lake/regen
rm -rf "$out"
lake exe leanto gen Shop --to ts --out "$out/ts" > /dev/null
lake exe leanto gen Shop --to rb --out "$out/rb" > /dev/null
if [ "${1:-}" = "--update" ]; then
  rm -rf gen && mkdir gen && cp -r "$out/ts" "$out/rb" gen/
fi
diff -ru gen "$out"
# the leanto binary run outside Lake (as the release binary is), from
# another directory: --root, lake-manifest.json, lean --print-prefix
bin="$(pwd)/../../.lake/build/bin/leanto"
(cd / && env -u LEAN_PATH -u LEAN_SYSROOT "$bin" --root "$OLDPWD" gen Shop --to rb --out "$OLDPWD/$out/bin-rb" > /dev/null)
diff -ru gen/rb "$out/bin-rb"
cd gen
node --input-type=module -e '
  import assert from "node:assert/strict";
  import { subtotal, discounted } from "./ts/Shop/Cart.ts";
  const items = [{ sku: "a", unitCents: 250n, qty: 3n }, { sku: "b", unitCents: 99n, qty: 1n }];
  assert.equal(subtotal(items), 849n);
  assert.equal(subtotal([]), 0n);
  assert.equal(discounted(849n, 15n), 722n);
  assert.equal(discounted(10n, 200n), 0n);'
ruby -w -e '
  require_relative "rb/shop/cart"
  c = Shop::Cart
  items = [c::LineItem.new(sku: "a", unit_cents: 250, qty: 3), c::LineItem.new(sku: "b", unit_cents: 99, qty: 1)]
  raise "subtotal" unless c.subtotal(items) == 849 && c.subtotal([]) == 0
  raise "discounted" unless c.discounted(849, 15) == 722 && c.discounted(10, 200) == 0'
echo "host project: build, gen ts+rb, snapshot, node and ruby checks ok"
