// A host app using two separately generated trees (gen/cart: Examples.Cart,
// gen/semver: Examples.Semver; both `--ts-runtime package --ts-imports js`)
// and the one @leanto/runtime they share. run.sh passes Lean's inputs and
// results (Cases.lean) as the first argument; every result must match.
import * as rt from "@leanto/runtime";
import { subtotal } from "./gen/cart/Examples/Cart.js";
import { LineItemCodec } from "./gen/cart/Examples/Cart.codec.js";
import { Version_toString, satisfies } from "./gen/semver/Examples/Semver.js";
import { VersionCodec } from "./gen/semver/Examples/Semver.codec.js";

// no Node types ("types": []): reach process and console through globalThis
const host = globalThis as unknown as { process: { argv: string[] }; console: { log(s: string): void } };

interface Cases {
  cart: { items: string; subtotal: string };
  semver: { json: string; text: string; satisfies: [string, boolean][] }[];
}
const cases = JSON.parse(host.process.argv[2] ?? "") as Cases;
let checks = 0;
function same(what: string, actual: unknown, expected: unknown): void {
  if (actual !== expected) throw new Error(`${what}: got ${String(actual)}, Lean says ${String(expected)}`);
  checks++;
}

const items = rt.listCodec(LineItemCodec).decode(JSON.parse(cases.cart.items));
same("subtotal", subtotal(items), rt.nat(cases.cart.subtotal));
same("items: encode", JSON.stringify(rt.listCodec(LineItemCodec).encode(items)), cases.cart.items);

for (const c of cases.semver) {
  const v = VersionCodec.decode(JSON.parse(c.json));
  same(`${c.text}: encode`, JSON.stringify(VersionCodec.encode(v)), c.json);
  same(`${c.text}: toString`, Version_toString(v), c.text);
  for (const [range, ok] of c.satisfies) same(`${c.text} satisfies ${range}`, satisfies(range, v), ok);
}

// One runtime for both trees: their codecs throw the app's rt.DecodeError.
for (const [what, decode] of [["cart", () => LineItemCodec.decode({ sku: 1 })], ["semver", () => VersionCodec.decode([])]] as const) {
  try {
    decode();
    throw new Error(`${what}: decoding bad JSON did not throw`);
  } catch (e) {
    if (!(e instanceof rt.DecodeError)) throw new Error(`${what}: not the app's rt.DecodeError: ${String(e)}`);
    checks++;
  }
}
host.console.log(`${checks} checks ok`);
