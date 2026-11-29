// An app calling generated code, compiled per import style by run.sh
// (copied next to the generated `gen/`; SPEC is `.js` or empty).
import { subtotal } from "./gen/Examples/Billing__SPEC__";
import { LineItemCodec } from "./gen/Examples/Billing.codec__SPEC__";
import * as rt from "./gen/runtime__SPEC__";

const items = [{ sku: "a", unitCents: rt.nat(250), qty: rt.nat("3") }, { sku: "b", unitCents: 1n, qty: 2n }];
const back = rt.listCodec(LineItemCodec).decode(JSON.parse(JSON.stringify(rt.listCodec(LineItemCodec).encode(items))));
console.log(`subtotal ${rt.toNumber(subtotal(back))}`);
