// An app calling generated code, compiled per import style by run.sh
// (copied next to the generated `gen/`; SPEC is `.js` or empty).
import { subtotal } from "./gen/Examples/Billing__SPEC__";
import * as rt from "./gen/runtime__SPEC__";

const items = [{ sku: "a", unitCents: rt.nat(250), qty: rt.nat("3") }, { sku: "b", unitCents: 1n, qty: 2n }];
console.log(`subtotal ${rt.toNumber(subtotal(items))}`);
