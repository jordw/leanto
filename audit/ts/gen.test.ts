// Generic @[leanto] functions instantiated by host code at a nullable type
// (probe/Probe/Gen.lean, merged output with rw/happy-seal). tsc accepts every
// call below; Lean's results are in probe/expected/Gen.jsonl.
import * as G from "./probe/cur/ts/Probe/Gen.ts";
const show = (v: unknown) => JSON.stringify(v) ?? "undefined";
console.log("lastOfOpts([null])        (leanto's copy at Option):", show(G.lastOfOpts([null])), "  Lean: {\"some\":null}");
console.log("lastOf<bigint | null>([null]) (host instantiation):", show(G.lastOf<bigint | null>([null])), "  Lean: some none");
console.log("lastOf<undefined>([undefined])  (A := Unit):     ", show(G.lastOf<undefined>([undefined])), "  Lean: some ()");
console.log("isSet<bigint | null>({ v: null }) (some none or none?):", G.isSet<bigint | null>({ v: null }), "  Lean: some none is set (true); the host cannot even write some none");
