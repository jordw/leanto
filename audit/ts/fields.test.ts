// Field names renamed in TS but not in Lean's JSON (probe/Probe/Fields.lean).
import * as M from "./probe/cur/ts/Probe/Fields.ts";
import { RateCodec } from "./probe/cur/ts/Probe/Fields.codec.ts";
import { check, n } from "./harness.ts";
check("Fields", { mk: { args: [n], r: RateCodec, fn: M.mk }, total: { args: [RateCodec], r: n, fn: M.total } });
