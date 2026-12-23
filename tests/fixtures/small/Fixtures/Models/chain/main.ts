import { twiceScore } from "./tests/fixtures/small/Fixtures/Models/G/Api.ts";
import { bumpedScore } from "./tests/fixtures/small/Fixtures/Models/H/Api.ts";
import { inside } from "./tests/fixtures/small/Fixtures/Models/I/Api.ts";

for (const n of [0n, 7n, 2n ** 70n]) for (const f of [twiceScore, bumpedScore, inside]) console.log(f(n).toString());
