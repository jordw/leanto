import { code, keep, wrap } from "./tests/fixtures/small/Fixtures/NestedOption.ts";
import type * as rt from "./rt.ts";

const show = (x: rt.Boxed<bigint | null>): string =>
  x === null ? "none" : x.val === null ? "some none" : `some (some ${x.val})`;
const showList = (x: rt.Boxed<readonly string[] | null>): string =>
  x === null ? "none" : x.val === null ? "some none" : `some (some [${x.val.join(",")}])`;

// none, some none, some (some 5): three different values, none of them collapsed
const inputs: rt.Boxed<bigint | null>[] = [null, { val: null }, { val: 5n }];
for (const x of inputs) console.log(`${code(keep(x))} ${show(keep(x))}`);
for (const k of [0n, 1n, 2n]) console.log(showList(wrap(["a", "b"], k)));
