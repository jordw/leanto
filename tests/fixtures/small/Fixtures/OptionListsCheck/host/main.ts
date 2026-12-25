import { gather, leaf, shown, wrap } from "./tests/fixtures/small/Fixtures/OptionLists.ts";

const t = gather([leaf(2n), null, leaf(3n)]);
for (const x of [t, wrap(t), wrap(wrap(leaf(7n)))]) console.log(shown(x));
