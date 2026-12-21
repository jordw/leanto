import { label, pick, shift, sumMapped, twice } from "./tests/fixtures/small/Fixtures/Callbacks.ts";

// A host that breaks the callback's type. Generated code must stop with an error; returning is the bug.
const bad = (name: string, run: () => unknown): void => {
  try {
    const r = run();
    console.log(`WRONG ${name}: returned ${typeof r} ${String(r)}`);
  } catch (e) {
    console.log(`ok ${name}: error`);
  }
};
bad("nat negative", () => twice(() => -1n, 5n));
bad("nat sum negative", () => sumMapped(() => -1n, [1n, 2n]));
bad("nat a number, not a bigint", () => twice((() => 3) as unknown as (x: bigint) => bigint, 5n));
bad("bool a string", () => pick((() => "no") as unknown as (x: bigint) => boolean, 4n, 7n));
bad("bool a number", () => pick((() => 1) as unknown as (x: bigint) => boolean, 4n, 7n));
bad("string a number", () => label((() => 5) as unknown as (x: bigint) => string, 1n));
bad("string a lone surrogate", () => label(() => "\ud800", 1n));
bad("int a number", () => shift((() => 2) as unknown as (x: bigint) => bigint, "v=", 1n));
