import { combine, iterate, label, pick, shift, sumMapped, twice } from "./tests/fixtures/small/Fixtures/Callbacks.ts";

// the same functions as Answers.lean's: f x = 3 x + 1, g a b = 10 a + b, even, name n = "n" ++ n, neg x = 7 - x
const f = (x: bigint): bigint => 3n * x + 1n;
const g = (a: bigint, b: bigint): bigint => 10n * a + b;
const even = (x: bigint): boolean => x % 2n === 0n;
const name = (n: bigint): string => `n${n}`;
const neg = (x: bigint): bigint => 7n - x;

console.log(`twice ${twice(f, 5n)}`);
console.log(`combine ${combine(g, 2n, 3n)}`);
console.log(`pick ${pick(even, 4n, 7n)} ${pick(even, 5n, 7n)}`);
console.log(`label ${label(name, 12n)}`);
console.log(`sumMapped ${sumMapped(f, [1n, 2n, 3n, 4n])}`);
console.log(`iterate ${iterate(f, 4n, 1n)}`);
console.log(`shift ${shift(neg, "v=", 10n)} ${shift(neg, "v=", 3n)}`);
