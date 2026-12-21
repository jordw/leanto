import { iterated, iteratedDef, nested, withChosen, withDef, withLambda, withPartial, withTwo } from "./tests/fixtures/small/Fixtures/HigherOrder.ts";

for (const x of [0n, 3n, 7n]) {
  console.log(`withDef=${withDef(x)}`);
  console.log(`withLambda=${withLambda(x)}`);
  console.log(`withTwo=${withTwo(x)}`);
  console.log(`nested=${nested(x)}`);
}
for (const [x, k] of [[2n, 5n], [0n, 4n]] as const) {
  console.log(`withPartial=${withPartial(x, k)}`);
}
for (const [x, y, k] of [[2n, 9n, 5n], [9n, 2n, 5n], [1n, 8n, 0n]] as const) {
  console.log(`withChosen=${withChosen(x, y, k)}`);
}
for (const [n, x, k] of [[0n, 5n, 2n], [3n, 5n, 2n]] as const) {
  console.log(`iterated=${iterated(n, x, k)}`);
}
for (const [n, x] of [[3n, 5n], [1n, 0n]] as const) {
  console.log(`iteratedDef=${iteratedDef(n, x)}`);
}
