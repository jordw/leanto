import { count, flip, letters, next, paid, score, size, step, steps, sum, total, turn, weigh, weighAll, weighCrate, weight } from "./tests/fixtures/small/Fixtures/CheckedFields.ts";
import type { Event, Grid } from "./tests/fixtures/small/Fixtures/CheckedFields.ts";

const refused = (what: string, f: () => unknown): void => {
  try {
    f();
  } catch {
    return;
  }
  throw new Error(`not refused: ${what}`);
};

console.log(`${total({ items: [1000n, 500n], notes: ["a"] })} ${total({ items: [], notes: [] })}`);
console.log(`${size({ tag: "pay", parts: [1n, 2n] })} ${size({ tag: "log", codes: [3n, 4n] })} ${size({ tag: "stop" })} ${paid([{ tag: "pay", parts: [1n, 2n] }, { tag: "stop" }, { tag: "log", codes: [5n] }])}`);
const grid: Grid = { cells: [1n, 2n, 3n], at_: 4n };
console.log(`${step(grid).at_} ${steps(grid, 1000n).at_} ${sum(grid)} ${sum(steps(grid, 10n))}`);
const add: Event = { tag: "add", codes: [1n, 2n], more: [7n] };
console.log(`${weigh(add)} ${weigh(next(add))} ${weigh(next({ tag: "rows", rows: [[5n, 6n], []] }))} ${weigh(next({ tag: "grid", g: grid }))}`);
console.log(`${weighAll([{ tag: "none" }, { tag: "grid", g: grid }, { tag: "rows", rows: [[], [1n]] }, { tag: "add", codes: [9n], more: [] }])}`);
console.log(`${score({ grids: [grid, step(grid)], best: [1n, 1n], pair: [3n, [8n]], last: grid })} ${score({ grids: [], best: null, pair: [0n, []], last: null })}`);
console.log(`${count({ value: 1n, many: [2n, 3n] })} ${letters({ value: "abc", many: ["d"] })}`);
console.log(`${weighCrate({ tag: "full", items: [1n, 2n], label: "abc" })} ${weighCrate({ tag: "lists", rows: [4n, 5n] })} ${weighCrate({ tag: "empty" })} ${turn({ slots: [7n, 8n], turn: 1n }).turn}`);
console.log(`${weight(flip({ tag: "node", left: { tag: "leaf", cells: [1n, 2n] }, right: { tag: "leaf", cells: [] } }))}`);

const xs = [1n, -1n, 2n];
refused("Order.items", () => total({ items: xs, notes: [] }));
refused("Action.pay", () => size({ tag: "pay", parts: xs }));
refused("Action.log", () => size({ tag: "log", codes: xs }));
refused("Grid", () => step({ cells: xs, at_: 0n }));
refused("Event.add", () => next({ tag: "add", codes: [], more: xs }));
refused("Event.rows", () => weigh({ tag: "rows", rows: [[], xs] }));
refused("Event.grid", () => weigh({ tag: "grid", g: { cells: xs, at_: 0n } }));
refused("Board.last", () => score({ grids: [], best: null, pair: [0n, []], last: { cells: xs, at_: 0n } }));
refused("Box", () => count({ value: 1n, many: xs }));
refused("Crate.full", () => weighCrate({ tag: "full", items: xs, label: "" }));
refused("Crate.lists", () => weighCrate({ tag: "lists", rows: xs }));
refused("Tray", () => turn({ slots: xs, turn: 0n }));
refused("Rope", () => weight({ tag: "leaf", cells: xs }));
