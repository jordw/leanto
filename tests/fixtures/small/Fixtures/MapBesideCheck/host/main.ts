import { book, count, entries, noCounts, pagesIn } from "./tests/fixtures/small/Fixtures/MapBeside.ts";

const m = count(count(noCounts(), "a", { tags: [1n, 2n] }), "b", { tags: [] });
console.log(entries(m).join(","));
console.log(entries(count(m, "a", { tags: [3n] })).join(","));
console.log(String(pagesIn(book(["x", "yy", "x"]))));
