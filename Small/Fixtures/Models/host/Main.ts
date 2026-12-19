import { bumped, score } from "./Small/Fixtures/Models/A/Api.ts";
import { total } from "./Small/Fixtures/Models/B/Api.ts";

// One Decision type, from B's API, passed into A's API.
const d = { amount: 7n, votes: [1n, 2n, 3n] };
console.log(score(d).toString());
console.log(total(d).toString());
console.log(bumped(d).amount.toString());
