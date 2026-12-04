[← README](../README.md)

# What doesn't work yet

leanto rejects what it can't translate faithfully, with an error at the
Lean line that uses it; it never guesses. On the
[corpus](../corpus/REPORT.md), 164 of 170 programs translate; the other 6
hit the first two items below.

## Not supported

- **Iterating a `HashMap`/`HashSet` in Lean's order** (`toList`, `fold`,
  `keys`, `for` over a map; 4 corpus programs). Lean's order comes from its
  hash table layout and insertion history, which host maps don't reproduce.
  Membership, insertion, removal, size, `∪`, `∩`, `\`, `filter`, `all`,
  `any`, `==`, `ofList` and `insertMany` work; keys can be pairs, structures
  and enums; and `toList`/`keys`/`values` are allowed when the result only
  reaches order-blind code (`HashSet.ofList (s.toList.map f)`, `any`,
  `length`). Otherwise keep a list of the keys next to the map.
- **`Float`, `IO` and `partial` definitions**, on purpose (2 corpus programs
  use `Float`): floating-point rules differ between languages, and effects
  belong in your app.
- **Types that depend on values**, other than `Fin n` (a `Nat`) and
  `Vector α n` (an array): `structure Sized (n : Nat)` is rejected.
- **String positions:** functions on `String.Pos` (UTF-8 byte offsets, such
  as `find?`, `split`, `positions`) and taking a `String.Slice` apart.
- **`for` over a `Subarray`** (`for x in arr[a:b]`): loop over
  `arr.extract a b` instead. `for` over an `Array` works.
- **In TypeScript, Ruby and Python, generic code at an `Option` of its own
  type parameter**: inside `def f (xs : List (Option β))`, calling
  `lastOf (α := Option β)`. Generic code used at a concrete `Option` type
  (`lastOf` on a `List (Option Nat)`, a structure with a field `Option α`
  at `α := Option Nat`) works: leanto generates a copy of it at that type
  (design.md §3.3).

## Works, with caveats

- **Strings** are whole-string operations (`toList`, `String.mk`, `push`,
  `splitOn`, `Char` as a code point in every language), plus Lean's slicing
  and pattern functions with a `Char`, `Char → Bool` or `String` pattern:
  `take`, `drop`, `takeEnd`, `dropEnd`, the `While` forms, `dropPrefix?`,
  `dropSuffix?`, `trimAscii`, `startsWith`, `endsWith`, `isPrefixOf`,
  `contains`, `any`, `all`, `replace`. A `String.Slice` is its contents.
- **Deep recursion:** recursion with one recursive call per step becomes a
  loop, at any depth. Two recursive calls on one path (tree recursion) and
  mutual recursion still use the host's call stack.
- **Nested and mutual inductive types** (a tree whose nodes hold a `List` of
  children, a JSON-like value nested through `Array` and pairs, `mutual`
  expression and statement types) work, with structural or mutual recursion,
  `attach` and `for` loops over them; their recursion uses the host's stack,
  as above.
- **`panic!`** and the `!` accessors print Lean's message to stderr and
  return the type's `default`, as Lean does.

## Performance

Maps and sets update in place in every language, however they are held:
building one with 16,000 inserts takes milliseconds. Arrays and lists
update in place in Rust always, and in TypeScript, Ruby, Java and Go when
they are a loop's variable or a `foldl`'s accumulator. Lists built with
`x :: acc` in a loop or a fold (the accumulator idiom), or by a recursion
like `f (x :: xs) = g x :: f xs`, and strings built with `push` or `++` in
a loop or a fold, are linear in every language. Where the generated code
still grows faster than the Lean (quadratic where Lean is linear), as
measured by `bin/test --perf`:

- consing onto a list that is also read in other ways (its head, an
  element), or whose tail is held elsewhere, and `[x] ++ xs`;
- updating an array held in a structure field, or across calls, and every
  array update in Python;
- appending to a string that is also read in other ways (`s.length`);
- taking the tail of a list outside a loop, or `List.drop`, in TypeScript
  and Python;
- `String.length` in a loop, everywhere but Python (Lean stores it);
- in Rust, an array `set` whose index reads the array, and a list tail
  taken in a `match` whose other branch returns the list.

[costs.md](costs.md) has every operation's cost in each language;
[findings.md](findings.md) the measurements.

## Tooling

Not yet: published runtime packages (each runtime is a file written next to
the generated code; manifests are in `runtime/*/`) and more than one `--to`
per `leanto gen` run.

## The explorer

`leanto explore` (docs/guide.md, "Exploring your own state machines")
checks small bounds, not every case:

- **Safety only.** Properties are about states and single steps, and
  `.reachable` asks for one run reaching a state. "Eventually" and
  fairness (liveness) are not checked.
- **Interpreted.** `leanto explore` runs your model in Lean's
  interpreter, about 30 times slower than compiled code (thousands of
  states per second); compile your own explorer for millions of states.
- **Bounds are `Nat`s.** A configuration structure's fields must all be
  `Nat` with defaults; a `Bool` switch is a `Nat` read as 0 or 1.
- **Fingerprints.** States are told apart by a 64-bit hash unless you
  pass `--exact`; two states with the same hash would be merged (about
  states² / 2⁶⁵ expected collisions).
- **Symmetry is yours to get right.** `canon` must map equivalent states
  to one representative; `--no-symmetry` checks that the answer is the same
  without it.
- **One worker.** The search runs on one core, and `--timeout` is checked
  every 1024 states.
