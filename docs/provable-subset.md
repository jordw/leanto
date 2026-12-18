# What Lean leanto accepts

`leanto gen` translates every `@[leanto]` function, and everything it calls,
to a small first-order core language (no function values, no assignment, no
loops; [Core.lean](../Leanto/Small/Core.lean)), proves in Lean that the core
program computes what the Lean function computes, and only then prints
the same core program in the target language. A function is proved or it is
refused, with its location and a reason; there is no third state, and nothing
is written unless every function of the module was proved.

So "the subset" is whatever the translator
([Translate.lean](../Leanto/Small/Translate.lean)) can turn into core
operations and prove. This page lists it, and what to write when you are
outside it. The checked-in examples are the best reference:
[Small/Fixtures/Pricing.lean](../Small/Fixtures/Pricing.lean) (records, sums,
`Except`, folds, maps, strings) and the modules in `Examples/` (`Cart`,
`Money`, `Semver`, `Validators`, `Paxos`, `Consent`, `FeatureFlags`).

## Types

| Type | Notes |
|---|---|
| `Nat`, `Int` | unbounded, as in Lean |
| `UInt8`, `UInt16`, `UInt32`, `UInt64` | wrap around, as in Lean |
| `Bool`, `Char`, `String` | `Char` is its code point |
| `Option α`, `Except ε α`, `α × β` | at any accepted types |
| `List α`, `Array α` | at any accepted `α` |
| `Leanto.Map κ ν`, `Leanto.Set α` | leanto's own; see below |
| your structures and inductives | not recursive; fields of any accepted type |

Fields that are proofs (`(h : i < n)`) are erased: they are not
part of the value and cost nothing at run time. Type aliases (`abbrev Cents :=
Nat`) count as what they unfold to. A structure of functions is allowed only as
a `Leanto.Workflow` ([workflows.md](workflows.md)).

Every accepted type of your own also gets JSON codecs
(`encodeX`/`decodeX`), derived and proved like any other function; decoding
errors name the place (`$.items[2].qty: expected …`). `--no-codecs` leaves them
out.

## Functions and expressions

- **Definitions**: ordinary `def`s with named parameters, helper functions
  without `@[leanto]` (translated when an exported function calls them),
  `where` and `let rec` helpers, instances your code uses.
- **Pattern matching**: `match` on constructors, `Nat` patterns (`0`, `n + 1`),
  tuples, nested patterns, wildcard arms. `if`, `if h : c`, `if let`, `let`,
  `let (a, b) := …`, structure construction `{ x with f := … }` and projection.
- **Comparison**: `=`, `==`, `≠`, `<`, `≤`, `>`, `≥` on `Nat`, `Int`, `Char`,
  `UIntN` and `String` (all of `<`, `≤`, `>`, `≥`), `&&`, `||`, `!`. `=`/`==` also works on
  `Bool`, `Option`, pairs, `List`, `Array`, and structures and inductives
  of your own that are not recursive and take no type parameters.
- **`do` blocks** over `Option` and `Except`: `←`, `throw`, `pure`,
  `if … then throw …`, and `mapM`. The block is unfolded into a `match`.
- **Folds and maps**: `xs.foldl`, `xs.foldr`, `map`, `filter`, `any`, `all`,
  `find?`, … with a lambda written at the call. A lambda passed straight to a
  library function or to your own function is specialised away at translation
  time; it does not exist in the generated code.
- **Local `let` functions are accepted**: `let f := fun …; body` (including a
  partial application, `let g := h x`) is substituted into the body and
  beta-reduced at its call sites, so it behaves exactly like the lambda
  written in place. **Function parameters are not**: calling a function
  passed in as a parameter (a callback) is refused — leanto calls only
  definitions (callbacks are planned for 0.9); define it with `def` or in a
  `where` clause and pass what it uses as arguments.
- **Recursion** is translated as a recursive function in the core and proved by
  induction. Structural recursion on a `List`, `Nat` or one of your types works,
  and so does recursion that shrinks the length or size of a `Nat`, `Int`,
  `List` or `Array` argument (or the sum of two such sizes), with Lean's
  `termination_by`/`decreasing_by` as usual
  ([Money.groupThousands](../Examples/Money.lean) recurses on `ds.length`).
  Mutually recursive functions are proved together.

## Library functions

Rules the translator knows by name are proved against the Lean definition.
Other library functions are translated from their own Lean definition when it
is built from accepted pieces, so the tables are not exhaustive; they list what
is known to work. A function with no unfolding (`partial`, `opaque`,
`@[extern]`) is refused.

| Type | Functions |
|---|---|
| `Nat` | `+ - * / %` (`-` truncates at 0), `Nat.repr`, `min`, `List.range` |
| `Int` | `+ - * / %`, unary `-`, `natAbs`, `toNat`, `Int.ofNat`, casts from `Nat`, `Int.repr` |
| `UInt8`..`UInt64` | `+ - * ^^^ >>>`, `toNat`, `ofNat`, comparisons; no `/`, `%`, `&&&`, `\|\|\|`, `<<<` |
| `Char` | `toNat`, `Char.ofNat`, `isDigit`, `toUpper`, `toLower`, comparisons |
| `String` | `++`, `length`, `isEmpty`, `toList`, `String.ofList`, `push`, `singleton`, `map`, `foldl`, `any`, `all`, `contains`, `startsWith`, `endsWith`, `splitOn`, `split`, `intercalate`, `take`, `drop`, `takeWhile`, `dropWhile`, `trimAscii`, `toNat?`, `toInt?`, `compare` |
| `List` | `length`, `map`, `filter`, `filterMap`, `flatMap`, `flatten`, `foldl`, `foldr`, `reverse`, `++`, `take`, `drop`, `takeWhile`, `zip`, `zipWith`, `find?`, `any`, `all`, `getLast?`, `isEmpty`, `erase`, `eraseIdx`, `intersperse`, `merge`, `mergeSort`, `mapM`, `xs[i]!` |
| `Array` | `size`, `push`, `set`, `set!`, `modify`, `xs[i]` (with the proof), `xs[i]!`, `toList`, `List.toArray`, `append`, `extract`, `eraseIdx!`, `map`, `filter`, `foldl`, `any`, `all`, `contains`, `isEmpty` |
| `Option` | `map`, `bind`, `getD`, `match` |
| `Except` | `ok`/`error`, `map`, `bind`, `toOption`, `match` |
| `Leanto.Map κ ν` | `{}`, `empty`, `insert`, `get?`, `getD`, `contains`, `erase`, `size`, `toList`, `keys`, `ofList`, `popFirst` |
| `Leanto.Set α` | `{}`, `empty`, `insert`, `contains`, `size`, `toList`, `ofList`, `insertAll`, `filter`, `any` |

Maps and sets keep their keys in order, so `toList` and `keys` are sorted in
every language. A key type is `Nat`, `Int`, `Char`, `String`, a pair of key
types, or a type of your own with a `Leanto.Key` instance (a strict order and
its proofs of transitivity, irreflexivity and totality;
[Small/Samples/ORSet.lean](../Small/Samples/ORSet.lean) has one for `Tag`).
Their definitions are in [Lib.lean](../Leanto/Small/Lib.lean).

## Not supported

| Not accepted | Write instead |
|---|---|
| `for`/`while` loops, `mut` | A fold (`xs.foldl (fun total x => total + x) 0`), or a recursive function when the loop stops early. |
| Generic functions (`def f {α} …`) | One function per concrete type. Not part of what leanto promises: a project decision. |
| Functions as values: stored in a structure, returned, or kept in a collection | An inductive of the cases and a function that interprets it. A lambda given directly to `foldl`, `map`, … is fine. |
| Recursive types of your own (`Tree` with `children : List Tree`) | Not supported yet: `a recursive type of your own is not supported yet`. Use a flat `List` or `Array` of nodes and indexes. |
| `==` on a recursive or parameterized type | Write the comparison as a function, or compare the fields: `no equality for T: recursive, or with parameters`. |
| `Std.HashMap`, `Std.TreeMap`, `Std.HashSet`, `Std.TreeSet`, `Std.DHashMap`, `Std.ExtHashMap` | `Leanto.Map` or `Leanto.Set`. Std's hash maps iterate in an order that depends on their internals; leanto's do not. [Examples/Raft.lean](../Examples/Raft.lean) and [Examples/ORSet.lean](../Examples/ORSet.lean) use them and are refused today. |
| `Float` | Whole units: `Nat` or `Int` cents for money, basis points for rates. Never a float for money. |
| `partial def` | A total function, with a measure Lean accepts. |
| Effects (time, randomness, I/O) | Pass in what the effect would produce, or use a workflow ([workflows.md](workflows.md)). |
| A recursive function with no argument that gets smaller by size | Pass the remaining count or the shrinking list as a parameter: `n - i` is not tried as a measure. |
| Proofs that `sorry` or depend on extra axioms | Only `propext`, `Classical.choice` and `Quot.sound` are allowed. |

Moving a function out of this table is a change in `Translate.lean` (and
`Core.lean`), with a case in `Small/Fixtures/` that runs in all six languages,
not a change in one printer.

## How a refusal looks

`leanto gen` prints one line per refused function, with the file, line and
column of its definition, then a count. Nothing is written.

```
Examples/Loop.lean:12:1: error: Examples.sum: `for` isn't supported: use a fold (`xs.foldl (fun total x => total + x) 0`), or a recursive function to stop early
leanto: Examples: 3 of 4 functions proved from Lean to TypeScript; nothing written
```

The reason after the function name is the translator's message. Those you will
meet:

| Message | Meaning |
|---|---|
| `` `for` isn't supported: use a fold … `` | a `for` loop |
| `Std.HashMap isn't supported: use Leanto.Map, which every language has and whose order is the keys'` | a Std collection (`Set` for the set types) |
| `a recursive type of your own is not supported yet: T` | a type that contains itself |
| `no equality for T: recursive, or with parameters` | `==` on such a type |
| `no unfolding theorem for f` | `f` is `partial`, opaque or external |
| `no rule for …` | a term the translator has no case for; the term follows |
| `` `<name>` is a function passed in as a parameter: leanto calls only definitions … (callbacks are planned for 0.9) `` | a call to a callback parameter; define it with `def`/`where` instead |
| `f: no argument gets smaller` | a recursion it cannot prove terminating by size |

When every function is proved, the line is
`leanto: Module: N of N functions proved from Lean to Language`, followed by
the number of JSON types and the number of functions with what they call. A
module where nothing carries `@[leanto]` gives
`error: Module: no function has `@[leanto]``.
