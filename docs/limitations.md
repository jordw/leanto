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
- **`for` loops over an `Array`**: loop over `arr.toList` instead.
- **In TypeScript, Ruby and Python, your own generic code used at an
  `Option` type**: calling `def f (x : α)` with `α := Option Nat`, or a
  structure with a field `Option α` at `α := Option Nat`. Nested `Option`
  itself works (`some none` is boxed, see design.md §3.3), and so do the
  builtin `find?`, `head?`, `filterMap`, `HashMap.get?` and so on.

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

Rust's lists and maps are copy-on-write and update in place when nothing
else holds them, including when they are fields of a structure, so loops
that append to a list or insert into a map are linear there. In the
garbage-collected languages (TypeScript, Ruby, Python, Java, Go) every such
update copies the array or map, so a loop that builds a large map one insert
at a time is quadratic (about 6.5 s for 16,000 inserts in TypeScript);
appending to a list is too, with a small constant. Measurements are in
[findings.md](findings.md).

## Tooling

Not yet: published runtime packages (each runtime is a file written next to
the generated code; manifests are in `runtime/*/`), more than one `--to` per
`leanto gen` run, and a choice of which declarations are public (every
generated declaration is exported today).
