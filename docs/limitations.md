[← README](../README.md)

# What doesn't work yet

From the corpus (7 of 170 programs do not translate):

- **`HashMap`/`HashSet` operations that depend on iteration order**
  (`toList`, `fold`, `keys`, `for` over a map): rejected with an error
  naming the operation, because Lean's order comes from its hash table
  layout and history, which host maps do not reproduce. Membership,
  insertion, removal, size, `∪`, `∩`, `\`, `filter`, `all`, `any`, `==`,
  `ofList` and `insertMany` work, keys can be pairs, structures and enums,
  and `toList`/`keys`/`values` are allowed when the list only reaches
  order-blind consumers (`HashSet.ofList (s.toList.map f)`, `any`,
  `length`). Otherwise keep a list of the keys alongside the map (4
  programs).
- **`Float`** (2 programs; excluded on purpose, see below).
- **Structures with instance parameters** (`structure Map (K V) [BEq K]`,
  a dependent type; 1 program).

Strings and characters are supported as whole-string operations
(`toList`, `String.mk`, `push`, `splitOn`, `Char` as a code point in every
language); functions on `String.Pos` (UTF-8 byte positions) are not mapped.
`panic!` and the `!` accessors print Lean's message to stderr and return the
type's `default`, as Lean does.

Also: nested and mutual inductive types (trees whose nodes hold lists of
children), dependent types (`Fin n`, `Vector α n`), nested `Option` in
TypeScript/Ruby/Python, deep tree recursion (two recursive calls on one path
still use the host's stack; recursion with one call per step does not), and
JSON codecs outside TypeScript and Rust. `Float`, `IO` and `partial`
definitions are excluded on purpose: effects belong in your app.

Performance: a loop that appends to a list, or inserts into a map, one
element at a time is quadratic in the garbage-collected targets, where each
update copies the array or map (Rust's copy-on-write lists and maps update
in place, including fields of a structure). The full list is in
[findings.md](findings.md).

Also not yet: published runtime packages (each runtime is a file written
next to the generated code; manifests are in `runtime/*/`), and more than one
`--to` per `leanto gen` run.
