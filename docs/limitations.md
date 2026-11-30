[← README](../README.md)

# What doesn't work yet

From the corpus (6 of 170 programs do not translate):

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

Strings and characters are supported as whole-string operations
(`toList`, `String.mk`, `push`, `splitOn`, `Char` as a code point in every
language); functions on `String.Pos` (UTF-8 byte positions) are not mapped.
`panic!` and the `!` accessors print Lean's message to stderr and return the
type's `default`, as Lean does.

Nested and mutual inductive types work (a tree whose nodes hold a `List`
of children, a JSON-like value nested through `Array` and pairs, `mutual`
expression and statement types), as do functions over them by structural
or mutual recursion, `attach` and `for` loops. Their recursion uses the
host's stack, like other tree recursion (see below).

Also: `for` loops over an `Array` (loop over `arr.toList`), types that
depend on values (`Fin n` and `Vector α n` work: a `Fin n` is its `Nat` and
a `Vector` its array; other value parameters, such as `structure Sized (n :
Nat)`, do not), generic code instantiated with an `Option` in
TypeScript/Ruby/Python (calling your own `def f (x : α)` with `α := Option
Nat`, or a structure with a field `Option α` at `α := Option Nat`; the
builtin `find?`, `head?`, `filterMap`, `HashMap.get?` and so on work), deep
tree recursion (two recursive calls on one path
still use the host's stack; recursion with one call per step does not), and
JSON codecs outside TypeScript and Rust. `Float`, `IO` and `partial`
definitions are excluded on purpose: effects belong in your app.

Performance: append-heavy loops can be quadratic in the garbage-collected
targets (Rust's copy-on-write lists avoid this). The full list is in
[findings.md](findings.md).

Also not yet: published runtime packages (each runtime is a file written
next to the generated code; manifests are in `runtime/*/`), and more than one
`--to` per `leanto gen` run.
