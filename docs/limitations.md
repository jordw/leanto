[← README](../README.md)

# What doesn't work yet

leanto rejects what it can't translate faithfully, with an error at the
Lean line that uses it; it never guesses. On the
[corpus](../corpus/REPORT.md), 167 of 170 programs translate; the other 3
hit the first item below.

## Not supported

- **Iterating a `HashMap`/`HashSet` in Lean's order** (`toList`, `fold`,
  `keys`, `for` over a map; 3 corpus programs). Lean's order comes from its
  hash table layout and insertion history, which host maps don't reproduce.
  Membership, insertion, removal, size, `∪`, `∩`, `\`, `filter`, `all`,
  `any`, `==`, `ofList` and `insertMany` work; keys can be pairs, structures
  and enums whose `BEq` is equality by value (derived, or from `deriving
  DecidableEq`: a hand-written `BEq` on a key type is rejected, wherever the
  table lives, since generated maps compare keys field by field); and `toList`/`keys`/`values` are allowed when the result only
  reaches order-blind code (`HashSet.ofList (s.toList.map f)`, `any`,
  `length`). Otherwise keep a list of the keys next to the map, or use
  `Std.TreeMap`/`Std.TreeSet` (below), which iterate in key order in every
  language: when you need to iterate a map in a deterministic order, use
  one.
- **Ordered maps (`Std.TreeMap`, `Std.TreeSet`) beyond the v1 subset**
  (docs/design.md §3.3.1; each is a located error that names it). The
  keys are `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`, compared by
  the builtin `compare` (the default comparator only): a comparator written
  by hand, `lexOrd`, a user `Ord` instance or `deriving Ord` is refused, and
  so are pair, `Option`, `List` and structure keys (Lean has no default `Ord`
  for pairs; the others come later). Not yet: `get!`/`m[k]!` (use `getD` or
  `get?`), `==`, `union`, `inter`, `diff`, `map`, `alter`, `modify`,
  `insertIfNew`, `insertMany`, `minEntry?`, `maxEntry?`, `toArray` and
  `keysArray`. A map whose values are `Option`s or `Unit` is refused too
  (`TreeMap String (Option Nat)`): the value `none` and the absent key share
  a representation in the generated code.
- **`IO` and `partial` definitions**, on purpose: effects belong in your
  app, and leanto proves nothing about a `partial` function. `Float`
  (IEEE-754 binary64) is supported, exactly as Lean's, on the edges (NaN,
  ±Inf, ±0, ties-to-even rounding, division by zero, `Float.toString`, the
  truncating `toUInt8`..`toUInt64`); `Float32` is not. One caveat:
  `Float.pow` follows the host's `pow` (its libm), which is not
  bit-identical across platforms (`docs/findings.md`, the `pow` note):
  `pow`'s special values and reproducible cases are pinned by the replay
  suite, but the last ulp can differ between hosts.
- **Types with no constructors** (`inductive Never : Type where`, and
  `Empty` and `PEmpty`), where they are used by exported code: no value of
  them exists, and no language has a type for one, so leanto rejects the
  declaration that reaches one with a located error (any `@[leanto]` line
  whose parameter, result, or a type inside one (`Option Empty`,
  `List Never`, `Except Empty Nat`, a structure field) is empty). Use `Unit`,
  or a type with a constructor. A declared empty type that no exported
  function uses is not an error (docs/findings.md, 2026-12-09).
- **Types that depend on values**, other than `Fin n` (a `Nat`) and
  `Vector α n` (an array): `structure Sized (n : Nat)` is rejected.
- **Lean's iterators (`Std.Iter`)**, except the pieces of a split as a list:
  `(s.split ',').toList` and `toArray` work, but a `for` loop over
  `s.split ','`, `(s.split p).map f`, `s.positions` and `s.chars` are
  rejected. Take the list and loop over it, or use `s.toList`.
- **A `String.Slice`'s underlying string and its bounds in it**
  (`sl.str`, `sl.startInclusive`, `sl.endExclusive`, `p.str` for a slice
  position), where Lean's compiler has not already worked them out: a slice
  is its contents. Positions within the slice work.
- **`for` over a `Subarray`** (`for x in arr[a:b]`): loop over
  `arr.extract a b` instead. `for` over an `Array` works.
- **`Array` library functions written over a monad** (`Id`) that leanto
  has no mapping for, among them `filterMap`, `partition`, `zipWith` and
  `count`: the error names the function and the way around it, the `List`
  version (`(xs.toList.filterMap f).toArray`), which costs nothing since a
  `List` and an `Array` are the same value in generated code. `map`,
  `filter`, `foldl`, `foldr`, `any`, `all`, `find?`, `findSome?`,
  `findRev?`, `findSomeRev?`, `findIdx?`, `contains`, `mapIdx` and
  `zipIdx` work.
- **Modules whose names differ only in case** (`App.Util` and `App.util`):
  Java packages are lowercase and Rust and Python modules snake_case, so
  both would be one file. `leanto gen` stops with an error naming both
  modules (any language whose two output paths would be equal, or equal but
  for case, which is one file on macOS and Windows). Rename one.
- **`sorry`, user `@[implemented_by]`, and unproved user `@[csimp]`
  lemmas** behind exported code, on purpose: a `sorry` (even in a proof,
  `Nat53.mk n (by sorry)`) lets a value break its type; `@[implemented_by
  g]` on your `f` means Lean runs `g` while your proofs are about `f`; a
  `@[csimp]` lemma proved with `sorry` or a non-standard axiom changes the
  compiled code unchecked. Each is a located error naming the declaration.
  A `@[csimp]` lemma proved with the standard axioms is fine.
- **Polymorphic recursion through `Option`**: a function that calls
  itself at a deeper `Option` (`f n (some a)` inside `f : Nat → α → Nat`).
  TypeScript, Ruby and Python need a copy of generic code per depth of
  nested `Option` (below), so leanto stops at 8 and reports the call.

## Works, with caveats

- **Strings** are whole-string operations (`toList`, `String.mk`, `push`,
  `splitOn`, `Char` as a code point in every language), plus Lean's slicing
  and pattern functions with a `Char`, `Char → Bool` or `String` pattern:
  `take`, `drop`, `takeEnd`, `dropEnd`, the `While` forms, `dropPrefix?`,
  `dropSuffix?`, `trimAscii`, `startsWith`, `endsWith`, `isPrefixOf`,
  `contains`, `any`, `all`, `replace`. A `String.Slice` is its contents.
- **String positions** are UTF-8 byte offsets, as in Lean, in every
  language, with Lean's results on any offset (mid-character, past the
  end): `String.Pos` and `String.Slice.Pos` (`startPos`, `endPos`, `get`,
  `get?`, `next`, `prev`, `pos?`, `sliceFrom`, `extract`, comparisons),
  `String.Pos.Raw` and its arithmetic, `find?`, `find`, `revFind?`,
  `Pos.find`, `split`/`splitInclusive` (as a list), the legacy
  `String.Iterator`, `splitToList` and `Substring.Raw`. Lean 4.36 has no
  `String.posOf` (use `s.find c`). Panics (`get!` at the end, `pos!` mid-
  character) print the message from leanto's definition (`Leanto.Impl`),
  not Lean's, and go on with the same value.
- **Deep recursion:** recursion with one recursive call per step becomes a
  loop, at any depth. Tree recursion over a recursive type (`l.size +
  r.size`) and mutual recursion (`isEven`/`isOdd`, an evaluator over
  `mutual` expression and statement types) run as ordinary calls up to 200
  deep, then as a loop with explicit stacks; mutual tail calls are a loop.
  Still on the host's stack: a recursive call inside a lambda
  (`cs.attach.map fun c => c.depth`, the usual shape for a tree whose
  children are a `List`: write the list recursion as a function of its own,
  `Tree.sizeList`), and tree recursion over numbers only (`fib n`, which is
  exponential, so never deep). In Rust, recursive fields are `rt::Rec`s,
  so cloning a deep tree is a reference count, and dropping, comparing,
  hashing, printing and encoding one never overflows the stack ("Deep
  values in Rust" below).
  A tail recursion (or a `for` loop) whose closures capture its
  parameters stays a recursion in TypeScript, Python, Java and Go,
  whose closures would see the loop's later values; Rust, whose closures
  capture a clone, runs it as a loop (`Leanto.IR.tailLoops`, audit/rs R5),
  and so does Ruby, each iteration copying the captured parameters into
  locals of its own (`loop do`, audit/rb #7).
  In Java, a recursion through a lambda (`Rose.depth` folding over
  children: three frames per level, the function, `Rt.foldl` and the lambda)
  also uses the host's stack: a `StackOverflowError` from about 10,000
  levels (1,000 at `-Xss512k`, common for thread pools); Lean runs it at
  100,000. Run such work on a thread with a bigger stack
  (`new Thread(null, task, "deep", 512 << 20)`). The record methods
  host code calls (`equals`, `hashCode`, `toString`, a `HashSet` of values)
  are loops on recursive types (`Rt.Deep`: no overflow at any depth, at any
  stack size), and the JSON codecs move a deep value to a thread of their own
  (below).
- **JSON nesting:** decoders never overflow the stack on deep JSON; past
  a limit they throw their `DecodeError`. Lean has no limit. Per language:
  - TypeScript: none (a work stack once the call stack runs out;
    `rt.stringifyJson` for the text, docs/typescript.md).
  - Python: about 35,000 levels (`nested too deeply`, never a
    `RecursionError`).
  - Ruby: 100,000 (`MAX_NESTING`; the decoders and encoders move to a
    fresh Fiber's stack every 25 levels, so only the json gem's parser can
    run out of stack first, at about 65,000 levels on the main thread and
    fewer on another thread or Fiber: also a `DecodeError`).
  - Go: 100,000 (`rt.MaxJSONDepth`).
  - Rust: none (the parser and the decoders nest on the heap: "Deep values
    in Rust" below).
  - Java: 100,000 arrays and objects (`$: nested too deeply (more than
    100000 arrays and objects)`; the system property `leanto.maxJsonDepth`
    changes it). The parser is a loop; a document nested more than 200
    levels is decoded on a thread with a 1 GiB stack (reserved, used as
    needed: about 300 MB at 1,000,000 levels), whatever the caller's
    stack, and so is a recursive value encoded more than 200 levels deep.
    `encode` refuses (an `IllegalArgumentException`) a value whose JSON
    would nest past the limit, so it never writes what the decoders refuse:
    Lean's `Chain.down 100000` (100,001 levels) is refused by default.
- **Nested and mutual inductive types** (a tree whose nodes hold a `List` of
  children, a JSON-like value nested through `Array` and pairs, `mutual`
  expression and statement types) work, with structural or mutual recursion,
  `attach` and `for` loops over them; recursion through `attach.map` and
  other lambdas uses the host's stack, as above.
- **Generic code at an `Option` type** (`lastOf` on a `List (Option Nat)`,
  `lastOf (α := Option β)` inside generic code over `β`, a structure with a
  field `Option α` at `α := Option _`) works: in TypeScript, Ruby and
  Python, where `none` is `null` and `some (some x)` must stay apart from
  `some none`, leanto generates a copy of it at the argument's shape
  (`lastOf_at_OptionT<T>`, `Holder_at_OptionT<T>`; design.md §3.3), used in
  all six languages. The copies are the public names when a signature
  shows them (`mkHolder` returns a `Holder_at_OptionT<bigint>`). Host code
  must not instantiate a generic `@[leanto]` function's own type parameter
  with a nullable type itself: in TypeScript `lastOf<bigint | null>([null])`
  returns `null` where Lean returns `some none`. Call it at a non-`Option`
  type, or export a function at the concrete `Option` type, which leanto
  then copies.
- **Java lists and maps from host code** are copied when a `@[leanto]`
  function or a record constructor receives a mutable one (`ArrayList`,
  `HashMap`, `LinkedList`; O(n)), so later host changes cannot reach a Lean
  value; immutable JDK collections are checked once and wrapped (O(n) once,
  then O(1)), and lists leanto built are kept as they are (guide.md, "Lists
  and maps your code passes in"). A value at a type parameter (`Box<A>`'s
  field, `firstOf<A, B>(Pair<A, B>)`) is copied by its run-time class
  (`Rt.inAny`: lists, maps, options, pairs, at any depth). Not covered:
  lists returned by a host function value: the host must not change those
  afterwards.
- **`panic!`** and the `!` accessors print Lean's message to stderr and
  return the type's `default`, as Lean does.
- **JSON codecs check what Lean's types promise.** `Fin n`, `Vector α n`,
  subtypes and proof fields have no counterpart in the generated types (a
  `Fin 3` is a `Nat`), so decoders check them, in every language, and throw
  the language's `DecodeError` with the JSON path:
  - `Fin n`: below `n` (`$.cursor: 7 is out of range for Fin 3`), also
    inside lists, options, pairs, maps and generic types (`List (Fin 4)`,
    `Box (Fin 5)`);
  - `Vector α n`: exactly `n` elements (`$.cells: expected a Vector of 3
    elements, got an array of 1`), then the elements;
  - a proof field, a `Fin`/`Vector` whose bound is another field (`pos :
    Fin len`) and a subtype field: `decide` of the proposition, generated
    from Lean as a function `T.<field>_ok` of the fields it reads, after the
    constructor's fields are decoded (`$: violates pos (n > 0)`).

  When a decoder cannot check one (the proposition is not decidable, as
  `∃ k, n = 2 * k`; `decide` of it does not translate; a bound inside
  another type is not a number, as `List (Fin len)`; a subtype or
  `String.Pos` inside another type), `leanto gen` refuses to write codecs
  and reports where. Generate with `--no-codecs` and decode into a type
  without the refinement, then build values with a function that checks
  it. Values built by generated code always hold; host code that builds a
  record or object directly (not through a decoder) is not checked.
- **Values host code passes in must be in their Lean type.** Lean's types
  promise more than the host's: a `Nat` is never negative, a `UInt8` is below
  256, a `Char` is not a surrogate, a `String` is valid UTF-8, a `Fin 3` is
  below 3, nothing is null. Java checks: an exported function's public entry
  checks its arguments and a public record its components, at any depth of
  lists, arrays, options, pairs, `Except` and maps (an
  `IllegalArgumentException`, or a `NullPointerException` for null, naming
  the function and argument or the record field and the path inside it, as
  `Fixtures.JavaHost.nestedSum argument #1 xs[_].some.1: -3 is not a Nat`).
  Generated code calls the unchecked body (`natFact_unchecked`), so
  recursion and internal calls pay nothing; records built by generated code
  check O(1) per field (lists leanto built and strings checked lately are
  not scanned again). Measured on Paxos and the scaling benchmarks: within
  a few percent (docs/costs.md). Not checked in Java: proof fields and
  invariants of structures (`decide` of them runs only in the decoders), a
  `Fin n` function parameter (its bound is not in the IR), the scalars inside
  a value of a type parameter (a host-built `Box<BigInteger>` passed where a
  `Box Nat` is expected: Java erases the argument), and the results of host
  function values. Decode untrusted input with the generated codecs, which
  check proof fields and invariants too.
- **Module names** must stay apart after each language's renaming: two
  modules whose names differ only in case or underscores (`HTTPServer`,
  `HttpServer`, `Http_Server`) would share a file (Ruby, Python and Rust
  snake-case each component, Go lower-cases it; TypeScript and Java keep the
  case, but macOS and Windows file systems do not), and so would Java's `A`
  and `A.A` (both `a/A.java`) or a top-level module named like a runtime
  file (Ruby's `Runtime`). `leanto gen` rejects them, naming both modules;
  rename one (Leanto/Backend/Paths.lean).
- **Deep values in Rust** are as deep as memory allows, as in Lean
  (audit/rs R3, R19): a recursive field is an `rt::Rec<T>` (a shared
  value: a clone is a reference count; build one with `Rec::new(v)` or
  `v.into()`), and dropping, `==`, `Ord`, `Hash`, `Debug`, `to_json` and
  `from_json` go at most `rt::DEEP_SEGMENT` (64) recursive fields or nested
  lists deep on the host's stack at a time, then go on from a loop (a
  1,000,000-link chain does all of these on a 1 MiB thread:
  tests/rs/tests/deep_values.rs). JSON text nests without limit: the parser
  is a loop, `to_json` never writes what `from_json` refuses, and deep
  input costs memory in proportion to its length, as wide input does
  (`rt::MAX_JSON_DEPTH` is deprecated). Left on the host's stack: the
  derived traits of `rt::JsonValue` other than `Drop`, and recursion through
  a type other than `Rec` and `List` (a `Map` of trees). `Hash` leaves out
  what is deeper than 64 levels (equal values still hash equally); past 64
  levels a comparison or a printout costs about twice its usual time.
- **Host values past a bound** (Rust): `Nat53`/`Int53` are `u64`/`i64`, and
  nothing stops a host from passing a value past 2^53 − 1, which no Lean
  value is. Arithmetic then computes Lean's definition on the value as
  given, exactly, and saturates as `Nat53.ofNat`/`Int53.ofInt` do (never an
  overflow or a panic); comparisons, `min` and `max` see the value as given.
  A search (`find?`, `revFind?`, `Pos.find`) from a position that is not a
  valid one (mid-character, or past the end), which only a host passing a
  bare `Nat` can make, finds nothing, as Lean's searches from a
  `String.Pos.Raw` do. Both are checked in Rust only (tests/rs, audit/rs/pos).
- **Rust's `==`, `Ord`, `Hash` and `Default`** follow the Lean type's
  instances: derived field by field when the instance is derived (or there
  is none), else calling the hand-written `BEq`, `Ord`, `Hashable`,
  `Inhabited` (audit/rs R8). Rust's `Ord` must agree with `==`, which Lean
  does not promise: a hand-written `compare` (or a derived one over a
  hand-written `==`) is the type's `Ord` only when a `Std.LawfulBEqOrd`
  instance (or `Std.LawfulEqOrd`, with `LawfulBEq` for a hand-written
  `==`) proves it agrees; otherwise the type has no `Ord`, and
  `lean_compare` is Lean's `compare`: `xs.sort_by(T::lean_compare)` sorts
  as Lean's stable sorts do (Fixtures/LeanCompare.lean). Rust's `sort` may
  panic on a `compare` that is not a total order, where Lean's gives some
  order. Where a trait cannot be consistent it is missing, so host code
  that needs it does not compile: no `Ord` for a type with a hand-written
  `BEq` and no `Ord`; no `Hash` for one whose `Hashable` is missing or uses
  what leanto does not translate (`hash` of a `String`); none of the three
  for a generic type with a hand-written instance (it needs its parameters'
  instances), nor for its copies at an `Option` (`SlotAtOptionT`,
  Fixtures/CopyTraits.lean); and a type that holds a field of such a type
  lacks it too.
- **Function values and codecs are `Send + Sync`** in Rust
  (`Arc<dyn Fn(…) + Send + Sync>`): a generic function that builds or takes
  a closure requires `T: Send + Sync` of its type parameters.
- **`USize`** is Lean's on a 64-bit platform, a `UInt64` in every language
  (wrapping at 2^64; a `USize` field's codec is `UInt64`'s): leanto assumes
  `System.Platform.numBits = 64` (`Fixtures/USizes.lean` checks it), so
  code that relies on a 32-bit `USize` gets 64-bit results. `USize.size`
  (which reads the platform at run time) is not supported. The index of a
  `for` loop over an array, which Lean makes a `USize`, stays a `Nat` in
  the generated code (it never wraps: it is below the array's size), so
  loops generate the same code as before.
- **Maps from host code (TypeScript):** a map or set parameter is an
  `rt.HashMap<K, V>`, which only generated code and `rt.mapOf`,
  `rt.mapOfList` and `rt.setOfList` make: a host `new Map(...)` does not
  type-check, and with structure or pair keys a lookup throws a
  `TypeError` (a host `Map` compares object keys by identity). Keys compare
  by their type's declared fields (a generated hash and `==` per key type),
  so a key object with an extra property, which TypeScript's structural
  typing allows without a cast, is the same key, as Lean's `==` says. One
  case is refused rather than guessed at: a map the host built with
  `rt.mapOf` that holds two keys differing only in extra properties (one
  key to Lean, two entries to the host) throws a `TypeError` when generated
  code first uses it, since nothing says which value Lean would keep.
- **Host values at the boundary (TypeScript):** every `@[leanto]` function
  checks its arguments on entry and throws a `TypeError` or `RangeError`
  naming the argument and path (`leanto: o.first.qty: expected a natural
  number, got -4`) for a value no Lean value is like: a `number` where a
  `bigint` is expected, a negative `Nat`, an out-of-range `UIntN` or
  `Fin n`, a string with a lone surrogate, an unknown union or enum tag, a
  missing field. By default the check is O(1) per argument: it covers
  fields of structures (nested ones too), options, pairs and union
  payloads, but not the elements of lists, arrays and maps nor the
  recursive parts of recursive types, which would cost a walk over the
  value on every call. `rt.setArgChecks("deep")` checks those too (for
  tests and development). Independently, a `match` on a union or enum
  value whose tag is none of its constructors throws a `TypeError`
  (`rt.badTag`) instead of falling through, so an unchecked list element
  with a bad tag is still a named error. What stays unchecked by default
  are scalars inside lists, arrays and maps (a `number` element can then
  throw a plain `TypeError: Cannot mix BigInt` inside, or a negative `Nat`
  element compute a result Lean cannot); decode untrusted JSON with the
  generated codecs, which check everything, or turn on deep checks.
- **Maps in host code (TypeScript):** a map from generated code is not a
  `Map` (`instanceof Map` is false, and it has one own property,
  `contents`). `assert.deepStrictEqual` compares two by their entries, but
  `structuredClone` throws a `DataCloneError` (clone `rt.toMap(m)`), and
  `JSON.stringify` throws on `bigint` keys or values, as for any `bigint`
  (encode with the generated codecs) ([typescript.md](typescript.md)).
- **Library functions real code meets often that are rejected** (with a
  located error, never translated approximately): `Nat.gcd`/`lcm`,
  `Nat.log2` (so `Nat.sqrt`), `Nat.pred`, `Int.tdiv`/`tmod`/`fdiv`/`fmod`,
  `Int.shiftRight`, `UInt8.neg`/`log2`, `Array.swap` (so `Array.qsort` and
  `insertIdx`), `Array.pop`, `String.toUpper`/`toLower`/`capitalize`/`map`,
  `String.quote`, an `Option` inside string interpolation (`s!"{some n}"`),
  `Int8`…`Int64`, and `HashMap` keys of type `Option`, `List` or a union.
  (`HashMap.alter` and `modify` work both in folds and inside `for` loops.)
- **Python** (3.12 or later; audit/py/REPORT.md; [guide.md](guide.md#python-values-the-host-makes)):
  - Tree recursion over a recursive type and mutual recursion run as a
    loop past a depth of 200 (Leanto/Machine.lean), so they need no stack.
    Recursion through a lambda stays recursive: such a function calls its
    callbacks from Python, not from C (whose limit is a few thousand), and
    runs with the recursion limit raised to 200,000 (`rt.deep`, restored
    when the last such call returns; importing changes nothing): about
    200,000 levels when each level is one call (`depthVia 199000` runs),
    then a `RecursionError`. `==`, `hash` and `repr` of recursive types are iterative, at
    any depth. The JSON codecs read and write JSON nested deeper than
    Python's `json` goes; values nested deeper than about 35,000 levels
    fail with `DecodeError` ("nested too deeply").
  - Values host code builds are checked where they enter (a dataclass it
    constructs, an argument of a `@[leanto]` function), nested values
    included, and a `dict` is copied into a `PMap`: a value of no Lean type
    is `rt.InvalidValueError`, never a wrong answer. A tuple or `dict` costs
    O(n) per check (tuples of 64 or more elements are remembered once
    checked). Not checked: a map built as `rt.PMap(...)` by hand, and
    values made with `Cls.unchecked(...)` or passed to `f_unchecked`
    (generated code's own entry points), or changed with
    `object.__setattr__`. An invariant no decoder can check (a type with
    no codec) is not checked at construction either.
  - Encoding a `str` with a lone surrogate (`surrogateescape` file names)
    is `rt.InvalidValueError`: a Lean `String` cannot hold one, and the
    decoders reject it too.
- **Go host values** ([guide.md](guide.md#go-values-the-host-makes)):
  enums are sealed structs (no conversion makes a value that is no
  constructor; the zero value is the first constructor); exported
  functions check strings, runes, `nil` unions and `Nat53`/`Int53` in
  their arguments, nested too, and panic with `*rt.InvalidValueError`
  naming the argument, but do not look under a type parameter; the check
  is O(size of the argument) on every call from the host. Slices are
  copied on entry only when the result may keep them. `rt.HashMap` is not
  comparable. Colliding exported names are renamed deterministically
  (`AuditFn`, `Shape_Circle`, `FooBar2` in Lean-name order) with a
  warning. Recursion left on the goroutine's stack continues on a new
  goroutine every 4,096 calls and panics with `*rt.DepthError` past
  `rt.MaxDepth` (1,000,000) instead of ending the process; a chain of
  closures that escaped the calls that made them counts as deep. A chain
  of closures calling closures (no generated function in a cycle, such as
  a continuation built in a loop and then applied) is not counted and can
  still exhaust the stack.

### Ruby

- **Values from host code are checked where they enter**
  ([guide.md](guide.md#ruby-values-the-host-makes)): an `@[leanto]`
  function checks its arguments, and a structure or union value its fields
  when host code builds it (`new`, `[]`, `with`), inside lists, options,
  pairs, `Except` and maps too, with `Fin` bounds, `Vector` sizes and
  invariants (`pos : n > 0`); a `String` or `Char` is converted to UTF-8
  from another encoding or rejected; a function from host code is wrapped
  so that its results are checked. A value Lean would not accept raises
  `Leanto::Rt::InvalidValueError` (an ArgumentError) naming where it is
  (`Line.tags[1]`). Generated code builds values with `lean_new`/
  `lean_with` and calls function bodies in `<Module>::LeanImpl`, unchecked.
  Not checked: values of a type parameter (a generic structure's fields),
  a `PMap` (generated code's own maps), objects made without `new`
  (`allocate`, `Marshal.load`), and the arguments of a `Fin n` parameter
  (its bound is not in the generated signature). A type with an invariant
  no decoder can check (no codec, `--no-codecs`) cannot be built by host
  code: its `new` raises. A list argument costs O(n) per call (about
  0.03 µs an element of numbers or structures, Ruby 3.4). `sig/*.rbs` (RBS) states every type, for
  `rbs`/Steep to check the host code; Steep over the generated code itself
  is not clean, and RuboCop is off for it ([ruby.md](ruby.md#rubocop-and-steep)).
- **Two generated trees in one process** must be generated by the same
  leanto: each ships `runtime.rb`, and loading one that differs from the one
  already loaded raises LoadError (the same file is skipped). Lean's library
  helpers are per tree (`<Module>::LeanLib`). With `--runtime package` both
  use the one gem.
- **A root module named like one of Ruby's** (`Comparable`, `Data`, `Set`,
  `JSON`, …) is refused by `leanto gen --to rb`; `--rb-namespace App::Rules`
  nests the generated modules in one of yours.
- **Ruby's stacks are small and of a fixed size** (set when the process
  starts). Tree recursion over a recursive type and mutual recursion run
  as a loop past a depth of 200 (Leanto/Machine.lean); a function that
  calls itself inside a lambda (recursion over a nested inductive through
  `attach.map`) and the JSON codecs move to a fresh Fiber's stack every 25
  levels (`Leanto::Rt::STACK_LEVELS`), so they reach Lean's depths
  (100,000 levels: about 150 ms and 190 MB). Still on Ruby's stack, with
  SystemStackError at a few thousand levels: mutual recursion through a
  lambda (`f`'s lambda calls `g`, which calls `f`), and Ruby's own
  `==`, `hash` and `inspect` of a deeply nested value. Loops (linear
  recursion included) have no limit.
- **JSON decoding is stricter than the json gem**: duplicate keys,
  comments, escapes JSON does not have (`\x41`, `\U0041`, a stray `\`)
  and `{"ok": …, "error": …}` are `DecodeError`s. A lone surrogate escape
  (`"\ud800"`, `"\udc00"`, `"\ud83d\u0041"`) is one too, reported at `$`
  rather than at the field as TypeScript does.
- **Map reads**: reading the newest version of a map takes no lock (about
  1.0–1.6x a Hash's read; an older version's first read copies it, under
  the lock its line of versions shares).
- Generated constants and codecs are kept per Ractor; values given to a
  Ractor follow Ruby's own sharing rules: `Ractor.make_shareable` works on
  a map (`PMap#freeze` gives it its own frozen entries; updating it then
  copies).

## Performance

Maps and sets update in place in every language, however they are held:
building one with 16,000 inserts takes milliseconds. Arrays and lists
update in place in Rust always, and in TypeScript, Ruby, Python, Java and
Go when nothing else can see the old value (Leanto/Own.lean): a loop's variable, a
`foldl`'s accumulator, a structure's field (at any depth,
`{ s with log := s.log.push e }`, `s.a.b`), and a state threaded through
step functions (`s := step s e`, in a loop or a fold), as long as the old
value is not used afterwards. Functions tagged `@[leanto]` never update
what host code passes them; they copy an array once on entry to a loop that
updates it. In Python an array updated in place is a list, made a tuple
again (O(n), once) wherever other code sees it, so host code still only
ever gets tuples. Lists built with `x :: acc` in a loop or a fold (the
accumulator idiom, also in a fold or loop nested in another onto the
outer one's accumulator, and in a component of a pair accumulator), or by a recursion like `f (x :: xs) = g x :: f xs`, and
strings built with `push` or `++` in a loop or a fold, are linear in every
language. Where the generated code still grows faster than the Lean
(quadratic where Lean is linear), as measured by `bin/test --perf`:

- consing onto a list that is also read in other ways (its head, an
  element), or whose tail is held elsewhere, and `[x] ++ xs`; consing onto
  a list held in a structure field;
- an array update that the analysis cannot prove unique: the old structure
  or array is used after the update, captured by a closure, stored in a
  list or an inductive's constructor, taken apart by a `match`, or passed
  to a function that does not update it in place (or through `apply`, a
  function value); `Array.modify`;
- appending to a string that is also read in other ways (`s.length`);
- taking the tail of a list outside a loop, or `List.drop`, in TypeScript
  and Python;
- `String.length` in a loop, everywhere but Python (Lean stores it);
- string positions in TypeScript, Python and Java on a string other than
  the 4 used last (its UTF-8 copy is made again: O(n); in TypeScript also
  on the first read in each synchronous run of host code);
- in Rust, an array `set` whose index reads the array, and a list tail
  taken in a `match` whose other branch returns the list;
- a state machine host code drives one call at a time (`s = step(s, e)`):
  an exported function never updates its arguments in place, so each call
  copies the arrays it updates, O(n) per call where Lean's own loop is
  O(1). Every language but Rust has consuming entry points (`s =
  stepConsume(s, e)`, `step_consume` in Ruby and Python, O(1) per call),
  which rely on the caller never using a consumed value again: in
  TypeScript and Ruby a development build (`LEANTO_DEV=1`) catches one
  passed to a consuming function again, not other reads of it; Go, Java
  and Python have no such check ([guide.md](guide.md), "Driving a state
  machine from host code"). Rust takes arguments by value, so its `step`
  consumes already. Go still checks each argument on entry, O(n) per call
  in the values that need a check (unions, strings), allocating nothing.

[costs.md](costs.md) has every operation's cost in each language;
[findings.md](findings.md) the measurements.

## Tooling

Workflow trace recorders are generated for TypeScript only; Ruby and Python
hosts record traces with the generated codecs (a few lines,
apps/refund/host/). `leanto replay` needs `Leanto.EncodeJson` and
`Leanto.DecodeJson` for the workflow's types, and `DecodeJson` cannot be
derived for a type with a proof field (`Nat53`, a structure with an
invariant).

Generated Java needs Java 21 or later (record patterns in `switch`,
`List.getFirst`/`reversed`); bin/test compiles it with `javac --release 21`.

Not yet: runtimes on package registries (npm, crates.io, PyPI, RubyGems,
Maven Central), and more than one `--to` per `leanto gen` run. Every
runtime is a file written next to the generated code by default; with
`--runtime package` it is installed straight from the GitHub repository at
the release tag ([guide.md](guide.md#install-the-runtime)), from 0.3.0 on
(the tag `v0.2.0` predates that layout).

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
