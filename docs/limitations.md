[← README](../README.md)

# What doesn't work yet

leanto rejects anything it can't translate faithfully, with an error at the
Lean line that uses it. On the [corpus](../corpus/REPORT.md), 167 of 170
programs translate; the other 3 hit the first item below.

## Not supported

- **Iterating a `HashMap`/`HashSet` in Lean's order** (`toList`, `fold`,
  `keys`, `for` over a map; 3 corpus programs). Lean's order comes from its
  hash table layout and insertion history, which host maps don't reproduce.
  - Membership, insertion, removal, size, `∪`, `∩`, `\`, `filter`, `all`,
    `any`, `==`, `ofList` and `insertMany` work.
  - `toList`, `keys` and `values` are allowed when the result only reaches
    code that ignores order (`HashSet.ofList (s.toList.map f)`, `any`,
    `length`).
  - Keys can be pairs, structures and enums whose `BEq` is equality by
    value, either derived or from `deriving DecidableEq`. Generated maps
    compare keys field by field, so a hand-written `BEq` on a key type is
    rejected, wherever the table lives.
  - To iterate in a deterministic order, keep a list of the keys next to
    the map, or use `Std.TreeMap`/`Std.TreeSet` (below), which iterate in
    key order in every language.
- **Ordered maps (`Std.TreeMap`, `Std.TreeSet`) beyond the supported
  subset** (docs/design.md §3.3.1). Each unsupported use is a located error
  that names it.
  - Keys must be `Nat`, `Int`, `String`, `Char`, `Bool` or `UIntN`,
    compared by the builtin `compare` (the default comparator). A
    hand-written comparator, `lexOrd`, a user `Ord` instance or
    `deriving Ord` is refused.
  - Pair, `Option`, `List` and structure keys are refused too. Lean has no
    default `Ord` for pairs; the others are not supported yet.
  - Not supported yet: `get!`/`m[k]!` (use `getD` or `get?`), `==`,
    `union`, `inter`, `diff`, `map`, `alter`, `modify`, `insertIfNew`,
    `insertMany`, `minEntry?`, `maxEntry?`, `toArray` and `keysArray`.
  - A map whose values are `Option`s or `Unit` is refused
    (`TreeMap String (Option Nat)`), because the value `none` and an absent
    key have the same representation in the generated code.
- **`IO` and `partial` definitions.** Effects belong in your app, and
  leanto can prove nothing about a `partial` function.

  `Float` (IEEE-754 binary64) is supported and matches Lean on the edge
  cases: NaN, ±Inf, ±0, ties-to-even rounding, division by zero,
  `Float.toString`, and the truncating `toUInt8`..`toUInt64`. `Float32` is
  not supported. One caveat: `Float.pow` uses the host's `pow` (its libm),
  which is not bit-identical across platforms (`docs/findings.md`, the
  `pow` note). The replay suite pins `pow`'s special values and
  reproducible cases, but the last ulp can differ between hosts.
- **Types with no constructors** (`inductive Never : Type where`, `Empty`,
  `PEmpty`) used by exported code. No value of such a type exists, and no
  language has a type for one. leanto rejects, with a located error, any
  `@[leanto]` declaration whose parameter or result is empty or contains an
  empty type (`Option Empty`, `List Never`, `Except Empty Nat`, a structure
  field). Use `Unit`, or a type with a constructor. A declared empty type
  that no exported function uses is not an error.
- **Types that depend on values**, other than `Fin n` (a `Nat`) and
  `Vector α n` (an array): `structure Sized (n : Nat)` is rejected.
- **Lean's iterators (`Std.Iter`)**, except a split taken as a list.
  `(s.split ',').toList` and `toArray` work, but a `for` loop over
  `s.split ','`, `(s.split p).map f`, `s.positions` and `s.chars` are
  rejected. Take the list and loop over it, or use `s.toList`.
- **A `String.Slice`'s underlying string and its bounds in it**
  (`sl.str`, `sl.startInclusive`, `sl.endExclusive`, `p.str` for a slice
  position), where Lean's compiler has not already computed them. A slice
  is represented by its contents alone. Positions within the slice work.
- **`for` over a `Subarray`** (`for x in arr[a:b]`): loop over
  `arr.extract a b` instead. `for` over an `Array` works.
- **`Array` library functions written over a monad** (`Id`) that leanto
  has no mapping for, among them `filterMap`, `partition`, `zipWith` and
  `count`. The error names the function and the workaround: use the `List`
  version (`(xs.toList.filterMap f).toArray`). This costs nothing, since a
  `List` and an `Array` are the same value in generated code. `map`,
  `filter`, `foldl`, `foldr`, `any`, `all`, `find?`, `findSome?`,
  `findRev?`, `findSomeRev?`, `findIdx?`, `contains`, `mapIdx` and
  `zipIdx` work.
- **Modules whose names differ only in case** (`App.Util` and `App.util`).
  Java packages are lowercase and Rust and Python modules are snake_case, so
  both would become one file. `leanto gen` stops with an error naming both
  modules. It does this for any language where the two output paths would
  be equal, or equal except for case (one file on macOS and Windows).
  Rename one.
- **`sorry`, user `@[implemented_by]`, and unproved user `@[csimp]`
  lemmas** behind exported code. Each is a located error naming the
  declaration.
  - A `sorry`, even in a proof (`Nat53.mk n (by sorry)`), lets a value
    break its type.
  - `@[implemented_by g]` on your `f` means Lean runs `g` while your proofs
    are about `f`.
  - A `@[csimp]` lemma proved with `sorry` or a non-standard axiom changes
    the compiled code without any check.

  A `@[csimp]` lemma proved with the standard axioms is fine.
- **Polymorphic recursion through `Option`**: a function that calls
  itself at a deeper `Option` (`f n (some a)` inside `f : Nat → α → Nat`).
  TypeScript, Ruby and Python need a copy of generic code for each depth of
  nested `Option` (below), so leanto stops at 8 and reports the call.

## Works, with caveats

- **Strings** support whole-string operations (`toList`, `String.mk`,
  `push`, `splitOn`, `Char` as a code point in every language), plus
  Lean's slicing and pattern functions with a `Char`, `Char → Bool` or
  `String` pattern: `take`, `drop`, `takeEnd`, `dropEnd`, the `While`
  forms, `dropPrefix?`, `dropSuffix?`, `trimAscii`, `startsWith`,
  `endsWith`, `isPrefixOf`, `contains`, `any`, `all`, `replace`. A
  `String.Slice` is represented by its contents.
- **String positions** are UTF-8 byte offsets in every language, as in
  Lean, and give Lean's results at any offset (mid-character, past the
  end). This covers `String.Pos` and `String.Slice.Pos` (`startPos`,
  `endPos`, `get`, `get?`, `next`, `prev`, `pos?`, `sliceFrom`, `extract`,
  comparisons), `String.Pos.Raw` and its arithmetic, `find?`, `find`,
  `revFind?`, `Pos.find`, `split`/`splitInclusive` (as a list), the legacy
  `String.Iterator`, `splitToList` and `Substring.Raw`. Lean 4.36 has no
  `String.posOf` (use `s.find c`). Panics (`get!` at the end, `pos!`
  mid-character) print the message from leanto's definition
  (`Leanto.Impl`), not Lean's, and continue with the same value.
- **Recursion depth:** generated code recurses where Lean recurses: each
  function is a plain translation of its IR, with one rewrite. A direct
  self call in tail position becomes a loop (Leanto/TailLoop.lean, proved
  against the IR evaluator in Correctness/Passes/TailLoop.lean), and Lean's
  own `for` and `while` loops stay loops. Every other recursion (`l.size +
  r.size`, `x :: go xs`, `isEven`/`isOdd`, a call inside a lambda) uses one
  host stack frame or more per level, so it reaches the host's stack limit
  where Lean, with its larger stack, may not. leanto is for small
  functions over modest data; it never changes a process's stack size or
  recursion limit. Past the limit:
  - **TypeScript, Python, Java, Ruby:** the exported function host code
    called throws a leanto error that names it, never a bare overflow:
    `leanto: recursion too deep in <fn> (stack limit of <language>; see
    docs/limitations.md, "Recursion depth")`. It is
    `rt.RecursionTooDeepError` in TypeScript (the `RangeError` is its
    `cause`), `RecursionTooDeepError` in Python (a `RecursionError`),
    `Rt.RecursionTooDeepException` in Java (a `RuntimeException`, the
    `StackOverflowError` its cause) and `Leanto::Rt::RecursionTooDeepError`
    in Ruby (rescued from `SystemStackError`); each has the function's name
    (`fn`). The limits: Node's default stack (about 1 MB), Python's
    recursion limit (1,000 frames by default), the calling thread's stack
    in Java (`-Xss`, 512 KB to 1 MB by default), Ruby's VM stack (about
    1 MB, `RUBY_THREAD_VM_STACK_SIZE`). In the test suite, linear
    recursions 20,000 deep and tree recursions 100,000 deep pass Ruby's
    limit and some of them Java's (tests/*/cases*, `TOO_DEEP`).
  - **Go and Rust:** an overflow is fatal and cannot be caught: Go stops
    the process (`goroutine stack exceeds 1000000000-byte limit`; Go's
    stacks grow to 1 GB, so the test suite's depths all run), and Rust
    aborts (`thread '…' has overflowed its stack`; 8 MB for the main
    thread, 2 MB for others by default). Run deep work on a thread with a
    bigger stack (`std::thread::Builder::stack_size` in Rust).

  To run deeper, write the function with an accumulator so its self call
  is in tail position, or as a `for` loop; both are loops in every
  language.

  In Rust, recursive fields are `rt::Rec`s, so cloning a deep tree is a
  reference count, and dropping, comparing, hashing, printing and encoding
  one never overflows the stack ("Deep values in Rust" below).

  A tail recursion (or a `for` loop) whose closures capture its parameters
  stays a recursion in TypeScript, Python, Java and Go, because their
  closures would see the loop's later values. Rust runs it as a loop, since
  its closures capture a clone (`Leanto.IR.tailLoops`, audit/rs R5). So
  does Ruby, which copies the captured parameters into fresh locals on each
  iteration (`loop do`, audit/rb #7).

  In Java, the record methods host code calls (`equals`, `hashCode`,
  `toString`, a `HashSet` of values) are loops on recursive types
  (`Rt.Deep`), so they never overflow, at any depth or stack size. The
  JSON codecs move a deep value to a thread of their own (below).
- **JSON nesting:** decoders never overflow the stack on deep JSON. Past a
  limit they throw their `DecodeError`. Lean has no limit. Per language:
  - TypeScript: none (a work stack once the call stack runs out;
    `rt.stringifyJson` for the text, docs/typescript.md).
  - Python: about 35,000 levels (`nested too deeply`, never a
    `RecursionError`).
  - Ruby: 100,000 (`MAX_NESTING`). The decoders and encoders move to a
    fresh Fiber's stack every 25 levels, so only the json gem's parser can
    run out of stack first: at about 65,000 levels on the main thread, and
    fewer on another thread or Fiber. That is also a `DecodeError`.
  - Go: 100,000 (`rt.MaxJSONDepth`).
  - Rust: none (the parser and the decoders nest on the heap: "Deep values
    in Rust" below).
  - Java: 100,000 arrays and objects (`$: nested too deeply (more than
    100000 arrays and objects)`); the system property `leanto.maxJsonDepth`
    changes it. The parser is a loop. A document nested more than 200
    levels is decoded on a thread with a 1 GiB stack, whatever the
    caller's stack, and so is a recursive value encoded more than 200
    levels deep. The stack is reserved and used as needed (about 300 MB at
    1,000,000 levels). `encode` throws an `IllegalArgumentException` for a
    value whose JSON would nest past the limit, so it never writes what the
    decoders refuse. By default that refuses Lean's `Chain.down 100000`
    (100,001 levels).
- **Nested and mutual inductive types** work: a tree whose nodes hold a
  `List` of children, a JSON-like value nested through `Array` and pairs,
  `mutual` expression and statement types. Structural or mutual recursion,
  `attach` and `for` loops over them work too. Recursion through
  `attach.map` and other lambdas uses the host's stack, as above.
- **Generic code at an `Option` type** works (`lastOf` on a
  `List (Option Nat)`, `lastOf (α := Option β)` inside generic code over
  `β`, a structure with a field `Option α` at `α := Option _`). In
  TypeScript, Ruby and Python, `none` is `null`, and `some (some x)` must
  stay distinct from `some none`. So leanto generates a copy of the code at
  the argument's shape (`lastOf_at_OptionT<T>`, `Holder_at_OptionT<T>`;
  design.md §3.3) and uses it in all six languages. The copies are the
  public names when a signature shows them (`mkHolder` returns a
  `Holder_at_OptionT<bigint>`).

  Host code must not instantiate a generic `@[leanto]` function's own type
  parameter with a nullable type itself. In TypeScript
  `lastOf<bigint | null>([null])` returns `null` where Lean returns
  `some none`. Call it at a non-`Option` type, or export a function at the
  concrete `Option` type, which leanto then copies.
- **Java lists and maps from host code** are copied when a `@[leanto]`
  function or a record constructor receives a mutable one (`ArrayList`,
  `HashMap`, `LinkedList`; O(n)), so later host changes cannot reach a Lean
  value. Immutable JDK collections are checked and wrapped once (O(n) once,
  then O(1)). Lists that leanto built are kept as they are (guide.md,
  "Lists and maps your code passes in"). A value at a type parameter
  (`Box<A>`'s field, `firstOf<A, B>(Pair<A, B>)`) is copied according to
  its run-time class (`Rt.inAny`: lists, maps, options, pairs, at any
  depth). Lists returned by a host function value are not covered: the host
  must not change those afterwards.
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

  `leanto gen` refuses to write codecs, and reports where, when a decoder
  cannot check one of these:
  - the proposition is not decidable (`∃ k, n = 2 * k`), or `decide` of it
    does not translate;
  - a bound inside another type is not a number (`List (Fin len)`);
  - a subtype or `String.Pos` is inside another type.

  In that case, generate with `--no-codecs`, decode into a type without the
  refinement, and build values with a function that checks it. Values built
  by generated code always satisfy these checks. Host code that builds a
  record or object directly (not through a decoder) is not checked.
- **Values host code passes in must be in their Lean type.** Lean's types
  promise more than the host's: a `Nat` is never negative, a `UInt8` is
  below 256, a `Char` is not a surrogate, a `String` is valid UTF-8, a
  `Fin 3` is below 3, nothing is null.

  Java checks this. An exported function's public entry checks its
  arguments, and a public record checks its components, at any depth of
  lists, arrays, options, pairs, `Except` and maps. A bad value throws an
  `IllegalArgumentException` (or a `NullPointerException` for null) that
  names the function and argument, or the record field, and the path
  inside it:
  `Fixtures.JavaHost.nestedSum argument #1 xs[_].some.1: -3 is not a Nat`.
  Generated code calls the unchecked body (`natFact_unchecked`), so
  recursion and internal calls pay nothing. Records built by generated
  code check O(1) per field (lists leanto built and recently checked
  strings are not scanned again). On Paxos and the scaling benchmarks the
  cost is within a few percent (docs/costs.md).

  Not checked in Java:
  - proof fields and invariants of structures (`decide` of them runs only
    in the decoders);
  - a `Fin n` function parameter (its bound is not in the IR);
  - the scalars inside a value of a type parameter (a host-built
    `Box<BigInteger>` passed where a `Box Nat` is expected, since Java
    erases the argument);
  - the results of host function values.

  Decode untrusted input with the generated codecs, which check proof
  fields and invariants too.
- **Module names** must stay distinct after each language's renaming. Two
  modules whose names differ only in case or underscores (`HTTPServer`,
  `HttpServer`, `Http_Server`) would share a file. Ruby, Python and Rust
  snake-case each component, and Go lower-cases it. TypeScript and Java
  keep the case, but macOS and Windows file systems do not. Java's `A` and
  `A.A` also collide (both `a/A.java`), as does a top-level module named
  like a runtime file (Ruby's `Runtime`). `leanto gen` rejects these,
  naming both modules; rename one (Leanto/Backend/Paths.lean).
- **Deep values in Rust** can be as deep as memory allows, as in Lean
  (audit/rs R3, R19). A recursive field is an `rt::Rec<T>`, a shared value
  whose clone is a reference count; build one with `Rec::new(v)` or
  `v.into()`. Dropping, `==`, `Ord`, `Hash`, `Debug`, `to_json` and
  `from_json` go at most `rt::DEEP_SEGMENT` (64) recursive fields or
  nested lists deep on the host's stack at a time, then continue from a
  loop. A 1,000,000-link chain does all of these on a 1 MiB thread
  (tests/rs/tests/deep_values.rs).

  JSON text nests without limit. The parser is a loop, `to_json` never
  writes what `from_json` refuses, and deep input costs memory in
  proportion to its length, as wide input does (`rt::MAX_JSON_DEPTH` is
  deprecated). Still on the host's stack: the derived traits of
  `rt::JsonValue` other than `Drop`, and recursion through a type other
  than `Rec` and `List` (a `Map` of trees). `Hash` ignores anything deeper
  than 64 levels (equal values still hash equally). Past 64 levels a
  comparison or a printout takes about twice its usual time.
- **Host values past a bound** (Rust): `Nat53`/`Int53` are `u64`/`i64`, and
  nothing stops a host from passing a value above 2^53 − 1, which no Lean
  value is. Arithmetic then computes Lean's definition exactly on the value
  as given, and saturates as `Nat53.ofNat`/`Int53.ofInt` do, never
  overflowing or panicking. Comparisons, `min` and `max` see the value as
  given. Similarly, a search (`find?`, `revFind?`, `Pos.find`) from an
  invalid position (mid-character, or past the end), which only a host
  passing a bare `Nat` can make, finds nothing, as Lean's searches from a
  `String.Pos.Raw` do. Both are checked in Rust only (tests/rs,
  audit/rs/pos).
- **Rust's `==`, `Ord`, `Hash` and `Default`** follow the Lean type's
  instances. They are derived field by field when the instance is derived
  (or there is none); otherwise they call the hand-written `BEq`, `Ord`,
  `Hashable` or `Inhabited` (audit/rs R8).

  Rust's `Ord` must agree with `==`, which Lean does not promise. A
  hand-written `compare` (or a derived one over a hand-written `==`) is
  the type's `Ord` only when a `Std.LawfulBEqOrd` instance (or
  `Std.LawfulEqOrd`, with `LawfulBEq` for a hand-written `==`) proves that
  they agree. Otherwise the type has no `Ord`, and `lean_compare` is
  Lean's `compare`: `xs.sort_by(T::lean_compare)` sorts as Lean's stable
  sorts do (Fixtures/LeanCompare.lean). Rust's `sort` may panic on a
  `compare` that is not a total order, where Lean's gives some order.

  A trait that cannot be consistent is left out, so host code that needs
  it does not compile:
  - no `Ord` for a type with a hand-written `BEq` and no `Ord`;
  - no `Hash` for a type whose `Hashable` is missing or uses something
    leanto does not translate (`hash` of a `String`);
  - none of the three for a generic type with a hand-written instance (it
    needs its parameters' instances), nor for its copies at an `Option`
    (`SlotAtOptionT`, Fixtures/CopyTraits.lean).

  A type that holds a field of such a type lacks the trait too.
- **Function values and codecs are `Send + Sync`** in Rust
  (`Arc<dyn Fn(…) + Send + Sync>`): a generic function that builds or takes
  a closure requires `T: Send + Sync` of its type parameters.
- **`USize`** is Lean's on a 64-bit platform: a `UInt64` in every language,
  wrapping at 2^64, and a `USize` field's codec is `UInt64`'s. leanto
  assumes `System.Platform.numBits = 64` (`Fixtures/USizes.lean` checks
  it), so code that relies on a 32-bit `USize` gets 64-bit results.
  `USize.size`, which reads the platform at run time, is not supported. The
  index of a `for` loop over an array, which Lean makes a `USize`, stays a
  `Nat` in the generated code. It never wraps, since it is below the
  array's size.
- **Maps from host code (TypeScript):** a map or set parameter is an
  `rt.HashMap<K, V>`, which only generated code and `rt.mapOf`,
  `rt.mapOfList` and `rt.setOfList` create. A host `new Map(...)` does not
  type-check, and with structure or pair keys a lookup throws a
  `TypeError`, because a host `Map` compares object keys by identity. Keys
  compare by their type's declared fields, with a generated hash and `==`
  per key type. So a key object with an extra property, which TypeScript's
  structural typing allows without a cast, is the same key, as Lean's `==`
  says. One case is refused: if a map the host built with `rt.mapOf` holds
  two keys that differ only in extra properties (one key to Lean, two
  entries to the host), generated code throws a `TypeError` when it first
  uses the map, since nothing says which value Lean would keep.
- **Host values at the boundary (TypeScript):** every `@[leanto]` function
  checks its arguments on entry. For a value no Lean value is like, it
  throws a `TypeError` or `RangeError` naming the argument and path
  (`leanto: o.first.qty: expected a natural number, got -4`). That covers a
  `number` where a `bigint` is expected, a negative `Nat`, an out-of-range
  `UIntN` or `Fin n`, a string with a lone surrogate, an unknown union or
  enum tag, and a missing field.

  By default the check is O(1) per argument. It covers fields of
  structures (nested ones too), options, pairs and union payloads. It skips
  the elements of lists, arrays and maps and the recursive parts of
  recursive types, which would cost a walk over the value on every call.
  `rt.setArgChecks("deep")` checks those too (for tests and development).
  Separately, a `match` on a union or enum value whose tag is none of its
  constructors throws a `TypeError` (`rt.badTag`) instead of falling
  through, so an unchecked list element with a bad tag still gives a named
  error.

  Scalars inside lists, arrays and maps stay unchecked by default. A
  `number` element can then throw a plain `TypeError: Cannot mix BigInt`
  from inside, and a negative `Nat` element can compute a result Lean
  cannot. Decode untrusted JSON with the generated codecs, which check
  everything, or turn on deep checks.
- **Maps in host code (TypeScript):** a map from generated code is not a
  `Map`: `instanceof Map` is false, and it has one own property,
  `contents`. `assert.deepStrictEqual` compares two by their entries, but
  `structuredClone` throws a `DataCloneError` (clone `rt.toMap(m)`), and
  `JSON.stringify` throws on `bigint` keys or values, as for any `bigint`
  (encode with the generated codecs) ([typescript.md](typescript.md)).
- **Library functions that real code often uses and that are rejected**,
  each with a located error: `Nat.gcd`/`lcm`, `Nat.log2` (so `Nat.sqrt`),
  `Nat.pred`, `Int.tdiv`/`tmod`/`fdiv`/`fmod`, `Int.shiftRight`,
  `UInt8.neg`/`log2`, `Array.swap` (so `Array.qsort` and `insertIdx`),
  `Array.pop`, `String.toUpper`/`toLower`/`capitalize`/`map`,
  `String.quote`, an `Option` inside string interpolation
  (`s!"{some n}"`), `Int8`…`Int64`, and `HashMap` keys of type `Option`,
  `List` or a union. (`HashMap.alter` and `modify` work both in folds and
  inside `for` loops.)
- **Python** (3.12 or later; audit/py/REPORT.md; [guide.md](guide.md#python-values-the-host-makes)):
  - Recursion runs at Python's own recursion limit, which leanto does not
    raise ("Recursion depth" above): past it, an exported function raises
    `RecursionTooDeepError`. `==`, `hash` and
    `repr` of recursive types are iterative, at any depth. The JSON codecs
    read and write JSON nested deeper than Python's `json` can; values
    nested deeper than about 35,000 levels fail with `DecodeError`
    ("nested too deeply").
  - Values host code builds are checked where they enter (a dataclass it
    constructs, an argument of a `@[leanto]` function), nested values
    included, and a `dict` is copied into a `PMap`. A value of no Lean type
    raises `rt.InvalidValueError`, never a wrong answer. A tuple or `dict`
    costs O(n) per check (tuples of 64 or more elements are remembered once
    checked). Not checked: a map built by hand as `rt.PMap(...)`; values
    made with `Cls.unchecked(...)` or passed to `f_unchecked` (generated
    code's own entry points); values changed with `object.__setattr__`.
    An invariant no decoder can check (a type with no codec) is not
    checked at construction either.
  - Encoding a `str` with a lone surrogate (`surrogateescape` file names)
    raises `rt.InvalidValueError`: a Lean `String` cannot hold one, and the
    decoders reject it too.
- **Go host values** ([guide.md](guide.md#go-values-the-host-makes)):
  - Enums are sealed structs. No conversion can make a value that is not a
    constructor, and the zero value is the first constructor.
  - Exported functions check strings, runes, `nil` unions and
    `Nat53`/`Int53` in their arguments, nested values included, and panic
    with `*rt.InvalidValueError` naming the argument. They do not look
    under a type parameter. The check costs O(size of the argument) on
    every call from the host.
  - Slices are copied on entry only when the result may keep them.
  - `rt.HashMap` is not comparable.
  - Colliding exported names are renamed deterministically (`AuditFn`,
    `Shape_Circle`, `FooBar2`, in Lean-name order), with a warning.
  - Recursion other than a self tail call runs on the goroutine's stack;
    past Go's limit (1 GB) the process ends ("Recursion depth" above).

### Ruby

- **Values from host code are checked where they enter**
  ([guide.md](guide.md#ruby-values-the-host-makes)). An `@[leanto]`
  function checks its arguments, and a structure or union value checks its
  fields when host code builds it (`new`, `[]`, `with`). The check reaches
  inside lists, options, pairs, `Except` and maps, and covers `Fin` bounds,
  `Vector` sizes and invariants (`pos : n > 0`). A `String` or `Char` in
  another encoding is converted to UTF-8 or rejected. A function from host
  code is wrapped so that its results are checked. A value Lean would not
  accept raises `Leanto::Rt::InvalidValueError` (an ArgumentError) naming
  where it is (`Line.tags[1]`). Generated code builds values with
  `lean_new`/`lean_with` and calls the function bodies in
  `<Module>::LeanImpl`, unchecked.

  Not checked: values of a type parameter (a generic structure's fields),
  a `PMap` (generated code's own maps), objects made without `new`
  (`allocate`, `Marshal.load`), and the arguments of a `Fin n` parameter
  (its bound is not in the generated signature). Host code cannot build a
  type with an invariant that no decoder can check (no codec,
  `--no-codecs`): its `new` raises. A list argument costs O(n) per call (about
  0.03 µs an element of numbers or structures, Ruby 3.4). `sig/*.rbs` (RBS) states every type, for
  `rbs`/Steep to check the host code. Steep over the generated code itself
  is not clean, and RuboCop is off for it
  ([ruby.md](ruby.md#rubocop-and-steep)).
- **Two generated trees in one process** must be generated by the same
  leanto. Each ships `runtime.rb`, and loading one that differs from the
  one already loaded raises LoadError (an identical file is skipped).
  Lean's library helpers are per tree (`<Module>::LeanLib`). With
  `--runtime package` both use the one gem.
- **A root module named like one of Ruby's** (`Comparable`, `Data`, `Set`,
  `JSON`, …) is refused by `leanto gen --to rb`. Use
  `--rb-namespace App::Rules` to nest the generated modules in one of yours.
- **Ruby's stacks are small and of a fixed size** (set when the process
  starts). Recursion other than a self tail call runs on Ruby's stack and
  raises `Leanto::Rt::RecursionTooDeepError` past it ("Recursion depth"
  above). The JSON codecs move to a fresh Fiber's stack every 25 levels
  (`Leanto::Rt::STACK_LEVELS`), so they reach Lean's depths. Ruby's own
  `==`, `hash` and `inspect` of a deeply nested value still raise
  SystemStackError at a few thousand levels. Loops have no limit.
- **JSON decoding is stricter than the json gem**: duplicate keys,
  comments, escapes JSON does not have (`\x41`, `\U0041`, a stray `\`)
  and `{"ok": …, "error": …}` are `DecodeError`s. So is a lone surrogate
  escape (`"\ud800"`, `"\udc00"`, `"\ud83d\u0041"`), reported at `$`
  rather than at the field as TypeScript does.
- **Map reads**: reading the newest version of a map takes no lock (about
  1.0–1.6x a Hash's read). The first read of an older version copies it,
  under the lock shared by its line of versions.
- Generated constants and codecs are kept per Ractor. Values given to a
  Ractor follow Ruby's own sharing rules. `Ractor.make_shareable` works on
  a map: `PMap#freeze` gives it its own frozen entries, and updating it
  afterwards copies.

### API JSON (`--json api`)

- Only `--runtime file` is supported: the API helpers are part of the
  runtime text that `--runtime package` does not write, so the generator
  refuses the combination with a located error.
- Ruby: a `--json api` library and a canonical library of the same leanto
  cannot be loaded in one process. The runtime's source-hash guard compares
  the whole file, and the API block makes the two differ. Load one kind per
  process until the guard is changed (an open question; see
  [the proposal](proposals/api-json.md)).
- Nesting depth: the API decoders' depth limits are not yet compared with
  the canonical decoders' or with Lean's in every language; a deeply nested
  value may fail in one and not the other. TypeScript's API decoder fails
  at about 2,500 levels with a `RangeError` rather than a `DecodeError`
  (`JSON.parse`'s reviver recurses); Python's and Ruby's limits are lower
  than Lean's 100,000.
- Error text is not yet Lean's word for word everywhere: shape errors of
  pairs, maps and sets (`expected an array of 2 elements` in Lean, `a pair
  (…)` or `a [key, value] pair` in the languages; the path and wording of a
  duplicate key or element), the offset of `exponent too large` (Lean
  counts UTF-8 bytes, the languages characters), where a long string in a
  message is cut (Lean by code points, the languages by UTF-16 units), and
  malformed JSON (each language's parser's own words; TypeScript throws a
  `SyntaxError`). Which values are accepted, and every number error, are
  Lean's; the cases are in `tests/vectors/ApiCodecs.lean`.
- `Std.HashMap String Unit`: Lean encodes it as an object
  (`{"k": null}`), but the generated code treats it as a `HashSet String`
  (an array). Use `Std.HashSet String` in an API type.
- Lean's parser caps a positive exponent at 100000 and turns a lone
  surrogate into U+FFFD. The API decoders in all six languages do the same
  (the exponent case is refused with Lean's `offset N: exponent too
  large`), covered by the cases in `tests/vectors/ApiCodecs.lean`.

## Performance

Maps and sets update in place in every language, however they are held:
building one with 16,000 inserts takes milliseconds.

Arrays and lists always update in place in Rust. In TypeScript, Ruby,
Python, Java and Go they update in place when no other code can see the
old value (Leanto/Own.lean). That covers a loop's variable, a `foldl`'s
accumulator, a structure's field at any depth
(`{ s with log := s.log.push e }`, `s.a.b`), and a state threaded through
step functions (`s := step s e`, in a loop or a fold), as long as the old
value is not used afterwards. Functions tagged `@[leanto]` never update
what host code passes them; they copy an array once on entry to a loop
that updates it. In Python an array updated in place is a list, which
becomes a tuple again (O(n), once) wherever other code sees it, so host
code only ever gets tuples.

These are linear in every language:

- lists built with `x :: acc` in a loop or a fold (the accumulator idiom),
  including from a fold or loop nested in another onto the outer one's
  accumulator, and in a component of a pair accumulator;
- lists built by a recursion like `f (x :: xs) = g x :: f xs`;
- strings built with `push` or `++` in a loop or a fold.

The generated code still grows faster than the Lean (quadratic where Lean
is linear), as measured by `bin/test --perf`, in these cases:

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
- a state machine that host code drives one call at a time
  (`s = step(s, e)`). An exported function never updates its arguments in
  place, so each call copies the arrays it updates: O(n) per call where
  Lean's own loop is O(1). Every language but Rust has consuming entry
  points (`s = stepConsume(s, e)`, `step_consume` in Ruby and Python, O(1)
  per call), which rely on the caller never using a consumed value again.
  In TypeScript and Ruby a development build (`LEANTO_DEV=1`) catches a
  consumed value passed to a consuming function again, but not other reads
  of it; Go, Java and Python have no such check ([guide.md](guide.md),
  "Driving a state machine from host code"). Rust takes arguments by
  value, so its `step` already consumes. Go still checks each argument on
  entry, O(n) per call in the values that need a check (unions, strings),
  allocating nothing.

[costs.md](costs.md) has every operation's cost in each language, and
[findings.md](findings.md) has the measurements.

## Tooling

Workflow trace recorders are generated in all six languages
(docs/workflows.md). `leanto replay` needs `Leanto.EncodeJson` and
`Leanto.DecodeJson` for the workflow's types, and `DecodeJson` cannot be
derived for a type with a proof field (`Nat53`, a structure with an
invariant).

`leanto vectors` draws arguments independently, so two arguments of one
type are almost never equal (the `a == b` branch of a two-argument function
goes untested), and its strings are short and use a small alphabet without
`,`, `:`, `-`, `+`, `.` or `/` (a `splitOn` or `toInt?` on a drawn string
only sees the case with no separator or sign). Add hand-picked vectors for
those.

A contract's `tested only` means the spec is marked `@[leanto_unproved]`,
not that a test exists. Java contract blocks are not HTML-escaped, so
`javadoc` with doclint may reject `<` or `→` in a spec's text (`javac` does
not).

Generated Java needs Java 21 or later (record patterns in `switch`,
`List.getFirst`/`reversed`); bin/test compiles it with `javac --release 21`.

Runtimes on package registries: TypeScript on npm (`@leanto/runtime`) and,
from 0.7.0 on, Rust on crates.io (`leanto-runtime`). Python (PyPI) and Ruby
(RubyGems) are packaged but not yet published, and Maven Central is not
supported yet. Also not supported: more than one `--to` per `leanto gen` run.
By default each runtime is a file written next to the generated code; with
`--runtime package` it is installed straight from the GitHub repository at
the release tag ([guide.md](guide.md#install-the-runtime)), from 0.3.0 on
(the tag `v0.2.0` predates that layout).

## The explorer

`leanto explore` (docs/guide.md, "Exploring your own state machines")
checks within small bounds, not every case:

- **Safety only.** Properties are about states and single steps, and
  `.reachable` asks for one run reaching a state. "Eventually" and
  fairness (liveness) are not checked.
- **Interpreted.** `leanto explore` runs your model in Lean's
  interpreter, about 30 times slower than compiled code (thousands of
  states per second). Compile your own explorer for millions of states.
- **Bounds are `Nat`s.** A configuration structure's fields must all be
  `Nat` with defaults; a `Bool` switch is a `Nat` read as 0 or 1.
- **Fingerprints.** States are told apart by a 64-bit fingerprint of the
  model's own `Hashable` unless you pass `--exact`. A random hash gives
  about states² / 2⁶⁵ expected collisions, but a coarse instance (one that
  hashes only some fields, or a `Nat` above 2⁶⁴) merges distinct states and
  can hide a violation. `--record` always explores exactly, so a contract's
  "every reachable state" never rests on a fingerprint.
- **Symmetry.** Your `canon` must map equivalent states to one
  representative. `--no-symmetry` checks that the answer is the same
  without it.
- **One worker.** The search runs on one core, and `--timeout` is checked
  every 1024 states.
