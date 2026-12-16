[← README](../README.md) · [design](design.md) · [findings](findings.md)

# What each operation costs

leanto translates control flow one for one: a Lean loop is a loop, a
recursive call a call, a `match` a `match`. Generated code can therefore
only grow faster than Lean in one way: an operation costing more in the
host than in Lean. Those operations are a closed set, the IR's primitives
(`.prim` in Leanto/IR.lean, produced by Leanto/Lower/ and the IR
passes) and a few shapes the printers emit themselves (Patterns, below).
This file lists all of them with their cost in Lean and in each language.

Two checks keep it true:

- **Complete** (`bin/test`, tests/perf/check_costs.py): every primitive
  the compiler produces or a printer matches on has exactly one row, and
  every row's primitive still exists. A new primitive fails the build until
  its costs are written down here.
- **Measured** (`bin/test --perf`, tests/perf/): each benchmark named in the
  last column (Fixtures/Perf.lean) runs at n = 2,000 … 16,000 in Lean and
  in every language; tests/perf/compare.py fits how its time grows (the
  exponent of n: 1 linear, 2 quadratic) and fails when a language grows in
  a higher class than Lean where the row does not say so, or does not
  where it says so. The
  "Worse than Lean" column is that expectation: fixing a row means
  changing its cell, and the benchmark then proves the fix.

**Constant factors.** The asymptotic costs below hide one large constant:
`Nat` and `Int` are arbitrary-precision in every language, and Java's
`BigInteger` allocates on every operation where Lean computes on unboxed
small numbers (Go and Rust have a 64-bit fast path; the other languages
were not measured). Measured (audit/java, `Probe/Bench.lean`,
best of 3): Collatz step counts for 1..10⁶ in `Nat` take 580 ms in compiled
Lean and 6.7 s in Java (11.5×); in `UInt64` with a `Nat` fuel counter, 149
ms and 2.1 s. Java's `Nat` division and modulo compute on `long`s when both
operands fit (`BigInteger.mod` allocates a `MutableBigInteger` per call),
which takes the Collatz count to 6.3–6.6 s (`Fixtures/JavaHost.lean`
`collatz`, best of 5); the rest is one `BigInteger` allocation per
operation, which only another representation of `Nat` (a `long` until it
overflows, a different public type) would remove. In a hot arithmetic loop whose values fit, use `UInt64`,
`Nat53` or `Int53` (`Leanto.Nat53`: the host's plain number, a `long` in
Java) and keep `Nat` for values that can grow.

Notation: n is the size of the list, array, map or string; k an index or
count argument; m the size of the second operand. Lean's costs assume its
reference counting: an update is in place when nothing else holds the value
("unique") and copies otherwise ("shared"). Arbitrary-precision numbers
cost O(digits) per operation everywhere; "O(1)" below means on numbers that
fit a machine word. Converting a big number to or from decimal (`nat_repr`,
`int_repr`, the JSON codecs) is subquadratic in every language (a million
digits in under 2 s). A `(log n)` entry is worse by a logarithmic factor only,
which the benchmarks cannot resolve.

Constant factors are not in the tables. One worth knowing: values are
immutable in every language, so each arithmetic operation on a big number
allocates its result, where mutable code (`z.Add(z, x)` in Go) can reuse
one. Go's `rt.Nat` and `rt.Int` keep the `big.Word` memory of a value of
2^64 or more in a string (so that `==` and map keys work) and use it
without copying: Fibonacci(20,000) by repeated `Add` (4,000-digit
numbers) costs what `math/big` costs with a new `big.Int` per step, one
allocation per operation, about 13 times the time of `math/big` adding in
place (audit/go G15; in 0.3.0 every operation also copied both operands
and the result, 40 times slower with 1,000 times the allocation).

The JSON codecs are runtime code, not primitives, so they are outside
this table. Go's and Python's decode in time linear in the input whatever
the nesting: a value's JSON path is built only when decoding fails (Python
and Java: a `DecodeError` collects the steps as it unwinds). (Ruby and Rust
still build each level's path eagerly: O(depth²) on deeply nested values,
audit/fuzz FZ-08, FZ-11, FZ-12.) Python fails values nested deeper than
about 35,000 levels with a `DecodeError`; Go rejects nesting deeper than `rt.MaxJSONDepth` (100,000), since
running out of its stack ends the process; so does Java (`leanto.maxJsonDepth`,
100,000), which decodes a document deeper than 200 levels on a thread of its
own with a 1 GiB stack (about 0.5 s for 100,000 levels).

**Python's lists are cons cells** (since 2026-12-16, branch `proofs-e2e-python`):
inside generated code a `List` is a chain of the runtime's `Cons` cells (a
`__slots__` class, the cheapest immutable cell measured: a plain tuple halves
the build but cannot be told from an array or a pair), an `Array` a tuple.
Measured with tests/py/perf.py on both trees back to back, three runs each,
median, largest size (n = 16,000 unless the benchmark stops earlier), 58
benchmarks: geometric mean **0.96** (new/old). Faster: `consShared` 0.01,
`tailHelper` 0.03, `dropLoop` 0.04, `loopRest` 0.04, `parserRest` 0.04,
`prependLoop` 0.06, `consRec` 0.46, `matchRec` 0.54. Slowest five:
`posFindStr` 30x (building the strings: `String.ofList` of `List.replicate`
and `++` make about three cells per character, where the tuple form
was C-level `("a",) * n`), `listGet` 17x (`xs[i]?` walks the cells, O(k) as in
Lean, where the tuple form indexed in O(1)), `forLet` 4.1x, `strLength` 3.7x,
`forRead` 3.6x (`setField` and `stepLoop` were quadratic, 95x, until an array set under a bounds check stopped being copied into a tuple; now 1.6x and 1.3x). Both above 10x come from the representation itself: a cell
costs about 120 ns to make in CPython 3.12, and a walk is a loop of attribute
reads.

**Java's boundary checks.** An exported function's public entry checks the
arguments host code passes, and a public record its components
(docs/limitations.md, "Values host code passes in"): O(1) per scalar, O(n)
for a list, map or string the first time it comes in (a list leanto built,
or one checked before, is O(1); so is a string checked lately). Calls
inside generated code go to the unchecked body. Measured (best of 25 at
n = 16,000; the same generated code with and without the check lines):
Paxos 200 runs and the scaling benchmarks above 10 ms differ by −6% to +6%,
within the noise of the measurement.

## Primitives

| Primitives | Lean | TS | Ruby | Python | Java | Go | Rust | Worse than Lean | Benchmarks |
|---|---|---|---|---|---|---|---|---|---|
| `nat_{add,sub,mul,div,mod,eq,lt,le,max,min,land,lor,xor,shl,shr}`, `int_{add,sub,mul,div,mod,neg,eq,lt,le,of_nat,to_nat,nat_abs}` | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `nat_pow`, `nat_repr`, `int_repr` | O(digits) | O(digits) | O(digits) | O(digits) | O(digits) | O(digits) | O(digits) | — | |
| `n53_{add,sub,mul,div,mod,min,max,eq,lt,le,lit,of_nat,to_nat,to_i53}`, `i53_{add,sub,mul,div,mod,min,max,neg,eq,lt,le,lit,of_int,of_nat,to_int,to_n53}` | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `uint{8,16,32,64}_{add,sub,mul,div,mod,and,or,xor,shl,shr,not,eq,lt,le,to_nat,of_nat}` | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `{neg,abs,pow,of_int,of_uint,of_bool,to_int,to_uint}` (the names the signed fixed-width printers match on; the arithmetic and comparison ops are those of the `uint{8,16,32,64}_…` row above) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `float_{add,sub,mul,div,neg,eq,lt,le,is_nan,is_inf,is_finite,floor,ceil,round,abs,min,max,sqrt}`, `float_of_bits`, `float_to_bits`, `float_from_uint{8,16,32,64}`, `float_from_int{8,16,32,64}` | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `float_pow` | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `float_of_nat`, `float_of_int` | O(1) on a word, O(digits) on a big one | the same | the same | the same | the same | the same | the same | — | |
| `float_to_uint{8,16,32,64}`, `float_to_int{8,16,32,64}` (truncate toward zero with clamping) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `float_to_string` (C `%f`: six decimals of the exact binary value, ties to even; the runtime computes the decimal expansion exactly) | O(1) in Lean (C `%f`), O(digits) printed in the runtimes (a big value prints hundreds of digits) | the runtimes' | same | same | same | same | same | — | |
| `float_of_scientific` (literals and `Float.ofScientific`; the fast path is one arithmetic op, the slow path a correctly rounded decimal parse) | O(1) fast, O(digits) slow | O(1) fast, O(digits) slow (a parse) | same | same | same | same | same | — | |
| `bool_{and,or,not,eq}`, `char_{eq,lt,le,of_nat,to_nat,val}`, `enum_eq`, `prod_{mk,fst,snd}`, `except_{ok,error}`, `go_{err,is_error,value}`, `panic`, `panic_unless` | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `option_{none,some,some_boxed,is_some,is_none,get_d,get_d_boxed}`, `option_map`, `option_map_boxed_{in,out,both}` | O(1) (+ the function) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `stack_{new,push,top,pop}` (the frames of a recursive function made a loop, Leanto/Unrecurse.lean and Leanto/Machine.lean), `stack_take` (Rust: a top read and popped at once, moved out instead of cloned) | O(1) (the call stack) | O(1), in place | O(1), in place | O(1), in place | O(1), in place | O(1), in place | O(1), in place | — | |
| `string_eq`, `string_lt` | O(n) | O(n) | O(n) | O(n) | O(n) | O(n) | O(n) | — | |
| `string_length` | O(1): the string stores its length | O(n): counts code points | O(n); O(1) for an ASCII-only string | O(1) | O(n) (`codePointCount`); O(1) for a Latin-1 string | O(n) (`RuneCountInString`) | O(n) (`chars().count()`) | TS, Ruby, Java, Go, Rust | `perf.strLength` |
| `string_push` | O(1) unique, O(n) shared | O(1): V8 concatenates lazily | O(n): `+` copies; O(1) in a loop or fold that only appends (a builder, `strbuf_push`) | same | same | same | O(1) when moved, O(n) when cloned | — | `perf.strPush` |
| `string_append` | O(m) unique, O(n + m) shared | O(1) (lazy) | O(n + m); O(m) in a loop or fold that only appends (a builder, `strbuf_append`) | same | same | same | O(m) when moved, O(n + m) when cloned | — | `perf.strAppend` |
| `string_to_list`, `string_of_list`, `string_singleton`, `string_to_utf8`, `string_intercalate`, `string_split_on` | O(n) | O(n) | O(n) | O(n) | O(n) | O(n) | O(n) | — | |
| `string_contains`, `string_replace` | O(n + m) | the host's substring search (O(n + m) typical; worst case not measured) | as TS | as TS | as TS | as TS | as TS | — | |
| `string_utf8_size`, `string_get`, `string_is_valid`, `string_prev`, `string_extract` (positions are UTF-8 byte offsets: design.md §3.4) | O(1); `string_extract` O(e − b) | the same on one of the 4 strings used last; O(n) more for another (its UTF-8 copy, or an ASCII check); TypeScript forgets the copies when the host's synchronous code is done (a microtask) | O(1) (`bytesize`, `getbyte`); O(e − b) (`byteslice`) | for an ASCII string (`isascii`) as Lean; otherwise as TS | as TS | as Lean (the string's own bytes) | as Lean | TS, Python, Java (a string not among the 4 used last) | `perf.posFresh` |
| `string_find`, `string_rev_find` (`String.find?`, `String.find`, `revFind?`, `Pos.find`, `Pos.revFind?` with a `Char` or a predicate) | O(k): the bytes skipped, from the position the search starts at | O(k), and as `string_get` | O(k) (`byteindex`) | O(k), and as `string_get` | as TS | O(k) | O(k) | — | `perf.posFields` |
| `string_find_str` (the same with a string pattern of size m) | O(k + m) | O(k + m): `indexOf` on the UTF-16 string, the start and the match converted between byte offsets and UTF-16 indices; and as `string_get` | O(k + m) (`byteindex`) | O(k + m) (`str.find`, `bytes.find`), and as `string_get` | a byte search, O(k · m) worst case | O(k + m) (`strings.Index`) | O(k + m) (`str::find`) | Java | `perf.posFindStr` |
| `list_nil`, `array_empty` | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `list_cons` | O(1) | O(1): a cons cell (runtime.ts, "Lists and options") | O(n): a new array; O(1) in a loop or fold that only conses (a reversed builder, `list_rev_own`) | O(1): a cons cell (runtime/py, "Lists and options") | O(n): a new array; O(1) in a loop or fold that only conses (a reversed builder, `list_rev_own`) | O(n): a new array; O(1) in a loop or fold that only conses (a reversed builder, `list_rev_own`) | O(1) when the tail is unique (`push_front`); shared: see Patterns | — | `perf.consLoop` |
| `array_push` | O(1) unique, O(n) shared | O(n): a new array; O(1) where Leanto/Own.lean proves it unique (`array_push_owned`, Patterns below) | same | same (a new tuple; in place on a list) | same | same | O(1) unique, O(n) shared | — | `perf.pushField` |
| `array_set`, `array_modify` | O(1) unique, O(n) shared | O(n); `array_set` O(1) where Leanto/Own.lean proves it unique (`array_set_owned`); `array_modify` always O(n) | same | same | same | same | O(1) unique, O(n) shared; a bounds check or size read before the update does not keep it (its result borrows nothing); O(n) when the value reads the array | — | `perf.setField` |
| `array_own` (Leanto/Own.lean: the private copy a loop or fold makes on entry, when nothing owned is passed in) | — (no copy) | O(n) per entry into the loop; none when the caller passes an array it owns (an owned variant, `pushGo_owned`) | same | same (a list, `rt.own`) | same | same | not used | — | `perf.pushCalls` |
| `consume_arg`, `consume_ret` (a consuming entry point's arguments and result, Leanto/Own.lean `hostConsume`; every language but Rust) | — | O(1): returns the value; a development build (`LEANTO_DEV=1`) adds a `WeakSet` lookup per argument and result | O(1); a development build (`LEANTO_DEV=1`) adds an `ObjectSpace::WeakMap` lookup per argument and result | O(1): `consume_ret` makes each array of the result a `Held` list in place (a walk of its field paths) | O(1): the value itself (no development checks) | O(1): the value itself (no development checks) | not used | — | |
| `array_push_owned`, `array_set_owned`, `list_append_owned` | O(1), O(1), O(m) (unique) | O(1), O(1), O(m), in place | same; a frozen array (a host's, passed to a consuming entry point) is copied once, O(n), and the copy updated from then on | same (on the list); a tuple is copied once into one | same; a list that is not `Rt.Owned` or an `ArrayList` is copied once | same | not used | — | |
| `list_rev_own`, `list_unrev` (Leanto/InPlace.lean: a list built by cons is held reversed in a private array, copied on entry into the loop and reversed back where it is returned) | — (no copy) | O(n) per entry and per return | O(n) | O(n) | O(n) | O(n) | not used | TS, Ruby, Python, Java, Go (only for a loop entered many times with a long list; one entry is linear overall) | |
| `array_freeze` (the builder returned reversed, which Lean computes in O(n)); in Python also an owned array where ownership ends (Leanto/Own.lean, "Python") | — | O(1): the array itself | O(1) | O(n): `tuple(…)`, once where ownership ends (the next update would copy too); O(1) on a tuple | O(1) | O(1) | not used | — | |
| `freeze_fields` (Python: the owned arrays under a structure made tuples where ownership ends, Leanto/Own.lean) | — | not used | not used | O(n) per array, O(fields) per structure on the path, once where ownership ends | not used | not used | not used | — | |
| `strbuf_of`, `strbuf_str` (Leanto/InPlace.lean: a string built by push or append gets a builder on entry into the loop, read back where it is returned) | — (no copy) | not used | O(n) per entry (`String.new`), O(1) | O(1), O(n) (`"".join`) | O(n) per entry and per return | O(n), O(1) | not used | Ruby, Python, Java, Go (only for a loop entered many times with a long string, as `list_rev_own`) | |
| `strbuf_push`, `strbuf_append` | O(1), O(m) (unique) | not used | O(1), O(m), in place | O(1): appends a piece | O(1), O(m) | O(1), O(m) | not used | — | |
| `list_append` | O(n): copies the first list, shares the second | O(n): copies the first list, shares the second | O(n + m) | O(n): copies the first list, shares the second (onto an array, the array first made a list) | O(n + m) | O(n + m) | O(m) (extends the first list) | Ruby, Java, Go, Rust | `perf.prependLoop` |
| `array_to_list_aux` (`acc ++ xs` from `Array.toListAppend`) | O(m) pushes onto `acc` (unique) | O(m): conses the array's elements onto `acc` | O(n + m) | O(n + m) | O(n + m) | O(n + m) | O(m) | Ruby, Python, Java, Go | |
| `array_to_list` | O(n) | O(n): builds the cells (an array's elements as a list, or a list's as an array) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `list_dropn` (`List.drop`) | O(k): walks to the rest, shares it | O(k): walks to the rest, shares it | O(1): a shared slice | O(k): walks to the rest, shares it | O(1): `subList` | O(1): a slice | O(k) unique, O(n) shared | — | `perf.dropLoop` |
| `list_take`, `array_extract` | O(k) | O(k) | O(1) shared, O(k) | O(k) | O(1) view | O(1) slice | O(k) | — | |
| `list_drop` (what is left of a list walked by index: a loop's result) | O(1): the current cell | O(i): walks to the rest from the cursor (the current cell when the loop walks the list itself), shares it | O(1): shared | O(i): walks to the rest from the cursor (the current cell when the loop walks the list itself), shares it | O(1): `subList` | O(1) | O(i) unique, O(n) shared | — | `perf.loopRest` |
| `list_at`, `list_done`, `index_zero`, `index_add` (a list walked by index), `index_lt` (the depth of a recursion that hands deep calls to a loop: Leanto/Machine.lean) | O(1) per step (the next cell) | O(1) per step: the loop walks the cells (a cursor list, Leanto/IR/ListCursors.lean) | O(1) | O(1) | O(1) | O(1) | O(1) | — | `perf.forLet`, `perf.forRead` |
| `array_get`, `array_get_d`, `list_get_bang` | O(1) array, O(k) list | O(1) array, O(k) list | O(1) | O(1) array, O(k) list | O(1) | O(1) | O(1) | — | |
| `xs[i]?` on a `List` (`List.get?Internal`, redirected, where a list is held as an array, to `Leanto.Impl.listGet?`: a bound check and an array index; it was the library's walk, O(k) with a big-integer decrement per element: in Java 10,000 lookups took 700 ms, now 0.6 ms; Fixtures/ListGet.lean) | O(k) | O(k): Lean's walk over the cells (a list is not an array: `seqKinds`) | O(1) | O(k): Lean's walk over the cells, as TS | O(1) | O(1) | O(1) | — | `perf.listGet` |
| `list_head`, `list_head_d`, `list_head_boxed`, `list_is_empty` | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `list_length`, `array_size`, `list_last`, `list_last_boxed` | O(n) list, O(1) array | O(n) list, O(1) array | O(1) | O(n) list, O(1) array | O(1) | O(1) | O(1) | — | |
| `list_reverse`, `list_map`, `list_map_idx`, `list_filter`, `list_filter_map`, `list_filter_map_boxed`, `list_foldl`, `list_foldr`, `list_any`, `list_all`, `list_find`, `list_find_boxed`, `list_contains`, `list_elem`, `list_sum`, `list_zip`, `list_zip_with`, `list_zip_idx`, `list_partition`, `list_replicate`, `list_range`, `list_erase_idx`, `array_erase_idx_bang`, `array_all`, `array_any`, `array_filter`, `array_foldl` | O(n) (+ the function) | O(n) | O(n) | O(n) | O(n) | O(n) | O(n) | — | |
| `list_merge_sort` | O(n log n) | O(n log n) | O(n log n) | O(n log n) | O(n log n) | O(n log n) | O(n log n) | — | |
| `map_empty` | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `map_insert`, `map_insert_if_new`, `map_erase`, `map_alter`, `map_alter_boxed`, `map_modify` | O(1) unique, O(n) shared | O(1) on the newest version (a `PMap`, design.md §3.4); an older one copies O(n) once; amortized O(1) more: a copy every 2n + 16 updates, so a kept older version holds O(n), not O(updates) | same | same | same | same | O(log n) unique (a `BTreeMap`), O(n) shared | Rust (log n) | `perf.mapInsert` |
| `map_get`, `map_get_d`, `map_get_present`, `map_get_boxed`, `map_contains`, `map_size`, `map_is_empty` | O(1) | O(1); the first read of an older version rebuilds it, O(n) once | same | same | same | same | O(log n) | Rust (log n) | `perf.mapTwoVersions`, `perf.mapGetPresent` |
| `tmap_empty` (`Std.TreeMap.empty`, `Std.TreeSet.empty`) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `tmap_insert`, `tmap_erase` (a persistent AVL tree, design.md §3.3.1: the nodes on the path are copied, shared or not) | O(log n) | O(log n) | O(log n) | O(log n) | O(log n) | O(log n) | O(log n) | — | `perf.tmapInsertSorted`, `perf.tmapInsertReverse`, `perf.tmapInsertRandom`, `perf.tmapErase` |
| `tmap_get`, `tmap_get_d`, `tmap_contains` | O(log n) | O(log n) | O(log n) | O(log n) | O(log n) | O(log n) | O(log n) | — | `perf.tmapGet`, `perf.tmapContains` |
| `tmap_size`, `tmap_is_empty` | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) | — | |
| `tmap_min_key`, `tmap_max_key` | O(log n) | O(log n) | O(log n) | O(log n) | O(log n) | O(log n) | O(log n) | — | |
| `tmap_to_list`, `tmap_keys`, `tmap_values`, `tmap_foldl`, `tmap_set_foldl`, `tmap_filter`, `tmap_set_filter`, `tmap_all`, `tmap_any`, `tmap_set_all`, `tmap_set_any` (+ the function) | O(n) | O(n) | O(n) | O(n) | O(n) | O(n) | O(n) | — | `perf.tmapToList`, `perf.tmapFold` |
| `tmap_of_list`, `tmap_set_of_list` | O(n log n) | O(n log n) | O(n log n) | O(n log n) | O(n log n) | O(n log n) | O(n log n) | — | |
| `map_union`, `map_insert_many`, `set_insert_many` | O(m) into a unique map | O(m) on the newest version | same | same | same | same | O(m log n) | Rust (log n) | |
| `map_inter`, `map_diff`, `map_filter`, `set_filter`, `map_all`, `map_any`, `set_all`, `set_any`, `set_eq`, `map_of_list`, `set_of_list`, `map_keys`, `map_values`, `map_to_list` | O(n) | O(n) | O(n) | O(n) | O(n) | O(n) | O(n) (O(n log n) to build) | Rust (log n) | |
| `map_list` | O(n) | not used | not used | O(n): `tuple([f(x) for x in xs])`, a new tuple (`runtime/py/leanto_rt/__init__.py` `map_list`) | not used | not used | not used | — | |
| `set_owned` | O(1) (unique) | not used | not used | O(1) on a list; a tuple is copied once, O(n), and the copy updated from then on (`_owned`, then `set_owned`) | not used | not used | not used | — | |
| `strbuf_add` | O(1) amortized | not used | not used | O(1) amortized: `list.append` of a piece (`strbuf_add`) | not used | not used | not used | — | |

## Patterns

What the printers write that is not a primitive, and costs that depend on
how a value is shared rather than on the operation.

| Pattern | Lean | TS | Ruby | Python | Java | Go | Rust | Worse than Lean | Benchmarks |
|---|---|---|---|---|---|---|---|---|---|
| A `match` taking `x :: xs` apart outside a loop (the tail) | O(1) | O(1): `x.tail` | O(1): `drop(1)` shares | O(1): `x.tail` | O(1): `subList` | O(1): a slice | O(1): `x.skip(1)` moves (`O(n)` only if another branch uses `x`) | — | `perf.tailHelper`, `perf.parserRest` |
| A list walked by a recursion (`x + go xs`): each level takes the tail apart (the row above) on a host frame of its own (limitations.md, "Recursion depth"); a loop walks it by index, O(1) a step | O(1) per step | O(1) per step: `x.tail` | O(1) | O(n): `xs[1:]` | O(1) | O(1) | O(1) | — (measured at the depths every host's stack allows, 50 to 400, where the copies do not dominate) | `perf.matchRec` |
| A recursion that conses onto its own result (`x :: go xs`, not a loop): each level conses onto the list the deeper call returned (and takes the tail apart, as above) | O(1) per level | O(1) per level: a cell | linear, measured | O(1) per level: a cell | O(n) per level | O(n) per level: `rt.Cons` copies | O(1): `push_front` on the unique result | Java, Go | `perf.consRec` |
| `x :: xs` while something else still holds `xs` | O(1): the tail is shared | O(1): the tail is shared | O(n) | O(1): the tail is shared | O(n) | O(n) | O(n): `make_mut` copies | Ruby, Java, Go, Rust | `perf.consShared` |
| An array pushed to in a loop (Leanto/Own.lean) | O(1) unique | O(1), in place | O(1) | O(1): a list | O(1) | O(1) | O(1) unique | — | `perf.pushLoop` |
| An array set in a loop (Leanto/Own.lean) | O(1) unique | O(1), in place | O(1) | O(1) | O(1) | O(1) | O(1) unique: a bounds check (`set!`) or a size read before the update does not keep the array (a `Copy` result); O(n) when the value reads the array | — | `perf.setLoop`, `perf.setFor` |
| A value of a recursive type used twice (a subtree passed to a test, then to the recursion) | O(1): shared | O(1): a reference | O(1) | O(1) | O(1) | O(1) | O(1): recursive fields are `rt::Rec`s, shared (were `Box`es, which a clone copied whole: audit/rs R3) | — | `perf.recShare` |
| An array pushed to while something else holds it | O(n): copies | O(n) | O(n) | O(n) | O(n) | O(n) | O(n) | — | `perf.pushShared` |
| A structure's array field pushed to in a loop (`{ s with log := s.log.push x }`; Leanto/Own.lean) | O(1) unique | O(1), in place | O(1) | O(1) | O(1) | O(1) | O(1) when moved | — | `perf.fieldPush` |
| A field of a field pushed to in a loop (`{ o with inner := { o.inner with buf := o.inner.buf.push x } }`) | O(1) unique | O(1), in place | O(1) | O(1) | O(1) | O(1) | O(1) unique: `o.inner` is moved out of `o` while another field of `o` is still to be read (a partial move; liveness is by field path); was O(n), a clone | — | `perf.nestedField` |
| A step function that updates its state's array, called in a loop (`s := step s i`: an owned variant, `step_owned`) | O(1) unique | O(1), in place | O(1) | O(1) | O(1) | O(1) | O(1) unique, as `array_set` | — | `perf.stepLoop` |
| A state machine host code drives one call at a time (`s = step(s, e)`): an exported function never updates its arguments in place, so each call copies the arrays it updates; the consuming entry point (`stepConsume`, `StepConsume`, `step_consume`, guide.md) owns them | O(1) unique | O(n) per call through `step`; O(1) through `stepConsume`, in place (a `return` that puts an array it does not own in the result, a constant's, one held twice, an argument's it does not consume, copies that array) | O(n) per call through `step`; O(1) through `step_consume`, as TS | O(n) per call through `step`; O(1) through `step_consume`, as TS (its arrays come back as `Held` lists) | O(n) per call through `step`; O(1) through `stepConsume`, as TS | O(n) per call through `Step`; O(1) through `StepConsume`, as TS. Either way the arguments are checked (O(values needing a check: unions, strings), allocating nothing) but never copied (was: every slice the result could keep, samples/Go F1) | O(1) unique (moved) | — (every runner but Rust's drives the consuming entry point; Rust's calls `step` by value) | `perf.hostStep` |
| A fold or loop whose accumulator is a pair holding arrays (`es.foldl (fun (s, out) e => (…, out.push x)) (s, #[])`): a pair's components are places like a structure's fields (Leanto/Own.lean); a closed lambda Lean hoisted out of the loop (`fx.foldl (·.push ·) out`) is put back first | O(1) per push | O(1) per push, in place (was O(n): a copy per push, samples/Go F2) | same | same | same | same | O(1) | — | `perf.pairFold` |
| A list built by `x :: acc` in a fold or `for` loop nested in another, onto the outer one's accumulator (`xss.foldl (fun acc xs => xs.foldl (fun acc x => x :: acc) acc) []`), also when that accumulator is a component of a pair (`(s, out)`): one builder, reversed once at the end (Leanto/InPlace.lean; an inner `for` loop's function takes and returns the builder) | O(1) per cons | O(1) per cons (was O(size of the accumulator) per inner loop, quadratic: samples/Ruby #1) | same | same | same | same | O(1) | — | `perf.revFlat`, `perf.revFlatLoop`, `perf.runEffects` |
| An array updated in place, then seen where nothing owns it (returned by a `@[leanto]` function, passed to a function that does not update it, stored, compared, captured) | O(1) | O(1): the array itself | O(1) | O(n) once: the list made a tuple (`array_freeze`, `freeze_fields`) | O(1) | O(1) | O(1) | — (once per escape; where it recurs in a loop, the next update copies everywhere) | |
| A structure's array field updated while something else holds the old structure | O(n): copies | O(n) | O(n) | O(n) | O(n) | O(n) | O(n) | — | `perf.fieldShared` |
| A map inserted into while something else holds it | O(n): copies | O(1): versions | O(1) | O(1) | O(1) | O(1) | O(n) | — | `perf.mapShared` |
| A map entry replaced by a value read from the same map (`m.insert k ((m.getD k #[]).push x)`) | O(1) unique, plus the value's copy (`getD` shares it) | O(1) (+ the value) | O(1) | O(1) | O(1) | O(1) | O(log n) (+ the value): the argument is evaluated before the map moves (was O(n), a copy of the map per call: samples/Rust friction 4) | Rust (log n) | `perf.mapGetDInsert` |
| An array inside a map updated with `m.alter k f` | O(1) unique: `f` gets the only reference | O(size of the value) measured (exponent 1.6 against Lean's 1.0 at 4k–32k) | O(1) measured (1.3) | O(size of the value) measured (1.95) | same (1.95) | same (2.1) | O(log n) unique: the value is taken out of the map and given to `f` (was O(size of the value), a clone per call: samples/Rust friction 5) | TS, Python, Java, Go | `perf.mapAlterPush` |
| An array inside a map updated with `m.modify k f` | O(1) unique | O(size of the value) measured (1.7) | O(1) measured (1.3), as `alter` | O(size of the value) measured (1.9) | same (1.9) | same (1.8) | O(log n) unique, as `alter` | TS, Python, Java, Go | `perf.mapModifyPush` |
| A structure update `{ s with f := v }` | O(1) unique (in place), O(fields) shared | O(fields) | O(fields) | O(fields) | O(fields) | O(fields) | O(1) when moved | — (fields are fixed per type) | |
| Generic code used at an `Option` or `Unit` type argument: a copy at the argument's shape (`lastOf_at_OptionT`, design.md §3.3), whose `some` boxes in TS, Ruby and Python | O(1) per `some` | O(1): an `rt.Some` allocated per boxed `some` | O(1) | O(1) | O(1) | O(1) | O(1) | — (one copy of the code per function and shape: `Option T`, `Option (Option T)`, `Unit`, …, at most 8 deep) | |
| A recursive function other than a self tail call (tree recursion, mutual recursion, `x :: go xs`): plain host calls, one or more frames per level; a self tail call is a loop (Leanto/TailLoop.lean) | O(1) per call (the call stack) | O(1) per call | O(1) | O(1) | O(1) | O(1) | O(1) | — (the depth is limited by the host's stack: limitations.md, "Recursion depth") | `perf.treeDeep`, `perf.treeSmall`, `perf.treeBalanced`, `perf.mutualDeep`, `perf.evalDeep`, `perf.evalSmall` |
| A map host code passes in (a `dict`), at any depth: a field of a structure it builds, an argument of a `@[leanto]` function, inside a tuple, an option or a type parameter (audit/py F8) | — | not copied | not copied | O(n) each time: checked and copied into a `PMap` (`rt.ck_map`, in C for keys and values of numbers and strings); O(1) for a map leanto made | not copied | not copied | not copied | — | |
| A value host code passes in, checked against its Lean type (a `Nat` is an `int` ≥ 0, tags, `Fin`, strings without lone surrogates, invariants; guide.md, "Python: values the host makes"): the fields of a structure it constructs, the arguments of a `@[leanto]` function | — | not checked | not checked | O(1) per structure (checked when made), about 70 ns per argument; O(n) per tuple (a Python loop below 32 elements, C above; a tuple of 64 or more elements that passed is remembered, so passing it again is O(1)); generated code skips all of it (`Cls.unchecked`, `f_unchecked`) | not checked | not checked | not checked | — (audit/py/host_checks_bench.py) | |
| `==`, `hash` and `repr` of a value of a recursive type (a tree, an expression) | O(size) | O(size) | O(size) | O(size), with a stack of its own (`rt.deep_eq`/`deep_hash`/`deep_repr`, audit/py F2): a larger constant than a dataclass's, at any depth | O(size) | O(size) | O(size) | — | |
| `toString` and JSON of a `Nat`/`Int` of d digits past 4300 (CPython's int ↔ str limit) | its bignum library's | the host's bignum conversion | the same | the host's in 500-digit chunks, divide and conquer, so the limit never applies (`rt.nat_repr`; a million digits ≈ 1 s each way) | the host's | the host's | the host's | — (no benchmark; bound request sizes) | |
| A closure capturing a list, array or map | O(1) (one more reference) | O(1) | O(1) | O(1) | O(1) | O(1) | O(1) (`Arc` clone) | — | |
| An exported (`@[leanto]`) function called by host code in a loop (`s = step(s, e)`) that updates an array of its argument | O(1) unique | O(n) per call: exported functions never update host values in place (Own.lean, "The boundary with host code") | O(n) | O(n) | O(n) | O(n) | O(1) when moved | TS, Ruby, Python, Java, Go | |
| A map key that is a structure, pair or enum | O(size of the key) to hash | O(size of the key) (`rt.ValueMap`: a hash and `==` generated per key type, from its declared fields; 100k inserts + lookups with `{x, y}` keys about 1.0–1.5× `bigint` keys, was 4.6–8×) | O(size) | O(size) | O(size) | O(size) | O(size · log n) | — | |
| A string's positions walked with `get` and `next` (`if h : p = s.endPos then … else … p.next h`) | O(1) per step | O(1) per step (one UTF-8 copy of the string) | O(1) | O(1) | O(1) | O(1) | O(1) | — | `perf.posWalk` |
| A string's positions walked with the `Option` and panicking forms (`p.get?`, `p.next?`, `p.get!`, `p.prev?`, `s.pos? off`, …: `Leanto.Impl` functions) | O(1) per step | O(1) per step (one UTF-8 copy of the string) | O(1) | O(1) | O(1) | O(1) | O(1): the functions borrow the string (`s: &str`, a parameter only read); was O(n), a clone per call | — | `perf.posOpt` |

At the host boundary (the JSON codecs, design.md §3.5, which Lean does not
have): decoding a `Nat` or `Int` of d digits costs O(M(d) log d) in Rust,
M being num-bigint's multiplication (Karatsuba/Toom-3), well below
quadratic: the digits are parsed by halves and combined with cached powers
of ten (400,000 digits in 0.06 s, where num-bigint's own parse took 4 s);
parsing a JSON string costs its length. In Rust the codec of a type without
parameters and of each runtime type is built once (a `LazyLock`) and cloned
(an `Arc` increment) per use; the codec of a generic type at its arguments
(`list_codec(nat_codec())`) is still built per call, and inside an encoder
per encoded field value.

In Rust, every drop of a list or a recursive field's value (`rt::Rec`)
that is its last reference, and every `==`, `Ord`, `Hash`, `Debug` and
codec step into one, counts its depth in a thread-local so that deep values
never use the stack per level (docs/limitations.md, "Deep values in
Rust"); decoding builds a JSON path only for an error (`rt::Path`), so a
value n levels deep decodes in O(n), not O(n²). Measured against the code
before (2026-12-06, `perf` release binary, n = 16,000, two runs each): the
median benchmark 1.02×, `perf.recShare` about 1.15×, `perf.parserRest`
1.05–1.15×, the others within run-to-run noise.

In TypeScript, a `@[leanto]` function checks its arguments on entry
(docs/typescript.md): by default O(1) per argument (every scalar, string,
tag and field reachable without entering a list, array or map or a
recursive part of a recursive type), about 3–8 ns per checked value.
Measured (Node 24, the dev image, Fixtures/HostBoundary.lean): `dec(5n)`
(one `Nat`) is within noise of the same body unchecked (5 ns against
12 ns, both noise-bound); `firstSku(order)`, whose `Order` argument holds
nine checked values (a list, two options, a structure of three fields),
costs 30 ns against 7 ns unchecked, the same with 2 or 1000 items. With
`rt.setArgChecks("deep")` the same call costs 100 ns with 2 items and
47 µs with 1000: O(size of the arguments) per call, which is why it is not
the default. Functions that generated code calls internally, and helpers,
check nothing.

In Ruby, a constant (a definition without parameters, such as a lookup
table `def tbl : Array Nat := #[…]`) is computed once, as in Lean, and kept
frozen (`Leanto::Rt.memo`); a literal `[a, b, c]` or `x :: y :: xs` is one
array (`[a, b, *xs]`), O(n) to build. A generated codec builds the codecs
of its compound fields once.

## Cost lint

The tables above say what generated code costs per operation. Separate
from that, `leanto gen` runs a cost lint (`Leanto/CostLint.lean`) over
the Core IR and warns about Lean source that is itself accidentally
superlinear — the same quadratic in Lean, so no backend can fix it.
It runs at translate time, after lowering (loops, folds as primitives,
self-calls), and is read-only: generated code is byte-identical with
or without it. Each hit is one warning per function and pattern,
located at the declaration, naming the cheaper alternative:

- appending at the end of the list, array or string a loop, fold or
  recursion is building (`xs ++ [x]`, `acc ++ x`): each append copies
  the prefix built so far. A string that is only appended to is not
  flagged (leanto builds it in place, and TypeScript's strings are
  lazy ropes); a string also read each iteration is;
- indexing a list by a varying index in a loop (`xs[i]!`): each lookup
  walks from the head;
- rescanning a list with `List.length`, `List.contains` or `List.elem`
  on every iteration of a loop, fold or recursion over it;
- an array update in a loop that is still the copying primitive after
  the ownership passes (`Leanto/Own.lean`): the old value is still
  reachable, so every iteration copies it (Rust, which
  reference-counts, is exempt; a map `alter`/`modify` counts only when
  its function updates an array value);
- exponential recursion: two or more self-calls on one path on
  arguments that only shrink by a constant (a naive `fib`), with no
  memoisation. Two calls on structurally smaller subtrees (a tree
  walk) or on halves do not warn.

A warning does not fail translation. `leanto gen --cost-lint=error`
makes the hits errors (exit 1, nothing written);
`--cost-lint=off` disables the lint. A justified case is opted out at
the declaration, with a required reason:
`@[leanto_cost_lint "lists are bounded by 8 elements by the protocol"]`
(inside the `@[...]` group, e.g.
`@[leanto, leanto_cost_lint "..."]`). Every message names the opt-out.
The cases are `Fixtures/CostLint.lean` (snapshots
`tests/errors/CostLint.txt` and `tests/errors/CostLintError.txt`).
Design and the sweep over this repository's own code:
[proposals/cost-lint.md](../proposals/cost-lint.md).
