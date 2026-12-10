# Java backend audit (2026-12-05)

Scope: `Leanto/Backend/Java.lean`, `runtime/java/leanto/rt/*`, the generated
snapshots (`tests/java/gen`), on `main` at `efa0ee2` (after the Own.lean
in-place arrays, String positions and Option-shape copies). Nothing in
leanto was changed.

**How to rerun everything:** `bin/dev sh audit/java/repro.sh` (about 4
minutes; it writes nothing to the repository; pipe it to a file to keep it). Layout:

- `probe/`: a host Lean project requiring leanto by path (like
  `tests/host`), one module per topic (`Probe/*.lean`). Expected values
  are always Lean's: each probe's `#eval`s, or compiled Lean
  (`lake exe fuzz`, `lake exe bench`).
- `harness/*.java`: the Java side. `compare.sh <Module> <Harness>` diffs
  Lean's `#eval` lines against the harness's output (`Show.java` prints
  Java values the way Lean's `Repr` does). `run.sh <Module>` generates and
  compiles with `bin/test`'s flags (`--release 25 -Xlint:all -Werror`).
- `errorprone.sh`: Error Prone 2.53.0 over a directory of Java (the jars
  are downloaded into `out/tools/`, not committed; see the script).

Severity: **wrong result** (silent divergence from Lean), **crash**,
**compile error** (generated code does not build), **unsound** (the API or
a decoder admits values Lean's types exclude), **perf**, **packaging**,
**ergonomics**, **style**. "Confirmed" means reproduced here, with the
command; "suspected" means read from the code, not reproduced.

## Top 5 to fix first

1. **W1**: hand-written `BEq`/`Hashable` on map keys silently ignored
   (wrong result, all backends: the check in Lower is bypassed).
2. **N1 + N2**: generated names shadow JDK, runtime and module types
   (constructors `string`, `list`, `pair`, `map`…, the known
   `Response.payment`; types named `Character`, `Long`…): ordinary Lean
   fails to compile. One fix: qualify, or never emit a shadowable simple
   name.
3. **J-hardening** (H5, J1, J2, J3): decoders accept out-of-range `Fin`,
   wrong-size `Vector` and false proof fields, which then crash code Lean
   proved safe; nesting overflows the stack; a 1 MB number takes 24 s; a
   raw lone surrogate turns into `?`. All at the untrusted-input boundary.
4. **H1–H3**: host aliasing. Results are views of the host's lists
   (`ConcurrentModificationException` later); host mutation breaks
   invariants a smart constructor checked; some results are mutable
   `ArrayList`s.
5. **K1**: every generated library ships its own `lean.Lean` and
   `leanto.rt` in fixed top-level packages: two libraries on one classpath
   break each other (`NoSuchMethodError`). There is no package-prefix
   option.

Quick wins next to those: **V1** (Java 21 support is one printer change),
**F1** (partial application), **P2** (copy non-`RandomAccess` lists at the
boundary).

## Ranked findings

Status after the fixes of 2026-12-05 is in the last column (after the `;`).

| # | Finding | Severity | Status |
|---|---|---|---|
| W1 | Hand-written `BEq`/`Hashable` map/set keys ignored for locally built maps | wrong result (all backends) | confirmed (Java; TS code is the same shape); **fixed 2026-12-05**: rejected at compile time with a located error on every hash-table operation and table type, whatever form the instance takes (Fixtures/Unsupported.lean; Fixtures/MapKeys.lean proves value keys still work in all six) |
| H5 | Decoders do not check `Fin` bounds, `Vector` sizes, proof fields | unsound, crash | confirmed; **fixed 2026-12-05** (all six backends): decoders check `Fin` bounds, `Vector` sizes and decidable proof fields (`decide p`); an uncheckable invariant makes `leanto gen` refuse the codec with a located error (Fixtures/Refined.lean, tests/vectors/Refined.lean, Fixtures/CodecUnsupported.lean) |
| N1 | Constructor records shadow JDK/runtime/module type names | compile error | confirmed; **fixed 2026-12-05**: names bound in a nested body (ctor records, enum constants, components) are a scope; JDK, runtime and module types are qualified there (Fixtures/JavaNames/Ctors.lean) |
| N2 | JDK names printed literally (`Character`, `Long`, `Integer`, `Boolean`, `String.join`, `Math`, `StringBuilder`) | compile error | confirmed; **fixed 2026-12-05**: every `java.lang` name goes through `jdk` (Fixtures/JavaNames/Types.lean, String.lean) |
| J1 | JSON nesting ≥ 10,000 (≥ 1,000 at `-Xss512k`): `StackOverflowError`, not `DecodeError` | crash (DoS) | confirmed; **fixed 2026-12-05**: all six crashed; Java and Rust now stop at 512 levels with a `DecodeError` (Java: 100,000 since 2026-12-06, D1) (TypeScript, Go, Python and Ruby, fixed by their own audits, go to any depth, 100,000, about 35,000 and 10,000); also clears fuzz FZ-11, FZ-12 |
| J3 | `Nat`/`Int` decoding is quadratic: 1,000,000 digits take 24 s | perf (DoS) | confirmed; **fixed 2026-12-05**: Java, Go, Rust split long digit strings; Python's `ValueError` past 4,300 digits was fixed by the Python audit (F1); Rust's quadratic string scanner fixed; vectors with 20,000 digits in all six |
| H1 | Results are views of host lists; later host mutation gives `ConcurrentModificationException` | crash | confirmed; **fixed 2026-12-05**: host lists are copied at the boundary, so results are never views of them (tests/java/HostBoundaryTest.java) |
| H2 | Host mutation of a list it passed in breaks a checked invariant | wrong result | confirmed; **fixed 2026-12-05**: exported functions and public records copy host `List`/`Map`s (O(1) for lists leanto built or immutable JDK ones); lists from host function values documented (guide.md); 2026-12-06: lists inside a type parameter's value are copied too (`Rt.inAny`) |
| K1 | `lean.Lean` and `leanto.rt` duplicated per library, fixed packages | packaging (crash at run time) | confirmed; **fixed 2026-12-05**: `leanto gen --to java --package <prefix>` (with `--runtime file` the runtime moves under the prefix too; with `--runtime package` libraries share the versioned jar); tests/java/packages/run.sh |
| F1 | A function value applied to fewer arguments than it takes | compile error (TS too) | confirmed; **fixed 2026-12-05** in Lower by the TS audit (eta-expansion, f3378c98), not here; repro kept in repro.sh |
| D1 | Codecs, recursion through `foldl` lambdas and record `equals`/`hashCode`/`toString` overflow far below Lean's depth | crash | confirmed; **documented 2026-12-05**; **fixed 2026-12-06** except lambdas: records of recursive types override `equals`/`hashCode`/`toString` with loops over an explicit stack (`Rt.Deep`), and the codecs encode and decode values nested up to 100,000 levels on a thread with a 1 GiB stack, from any caller's stack (tests/java/DeepValuesTest.java, at `-Xss512k`-sized threads). Recursion through a `foldl` lambda still uses the host's stack (documented) |
| V1 | Generated code needs Java 22+ only for unnamed `_` patterns | packaging | confirmed; **fixed 2026-12-05**: unused components print `var unusedN`; bin/test and the runtime compile with `--release 21` |
| H4 | Records and functions accept negative `Nat`, `UInt8` 300, surrogate `Char`, `Fin` past its bound | unsound | confirmed; **fixed 2026-12-06**: exported functions' public entries check their arguments and public records their components (also `Fin`/`Vector` fields, strings with lone surrogates, null), at any depth; generated code calls the unchecked body (`f_unchecked`). Not checked: proof fields, a `Fin` function parameter, scalars inside a type parameter's value (tests/java/HostChecksTest.java, Fixtures/JavaHost.lean) |
| H3 | Some results are mutable `ArrayList`s (`array_own`, `array_freeze`) | unsound (contract) | confirmed; **fixed 2026-12-05**: in-place lists are an `Rt.Owned` whose public mutators throw |
| J2 | A raw lone surrogate in JSON text is decoded as `?` instead of rejected | wrong result | confirmed; **fixed 2026-12-05** (Java; Go had the same bug and is fixed too) |
| P1 | `Nat` as `BigInteger`: 12× slower than compiled Lean on arithmetic loops | perf (constant) | confirmed; **documented 2026-12-05** (costs.md: the constant, and `UInt64`/`Nat53` for hot loops); 2026-12-06: `Nat` `/` and `%` on `long`s when they fit (Collatz 6.8–7.0 s → 6.3–6.6 s); the rest needs another representation of `Nat` (not done: it changes the public type) |
| P2 | A host `LinkedList` makes index loops and list recursion quadratic | perf cliff | confirmed; **fixed 2026-12-05** with H2: a non-random-access host list is copied at entry |
| N3 | A module type named like a type variable (`A`, `B`, `T`…) | compile error | confirmed; **fixed 2026-12-05** in Java (`A` → `A_`; Fixtures/JavaTypeVars.lean, Java only). TypeScript has the same bug: open |
| N4 | Zero-argument `hashCode`/`toString`, one-argument `wait (ms : UInt64)` | compile error | confirmed; **fixed 2026-12-05**: functions named like `Object` methods are escaped (`hashCode_`; Fixtures/JavaNames/ObjectMethods.lean) |
| K2 | Modules differing only in case write the same file; one is lost | packaging (silent) | confirmed; **fixed 2026-12-05**: `leanto gen` fails naming both modules (Java), and for every backend when two generated paths are equal up to case |
| N5 | A field named `CODEC` | compile error | confirmed; **fixed 2026-12-05**: a component `CODEC` is escaped (`CODEC_`) |
| P3 | `utf8Of`: one global lock and a 4-entry cache shared by all threads | perf | suspected; not fixed (suspected, not reproduced) |
| S1 | Style: redundant `continue` ×185, Lean internals in names, etc. | style | confirmed (lint counts); not fixed (style) |
| S2 | `def adder (n) : Nat → Nat` is exported as `adder(n, m)` | ergonomics | confirmed; **fixed 2026-12-06** (Java): a definition whose `fun` binds parameters of its result type is exported returning a `Function` (`adder(k).apply(x)`); a definition by pattern matching keeps its arguments (`FnDecl.curried`) |

What was checked and found correct is listed at the end ("No defect
found").

---

### W1. Hand-written `BEq`/`Hashable` on map keys silently ignored — wrong result

`Probe/Keys.lean`:

```lean
@[leanto] structure CI where
  s : String
instance : BEq CI := ⟨fun a b => a.s.length == b.s.length⟩
instance : Hashable CI := ⟨fun a => hash a.s.length⟩

@[leanto] def ciMap (a b : String) : Option Nat :=
  let m : HashMap CI Nat := (∅ : HashMap CI Nat).insert ⟨a⟩ 1
  m[(⟨b⟩ : CI)]?
@[leanto] def ciSet (a b : String) : Bool := ((∅ : HashSet CI).insert (CI.mk a)).contains ⟨b⟩
```

Generated (`out/Probe.Keys/probe/Keys.java`):

```java
public static Optional<BigInteger> ciMap(String a, String b) {
  Map<CI, BigInteger> x3 = Rt.mapEmpty();
  return Rt.mapGet(Rt.mapInsert(x3, new CI(a), BigInteger.ONE), new CI(b));
}
```

| | Lean `#eval` | Java |
|---|---|---|
| `ciMap "Ab" "aB"` | `some 1` | `none` |
| `ciSet "Ab" "aB"` | `true` | `false` |

`ciEq` (`==` directly) and `List.contains`/`erase`/`lookup`/`idxOf` use
the instance and agree. Lower has a check for exactly this
(`nonValueBEq?`/`keyBEqError?`, Lower.lean:559–642). It fires when the
map type appears in a signature or through `HashMap.ofList`:
`Probe/KeysSig.lean` gets "`Std.HashMap` with keys of type
`Probe.KeysSig.CI` is not supported…". It does not fire for a map that
exists only in a local, built from `∅` or `emptyWithCapacity` with
`insert`/`get?`/`contains`. The type-conversion check
(Lower.lean:795–802) evidently never sees that local's type, and the
per-operation check (Lower.lean:1474–1485) only looks at an instance that
is a let-bound free variable (`Arg.fvar` with `beqVals`). A constant
instance like `instBEqCI` is skipped. The TS output for the same probe is
`rt.mapInsert(x3, { s: a }, 1n).get({ s: b })`, so every backend is
affected (not run there).

Fix: run `keyBEqError?` on every map/set primitive's key type and
instance, whatever form the instance argument takes (constant, fvar,
application), not only for let-bound instances. Add `Probe/Keys.lean` to
`Fixtures/Unsupported.lean` as an expected error.

### H5. Decoders accept out-of-range `Fin`, wrong-size `Vector` and false proof fields — unsound, then crash

`Probe/Host.lean`:

```lean
@[leanto] structure Table where
  cells : Vector Nat 3
  cursor : Fin 3
@[leanto] def atCursor (t : Table) : Nat := t.cells[t.cursor]   -- in bounds, by Lean's types
@[leanto] structure Pos where
  n : Nat
  pos : n > 0
@[leanto] def posFact (p : Pos) : Bool := p.n > 0               -- true for every Pos
```

`harness/ProbeHost.java`:

```
H5 Table.fromJson({"cells":["10","20","30"],"cursor":"7"}) decoded, then atCursor threw java.lang.IndexOutOfBoundsException: Index 7 out of bounds for length 3
H5 Table.fromJson({"cells":["10"],"cursor":"2"}) decoded, then atCursor threw java.lang.IndexOutOfBoundsException: Index 2 out of bounds for length 1
H5 Pos.fromJson({"n":"0"}) = Pos[n=0]; posFact = false (true for every Pos in Lean)
```

Lean: `#eval atCursor ⟨#v[10, 20, 30], 2⟩` is `30`, and no `Table` with
cursor 7 or 1 cell exists. Cause: Lower maps `Fin n` to `.nat` and
`Vector α n` to `.array α` (Lower.lean:781–782) and drops proof fields
(design.md §3.5). The codec (`codecOf`, Java.lean:1037) is the `Nat`/list
codec, so the bound is lost before any backend sees it.

Fix: keep the refinement in the IR for codecs (`Ty.fin n`, `Ty.vector α n`,
or a per-type validation function), and have decoders check it: `Fin n`
below `n`, `Vector` length `= n`. For a decidable proof field (`n > 0`),
generate the `decide` check and throw `DecodeError` ("$.n: violates
pos"). Otherwise, document that decoded values are trusted.

### N1. Constructor records shadow JDK, runtime and module type names — compile error

`ctorName` (Java.lean:440–443) only avoids the interface's own name and
the module class's. Inside the sealed interface, every simple name a
nested record takes shadows the same name for everything printed in that
body: the other records' components, the codec, and `toJson`. The
module-level `shadowed` set (Java.lean:1182–1183), which makes `jdk`
qualify JDK names, holds only the module's type names, not constructor
records.

`Probe/Names.lean`, a JSON-like value (a very common shape):

```lean
@[leanto] inductive JVal where
  | string (s : String)
  | list (xs : List JVal)
  | integer (cs : List Char)
```

```java
public sealed interface JVal {
  record String(String s) implements JVal {}       // String is now JVal.String
  record List(List<JVal> xs) implements JVal {}    // error: type List does not take parameters
  record Integer(List<Integer> cs) implements JVal {}
```

javac: 9 errors (`type List does not take parameters`,
`probe.Names.JVal.String cannot be converted to java.lang.String`, …).
The same happens for `pair` (`Pair<…>` of a `×` field,
`Probe/Names2.lean`: "type Pair does not take parameters"), and would for
`map`, `optional`, `function`, `result`, `unit`, `codec`, `codecs`,
`boolean`, `long`, `character`.

**The known case** (`Probe/Shadow.lean`, docs/archive/findings-2026-11-27_2026-12-06.md, "Java names that hide JDK types"):

```lean
@[leanto] structure Payment where
  cents : Nat
@[leanto] inductive Response where
  | payment (p : Payment)
  | refused (reason : String)
```

gives `record Payment(Payment p) implements Response {}`, whose component
type is the record itself. javac: "incompatible types:
probe.Shadow.Response.Payment cannot be converted to probe.Shadow.Payment"
(3 errors). With `--no-codecs` the record compiles as a self-referential
type that can only hold `null`, and the code reading it fails.

Fix: inside an interface body, write every type reference other than its
own records qualified: module types as `Shadow.Payment` (`typeRef`
already does this for codecs, Java.lean:1029), and JDK and runtime types
fully qualified whenever a constructor record of the enclosing interface
has that simple name (extend `shadowed` per interface with its
constructor names). Or rename a colliding record (`Payment_`), which
changes the public API less predictably.

### N2. JDK names printed literally — compile error

`jdk` qualifies a JDK name when a module type shadows it, but several
names bypass `jdk`:

- boxed `Long`/`Boolean`/`Integer` (Java.lean:229–234);
- `Character.toString` (`string_push`, `string_singleton`, Java.lean:552–553);
- `String.join` (`string_intercalate`, Java.lean:587);
- `Long.compareUnsigned` (481, 484) and `Integer.toUnsignedLong` (548);
- `Math.max`/`Math.min` (623–625);
- `new StringBuilder` (657).

`Probe/Names2.lean` (javac output in `repro.sh`, section N2–N4):

```lean
@[leanto] structure Character where   -- a game's character: a plausible name
  name : String
  hp : Nat
@[leanto] def shout (c : Character) : String := c.name.push '!'
-- error: method toString in record Character cannot be applied to given types
@[leanto] structure Long where
  v : Nat
@[leanto] def firstWord (xs : List UInt64) (l : Long) : UInt64 := xs.headD 0 + l.v.toUInt64
-- error: method headD in class Rt cannot be applied to given types (List<Long> is List<Names2.Long>)
```

A module whose class is `String` (`Probe/String.lean`) compiles its types
as `java.lang.String`, but `String.join(", ", xs)` resolves to the module
class: "cannot find symbol".

Fix: route every JDK name through `jdk` (or write `java.lang.X` whenever
`X ∈ shadowed`).

### J1. Deep JSON nesting throws `StackOverflowError` — crash (DoS)

`JsonValue.Parser.value()` (runtime/java/leanto/rt/JsonValue.java:73) and
every generated codec recurse once per nesting level. `harness/ProbeJson.java`:

```
J1 list(NAT).decode of 1000 nested arrays -> DecodeError $[0]: expected a Nat …
J1 list(NAT).decode of 10000 nested arrays -> THROWS java.lang.StackOverflowError (4 ms)
J1 Sorted.fromJson of 10000 nested objects -> THROWS java.lang.StackOverflowError (6 ms)
J1 list(NAT).decode of 100000 nested arrays -> THROWS java.lang.StackOverflowError (1 ms)
```

The limit depends on the JIT's frame sizes: 10,000 nested arrays
overflowed in one run and decoded in another (`out/repro.txt`). 10,000
nested objects and 100,000 of either always overflow.

A 20 KB request body takes down the decoding thread with an `Error`,
which `catch (DecodeError e)` does not catch. At `-Xss512k`, 1,000
levels are enough (D1). Fix: a nesting limit in `Parser.value()` (512 is
what many JSON libraries allow) that throws `DecodeError("$", "nested
too deeply")`. Values that are legitimately deep need iterative codecs
(D1).

### J3. `Nat`/`Int` decoding is quadratic — perf (DoS)

`Codecs.NAT`/`INT` call `new BigInteger(digits)` (Codecs.java:166, 171),
which is quadratic in the number of digits:

```
J3 NAT.decode of 10000 digits -> 28 ms
J3 NAT.decode of 100000 digits -> 255 ms
J3 NAT.decode of 1000000 digits -> 24431 ms
J3 NAT.encode of 1000000 digits -> 1063 ms
```

A 1 MB JSON string holds a CPU for 24 s. Fix: an optional digit limit on
`decode` (for example `Codecs.NAT` capped at 10,000 digits, with
`Codecs.nat(maxDigits)` for more), or a divide-and-conquer parse (split
in half, `hi * 10^k + lo`, which `BigInteger.multiply`'s Toom–Cook makes
subquadratic).

### J2. A raw lone surrogate in JSON text is decoded as `?` — wrong result

`JsonValue.parse` encodes the Java string to UTF-8 first
(JsonValue.java:36), and `getBytes(UTF_8)` replaces a lone surrogate with
`?`:

```
J2 STRING.decode("\"a\uD800b\"") (an escaped lone surrogate) -> DecodeError $: a string with a lone surrogate is not a Lean String
J2 STRING.decode("a<U+D800 itself>b") -> ok: a?b
J2 CHAR.decode("<U+DC00 itself>") -> ok: 63
```

`Codecs.STRING` promises to reject lone surrogates, and does for escapes.
Fix: in `parse`, reject (or report the position of) a lone surrogate in
`text` before encoding, or parse the `String`'s chars directly.

### H1. Results are views of the host's lists — crash

`Rt.take`/`drop`/`extract` return `subList` views (Rt.java:599–606, 691),
and `array_to_list`/`array_freeze` return their argument (Java.lean:656,
671). When the argument is a host list, the result is a window into
memory the host still owns. `Probe/Host.lean`:
`@[leanto] def firstThree (xs : List Nat) : List Nat := xs.take 3`.

```
H1 firstThree = [1, 2, 3]
H1 after the host inserts into its own list: reading firstThree throws java.util.ConcurrentModificationException
```

A view also keeps the whole backing list alive (`xs.take 3` of a million
elements retains the million). Fix: in `@[leanto]` functions, return
`List.copyOf` of a result that is a view of a parameter. Simpler: make
`take`/`drop`/`extract` copy when their argument is not a list leanto
built (the `own`/`unmodifiableList` lists can stay views).

### H2. Host mutation breaks an invariant checked on entry — wrong result

A `@[leanto]` function stores its `List` parameter as is. A host
`ArrayList` passed in can change afterwards:

```lean
@[leanto] structure Sorted where
  xs : List Nat
@[leanto] def mkSorted (xs : List Nat) : Option Sorted := if sortedOk xs then some ⟨xs⟩ else none
@[leanto] def sMin (s : Sorted) : Nat := s.xs.headD 0
```

```
H2 sortedOk(s.xs()) = false, sMin(s) = 50     (after xs.set(0, 50) on the host's list; Lean: sMin of a Sorted is its minimum)
```

The same goes for a host `Map` stored in a structure, and for a record
used as a map key whose list the host changes. SpotBugs reports the
pattern 68 times on the snapshots (`EI_EXPOSE_REP`/`EI_EXPOSE_REP2`).
Fix: copy `List`/`Map` parameters (`List.copyOf`, `Map.copyOf`, O(n),
free for lists that are already immutable JDK lists) at the entry of
`@[leanto]` functions and in record compact constructors. Or document
that host collections passed in must not change afterwards; that is the
cheaper option, but the Lean semantics are values.

### K1. Every generated library ships `lean.Lean` and `leanto.rt` — packaging

`leanto gen` writes the Lean library helpers a module uses into package
`lean` (class `lean.Lean`, contents depending on what the module needs)
and the runtime into `leanto.rt`, both at the output root
(`generate`, Java.lean:1204, `runtimeFiles` :42). There is no option for
a package prefix. Two libraries generated separately
(`Probe.Host`, `Probe.Fuzz`) and put on one classpath:

```
classpath A:B
Host.sortedOk = true
Exception in thread "main" java.lang.NoSuchMethodError: 'lean.Lean$ToString lean.Lean.instToStringChar()'
classpath B:A
Exception in thread "main" java.lang.NoSuchMethodError: 'java.util.List lean.Lean.List_tail(java.util.List)'
```

Under JPMS the two jars cannot even load together (split packages).
Generated top-level packages are named after the Lean module root
(`examples`, `fixtures`, `billing`), never the host's (`com.acme…`).
Fix: `--package <prefix>` for the generated modules, and put the
library helpers in the generated library's own package
(`<prefix>.lean.Lean`), never a shared one. Publish the runtime as a
versioned artifact (the pom in `runtime/java` exists), or put it under
the prefix too.

### F1. A function value applied to fewer arguments than it takes — compile error (TS too)

`Probe/FnsPartial.lean`:

```lean
@[leanto] def curried (f : Nat → Nat → Nat) (xs : List Nat) : List Nat := xs.map (f 3)
```

```java
return Rt.map(xs, f.apply(BigInteger.valueOf(3)));
// error: method apply in interface BiFunction<T,U,R> cannot be applied to given types
```

TS prints `xs.map(f(3n))` (a type error under tsc). Lean: `#eval curried
(· * 10 + ·) [1, 2]` is `[31, 32]`. The IR keeps `.apply f [3]` with
fewer arguments than `f`'s arity (printed at Java.lean:415). Partial
application of *top-level* functions works (`xs.map (add3 1 2)` becomes a
lambda). Fix: eta-expand under-applied `.apply` in the IR
(`fun y => f 3 y`), as is already done for constants.

### D1. Recursion depth: codecs, lambdas and record methods — crash

Lean runs every case below at n = 100,000 (`#eval`s in
`Probe/Deep.lean`). Generated Java (`harness/ProbeDeep.java`; SOE =
`StackOverflowError`):

| op | default stack: 1k | 3k | 10k | 30k | 100k | `-Xss512k`: 1k | 3k | 10k |
|---|---|---|---|---|---|---|---|---|
| `T.size` on a spine (tree recursion: documented) | ok | ok | ok | ok | SOE | ok | SOE | SOE |
| `isEven` (mutual recursion: documented) | ok | ok | ok | ok | SOE | ok | ok | ok (SOE at 30k) |
| derived `==` (`instBEqT_beq`, a loop on the right spine) | ok | ok | ok | ok | ok | ok | ok | ok |
| `Chain.len` (linear, made a loop) | ok | ok | ok | ok | ok | ok | ok | ok |
| `Rose.depth` through `foldl` and a lambda | ok | ok | SOE | SOE | SOE | SOE | SOE | SOE |
| `Chain.toJson` | ok | ok | SOE | SOE | SOE | ok | SOE | SOE |
| `Chain.fromJson` | ok | ok | SOE | SOE | SOE | SOE | SOE | SOE |
| record `hashCode` (JVM-generated) | ok | ok | SOE | SOE | SOE | SOE | SOE | SOE |
| record `equals` | ok | SOE | SOE | SOE | SOE | SOE | SOE | SOE |
| record `toString` | ok | ok | SOE | SOE | SOE | SOE | SOE | SOE |

limitations.md documents tree and mutual recursion. It does not cover the
codecs, a recursion through a lambda costing three frames per level
(`Rose_depth` → `Rt.foldl` → lambda), or the record methods host code
calls (`equals`, `hashCode`, a `HashSet` of values). With a 512 KB
thread stack, a common setting for pools, 1,000 levels fail. Fix:
document the Java numbers. Make the codecs iterative, or at least
depth-limited (J1). For recursive types, generate `equals`/`hashCode`
overrides as loops over an explicit stack, as Unrecurse does for
functions.

### V1. Generated code needs Java 22+ only because of unnamed `_` patterns — packaging

The design targets Java 25 (design.md:735, `--release 25`). The snapshots
need nothing past Java 21 except `_` in record patterns (`case
T.Node(var l, _, var r)`; `recordPattern`, Java.lean:877–878):

```
--release 21:  4 × unnamed variables are not supported in -source 21
--release 17: 10 × patterns in switch statements …, 10 × deconstruction patterns …, 4 × unnamed variables …
```

With each `_` replaced by `var uN`, all of `tests/java/gen` compiles with
`--release 21 -Xlint:all` without a warning (checked by rewriting a copy).
Java 21 is the LTS most Java shops run. Fix: print `var unusedN` (or the
component's name) for unused components; with that, `--release 21` works.
Java 17 would need `instanceof` chains instead of pattern switches, and no
`getFirst`/`getLast`/`reversed` (all Java 21): not worth it.

### H4. Records and functions accept values outside Lean's types — unsound

`Nat` and `Int` are both `BigInteger`, every `UIntN` is `long`, `Char` is
`int`, and `Fin n` is `BigInteger`, with no check at record construction
or at a function's entry:

```
H4 natFact(-1) = false        -- natFact n := n - 1 ≤ n, true for every Nat
H4 u8Fact(300) = false        -- u8Fact x := x.toNat < 256
H4 charFact(0xD800) = false   -- c.toNat is not a surrogate
H4 finFact(new Fin3(7)) = false
```

Fix: record compact constructors that check the cheap invariants
(`signum() >= 0` for `Nat`, `0 <= x < 2^N` for `UIntN` below 64, a
scalar value for `Char`, `< n` for `Fin n`), throwing
`IllegalArgumentException`, plus the same at `@[leanto]` function entry
for scalar parameters. That is O(1) per field. Or document the
preconditions in each record's Javadoc.

### H3. Some results are mutable `ArrayList`s — unsound (contract)

The design promises immutable lists (design.md §3.3), but an array built in
place is returned as the `ArrayList` itself: `array_own` with
`pushOwned`, and `array_freeze` (Java.lean:649, 656):

```
H3 build(3).add(7) succeeded: [0, 1, 2, 7] (java.util.ArrayList)
H3 buildRev(3) is unmodifiable
```

It is not a correctness bug today (the list is unique), but host code can
mutate one, then put it in a set or reuse it, and it differs from every
other result. Fix: wrap with `Collections.unmodifiableList` (O(1)) where
an owned list leaves a `@[leanto]` function, or is stored where host code
can reach it.

### P1. `Nat` as `BigInteger`: about 12× slower than compiled Lean — perf (constant factor)

`Probe/Bench.lean`: Collatz step counts for 1..10⁶, in `Nat`, and again
in `UInt64` with a `Nat` fuel counter. Same machine; best of 3:

| | compiled Lean (`lake exe bench`) | generated Java |
|---|---|---|
| `collatz 1000000` (`Nat`) | 580 ms | 6,668 ms |
| `collatz64 1000000` (`UInt64`, `Nat` fuel) | 149 ms | 2,096 ms |
| `digits` (string positions, 200k chars) | < 1 ms | 19 ms |
| `sumIdx` (200k) | < 1 ms | 4 ms |

The generated loop is clean (`Rt.natSub(fuel, ONE)`, `x.shiftRight(1)`):
the cost is one `BigInteger` allocation per `Nat` operation, where Lean
uses unboxed small naturals. docs/costs.md is right asymptotically, but
does not mention the constant. Go and Rust use a 64-bit fast path. Fix
options: a fast path (a `Nat` value class over `long` with overflow
promotion, still allocating, though `long` arithmetic is cheap), or
`long` for loop counters and fuel that Lower can bound (the IR already
has `.index`). At least, document it in docs/costs.md and suggest
`Nat53`/`UInt64` for hot loops.

### P2. A host `LinkedList` makes loops quadratic — perf cliff

Generated loops index lists (`xs.get(i)`, `list_at`) and take tails as
`subList`. The `List` parameter type accepts a `LinkedList`, where
`get(i)` is O(i):

```
sumIdx (LinkedList of 10000) = 49995000: 72 ms
sumIdx (LinkedList of 20000) = 199990000: 178 ms
sumIdx (LinkedList of 40000) = 799980000: 715 ms     (ArrayList of 200,000: 4 ms)
sumRec (LinkedList of 40000) = 799980000: 708 ms
```

Fix: at `@[leanto]` entry, `if (!(xs instanceof RandomAccess)) xs =
List.copyOf(xs)` (or with H2's copy anyway).

### N3. A module type named like a type variable — compile error

IR type parameters print as `A`, `B`, `T`, `K`, `V`…, and a method's
type parameter shadows a nested type of the same name (`Probe/Names2.lean`):

```lean
@[leanto] structure A where
  x : Nat
@[leanto] def pick {α : Type} (a : A) (y : α) : α × Nat := (y, a.x)
```

```java
public static <A> Pair<A, BigInteger> pick(A a2, A y) { … a2.x() … }   // error: cannot find symbol x()
```

Fix: rename a type parameter that collides with a type name in scope (`A2`).

### N4. Definitions named like `Object`'s methods — compile error

Function identifiers get `escape` (keywords) only (Java.lean:1221), not
`objectMethods`. A static method with the signature of an `Object`
instance method fails:

```
@[leanto] def hashCode : Nat := 42          → error: hashCode() in Names2 cannot override hashCode() in Object; overriding method is static
@[leanto] def toString : String := "x"      → same for toString()
@[leanto] def wait (ms : UInt64) : UInt64   → error: wait(long) in Names2 cannot override wait(long) in Object
```

Fix: escape a function whose name and arity match an `Object` method
(`hashCode`/`toString`/`getClass`/`notify`/`notifyAll`/`wait` with 0
arguments, `wait` with 1 or 2, `equals` with 1 `Object`), or simply
every function named like one.

### K2. Modules differing only in case write the same file — packaging (silent)

`packageOf` lowercases and `className` capitalises (Java.lean:116–129),
so `Probe.Cases.Util` and `Probe.Cases.util` both become
`probe/cases/Util.java`. One overwrites the other silently, and the user
of the lost one fails to compile (`Probe/CaseRoot.lean`: "cannot find
symbol method upper"). Rare, but the loss is silent. Fix: detect equal
`modulePath`s in `generate` and report an error naming both modules.

### N5. A field named `CODEC` — compile error (nit)

A record component `CODEC` clashes with the static codec field: "record
component CODEC is already defined" (`Probe/KeywordsCodec.lean`). A
field `toJson` is handled (the method is left out). Fix: name the codec
field so it cannot collide, or escape a field named `CODEC`.

### P3. One global lock and 4 cache entries for string positions — perf (suspected)

`Rt.utf8Of` (Rt.java:152–171) takes `synchronized (UTF8_CACHE)` on every
call that is not on the last string used, and the 4 entries are shared by
all threads. More than 4 threads walking distinct non-ASCII strings
would evict each other's entries, re-encode on each call (O(n)) and
contend on the lock. Measured: 8 threads on this 2-core machine took
46 ms against 10 ms for one, which is consistent with CPU sharing alone;
no thrashing was observed. Not proven. Fix: a `ThreadLocal` cache.

### S1. Readability and lint (style)

- Error Prone 2.53.0 on `tests/java/gen` (`audit/java/errorprone.sh`):
  419 warnings, no errors. RedundantControlFlow 185 (a `continue;` ending
  every loop body), ClassInitializationDeadlock 108 (false positives: a
  sealed interface's `CODEC` initializer names its records only inside
  lambdas, but the noise will alarm users), AlreadyChecked 66,
  RefactorSwitch 20, OperatorPrecedence 17 (`a & b | c` without parens),
  UnusedVariable 7. ReferenceEquality 8 and ArrayRecordComponent 1 are
  in `Rt.java` and intentional (the `ASCII` sentinel, `Utf8Last`).
- SpotBugs 4.10.5 (`-effort:max -low`): EI_EXPOSE_REP/REP2 ×68 (H2), dead
  stores ×9, `Nm` (methods `CountBelow`, `SquareRoot` keep Lean's capital
  letter), SBSC (string `+` in a loop, `Aliasing.pushLen`: documented in
  costs.md).
- Generated text: `s + Character.toString((int) '!')` for `s.push '!'`
  (`s + "!"` would do); `BigInteger.valueOf(x).compareTo(BigInteger.valueOf(256)) < 0`
  for `x.toNat < 256` on a `UInt8`; temporaries `x3`, `x12` (757 in
  examples/); Lean internals in names and signatures
  (`build_LegacyRangeForInLoop(new Lean.Std_Legacy_Range(…))`, one
  allocation per loop); dot-namespaced functions printed as `Node_init`,
  `Cluster_run` (static methods on the record, `Node.init(…)`, would read
  as Java); lowercase enum constants (`Tier.basic`).

### S2. A curried result type is flattened in the API (ergonomics)

`@[leanto] def adder (n : Nat) : Nat → Nat := fun m => n + m` is exported
as `adder(BigInteger n, BigInteger m)`. Host code that expects Lean's shape
(`adder(5)` returning a function) finds a different signature. It is
consistent with other backends, but worth stating in docs/typescript.md's
Java counterpart (there is none: see below).

---

## No defect found

- **Semantics, differentially fuzzed** (`Probe/Fuzz.lean`, compiled Lean
  against Java, 3,000 seeds × 4 groups = 12,000 result lines, identical):
  random strings over an alphabet of 1- to 4-byte characters with
  U+E000, U+FFFF, U+D7FF, astral characters, tab and `ı`, through
  `length`, `utf8ByteSize`, `take`/`drop`/`takeEnd`/`dropEnd`, `<`,
  `==`, `compare`, `startsWith`/`endsWith`, `contains`, `replace`,
  `splitOn`, `intercalate`, `trimAscii`, `toList`, `find`,
  `toNat?`/`toInt?`, `takeWhile`/`dropWhile`, `Pos.Raw.get`/`isValid`,
  `mergeSort` on chars, `Char.isUpper`/`toUpper`, `String.ofList`,
  `Char.ofNat` of random values. `Int`: `/`, `%`, `emod`, `bmod`,
  `toNat`, `natAbs`, `sign`, `^`, `max`, negation, at magnitudes up to
  10³⁰. `Nat`: `-`, `/`, `%`, `testBit`, `>>>`, `<<<`, `&&&`, `|||`,
  `^^^`, `toDigits 16`, `min`, `∣`. `UInt8`/`16`/`32`/`64`: arithmetic,
  shifts by any amount, conversions between widths, `ofNat` of products,
  `==`.
- **Panics, `Except`, nested `Option`** (`Probe/Panics.lean`): `xs[i]!` on
  lists and arrays of structures, `head!`, `Option.get!`, `panic!` in a
  structure-valued function, `set!` out of range, `Except` do-chains and
  `tryCatch`, `Option (Option (Option Nat))`: values and stderr messages
  identical to Lean's.
- **Function values** (`Probe/Fns.lean`): 7-argument function types (an
  `Fn7` interface is generated on demand), partial application of
  top-level functions, a function returned by a function, functions in
  structure fields.
- **Keywords** (`Probe/Keywords.lean`): fields, constructors, functions,
  parameters and locals named `new`, `int`, `var`, `yield`, `record`,
  `switch`, `assert`, `public`, `goto`, `hashCode`, `getClass`, `toJson`,
  `static`, `enum`, `case`, `null`: all escaped correctly.
- **Derived keys** (`Probe/Keys.lean` `kMap`, `pairKey`, `pCmp`): a
  structure key with a `List`, an `Option (Option Nat)`, a `UInt64` at
  2⁶⁴−1 and an astral `Char`, built along different paths (`List.range`
  vs `reverse.reverse`, so `ArrayList` vs reversed views), compares and
  hashes equal. Pair keys with negative `Int` and astral strings work.
  Derived `Ord` on structures orders U+E000 after U+1D11E, as Lean does.
- **JSON details** (`harness/ProbeJson.java`): duplicate map keys are
  rejected, duplicate object members take the last (as `JSON.parse`),
  decoded lists are unmodifiable, an escaped lone surrogate is rejected.
  `Nat53` accepting `9007199254740990.6` as `9007199254740991`, `-0` and
  `4e0` matches what JavaScript's `Number.isSafeInteger(JSON.parse(…))`
  does, so it is consistent across languages (a cross-language decision,
  not a Java bug).
- `-Xlint:all -Werror` passes on every probe that compiles. PMap's version
  chain reasoning (concurrent updates of one old version from two
  threads each rebuild a private copy) holds on reading. Its `entrySet()`
  copies the whole map per call (`AbstractMap.equals`, `hashCode` and
  `forEach` from host code then cost a copy each): O(n) as they would be
  anyway.

## Notes for the fix agents

- W1 and F1 are in Lower/IR and affect every backend. Add their probes to
  the shared fixtures (`Fixtures/Unsupported.lean` for W1's error;
  `Fixtures/Regress.lean` for F1).
- N1/N2/N3/N4/K2 belong in one pass over Java.lean's naming. A test
  module with every JDK and runtime simple name used by the printer, as a
  type, a constructor, a module class and a function, would keep it fixed.
- H1–H5, J1–J3 together are "the boundary": a decision on
  copy-vs-document for host collections, and validation in decoders. The
  other backends' decoders share H5 (Lower drops `Fin`/`Vector`/proofs
  before any backend) and likely J1/J3 in their own forms.
- There is no docs/java.md (as docs/typescript.md is for TS): the Java
  API's preconditions (H2, H4) and the stack numbers (D1) have nowhere to
  live yet.
