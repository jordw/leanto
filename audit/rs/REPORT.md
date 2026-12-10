# Audit: the Rust backend (Leanto/Backend/Rust.lean, runtime/rs)

Audited main at 7ecf334 (2026-12-05) as a crate people would depend on, and
read the Rust parts of the unmerged branches rw/happy-seal, rw/rustic-crow
and rw/brisk-crane. Nothing in leanto was changed; every repro is in this
directory.

**How the findings were made.** Lean probe programs (`Probe/*.lean`, a host
project requiring leanto by path, like tests/host) are generated with
`leanto gen --to rs` and run: `run.sh <Module>` diffs Lean's own `report`
(`lake env lean --run`) against the generated crate's `report()`. Lean
computes every expected value; none is written by hand. Host programs
(`host/src/bin/*.rs`) call the generated crates the way an application
would (timings, untrusted JSON, host-built values). `pos/` calls
rw/rustic-crow's runtime directly against Lean at every byte offset.
`clippy.sh` runs stricter lints than bin/test.

Run everything from the repository root:

    bin/dev sh audit/rs/run-all.sh             # all probes and host repros (~10 min)
    bin/dev sh audit/rs/run.sh Num             # one probe: Lean vs Rust
    bin/dev sh audit/rs/clippy.sh > .lake/clippy.json && python3 audit/rs/clippy_summary.py .lake/clippy.json

`gen/<probe>/src/probe/*.rs` is the generated code of each probe as
committed (the runtime files are the same in every crate and are left out;
run.sh regenerates them).

## Status (2026-12-05, after the fixes)

| # | Status | What changed / what is open |
|---|---|---|
| R1 | fixed | A read under a primitive whose result borrows nothing (comparison, size, `contains`, arithmetic) no longer blocks a later move; `panic_unless` and by-value receivers are owned positions. `perf.setFor` (new), `setLoop`, `setField`, `stepLoop` grow as Lean's. |
| R2 | fixed | The JSON parser is a loop (2026-12-06; was a depth limit of 512): deep input is a value or a `DecodeError`, never a stack overflow, at any depth; tests/rs/tests/json_depth.rs. Also closes FZ-12 of audit/fuzz. |
| R3 | fixed | Recursive fields are `rt::Rec`s (2026-12-06; were `Arc`s, before that `Box`es): clones are O(1) (BoxClone 10,000 nodes 1.5 s → 2 ms; `perf.recShare`), and `Drop`, `==`, `Ord`, `Hash`, `Debug` and the codecs go at most `rt::DEEP_SEGMENT` levels deep on the stack, then on from a loop (the `Drop` is `Rec`'s, so generated matches still move fields out). A 1,000,000-link chain drops, compares, prints and round-trips through JSON on a 1 MiB thread: tests/rs/tests/deep_values.rs. |
| R4 | fixed | Expected types passed down (cons tails, pushes, map keys/values, generic calls, mapped lists), also in Go and Java; Fixtures/Literals.lean in all six languages. |
| R5 | fixed (Rust) | Rust-only IR pass `tailLoops`: such functions are loops (LoopRec 1,000,000 agrees). The other languages stay recursive: their closures would see later values (TS gave wrong results with the loop). |
| R6 | fixed | `leanto gen` rejects module names that collide after renaming, in all six languages (Leanto/Backend/Paths.lean). |
| R7 | fixed | The `()` store of Lean's inlined `modifyMUnsafe` is dropped from the IR; Fixtures/Modify.lean in all six languages. |
| R8 | fixed | Hand-written `BEq`/`Hashable`/`Inhabited` become `PartialEq`/`Hash`/`Default` impls calling the Lean instance; Fixtures/UserInstances.lean, tests/rs/tests/user_instances.rs. A hand-written `compare` is `lean_compare`, and `Ord` only when a `Std.LawfulBEqOrd`/`LawfulEqOrd` instance proves it agrees with `==` (2026-12-06; a coarser one used to break ties field by field, so `sort` and `<` disagreed with Lean): Fixtures/LeanCompare.lean, tests/rs/tests/lean_compare.rs. Open: generic types with a hand-written instance leave the traits out. |
| R9 | fixed | `Nat53`/`Int53` arithmetic saturates as `ofNat`/`ofInt` on host values past the bound (no overflow or panic). Go and Java not checked. |
| R10 | fixed | Subquadratic decimal parse (400,000 digits: 0.06 s, was 3.9 s). |
| R11 | fixed | Function values and codecs are `Send + Sync`; codecs of non-generic types cached in a `LazyLock`. Open: generic codecs are rebuilt per call. |
| R12 | fixed | `unwrap_or_default()` for empty defaults (Fixtures/Defaults.lean); the generated code is not blanket-`allow`ed. The reported one-arm `match` (`single_match`) did not reproduce (Probe/Match1.lean). |
| R13 | fixed (docs) | Hypotheses and `Fin`/subtype parameters of an `@[leanto]` function are listed under "Requires" in its Rust doc comment. No `debug_assert!` was added. |
| R14 | partly | `_at_Option` copies remain distinct types in Rust, but have the traits of the type they copy (2026-12-06; they derived structural ones that could disagree with a hand-written `==`): Fixtures/CopyTraits.lean, tests/rs/tests/copy_traits.rs. Open: one type for both (`pub type SlotAtOptionT<T> = Slot<Option<T>>`) needs the original type generated too. |
| R15 | fixed | Docstrings of functions, types, structure fields and constructors become `///` comments (`IR.Module.docs`; tests/rs/tests/api_shape.rs). |
| R16 | partly | A `String` parameter a function only reads is `&str`, public functions too (2026-12-06; bin/corpus's harness passes arguments with `Arg::get`). Open: other read-only types are still by value; `Clone` bounds, dictionaries instead of traits, eta-expansion unchanged (each a redesign of how generic code is printed). |
| R17 | fixed | `rust-version = "1.88"`, `license = "MIT"`, no non-additive feature for crates that use `Nat`/`Int` (package mode asks leanto-runtime for `bigint`). |
| R18 | partly | Liveness moves a call's arguments under any operand, finishes comparisons anywhere, and blocks a move in a struct literal only for its `..base` variable (2026-12-06): `redundant_clone` in tests/rs/gen 174 → 60, and bin/test fails if it rises above tests/rs/redundant-clones. Open: method receivers of most list primitives and `..base` clones. |
| R19 | fixed | Deep values (R3) and JSON (R2) no longer use the stack per level; tree and mutual recursion in generated functions were already loops past 200 (Leanto/Machine.lean). |
| R20 | fixed | Searches from an invalid position find nothing, as Lean's do; audit/rs/pos agrees at every offset. |
| R21 | partly | Per-field liveness: `nestedPush`/`perf.nestedField` is O(1) (a field moves while other fields are live). Open: `s ++ toString s.length` and consing onto a list also read in the same update still clone (the read comes after the moved operand). |
| R22 | not fixed | Style; `Box<Option<T>>` is now `Arc<Option<T>>` (same allocation for `None`). |

## Top 5 to fix first

1. **R1. Every `Array.set!` copies the whole array** (perf cliff, confirmed).
   `arr := arr.set! i v` in a loop is quadratic: 0.47 s vs Lean's 5 ms at
   n = 20,000, ×4 per doubling. It is the most common array-update idiom, and
   its index need not read the array: the bounds check leanto adds does.
2. **R2. `from_json` aborts the process on nested input** (crash at the host
   boundary, confirmed). 20 KB of `[` on a 2 MiB worker thread (200 KB on
   the main thread) is a stack overflow (abort, not a panic), in every
   generated type's decoder, before any type checking.
3. **R3. Values of recursive types are `Box` trees: cloning deep-copies,
   dropping recurses** (perf cliff and crash, confirmed). A recursion that
   reads a subtree twice is quadratic (1.5 s vs Lean's 9 ms at 10,000
   nodes); dropping a 1,000,000-node value, or `==` on two 100,000-deep ones,
   overflows the stack. Lean shares and frees such values without recursion.
4. **R4. UIntN literals print as `Nat::from(n)` without an expected type**
   (compile error, confirmed). `[1, 2] : List UInt8`, `#[1] : Array UInt32`,
   `m.insert 5 1` on a `HashMap UInt8 _`, a list field of a structure literal,
   a generic function at `UInt8`: 8 of the 22 probed functions do not compile.
5. **R5. A `for` loop whose body builds a closure is a recursive function**
   (crash, confirmed). 100,000 iterations overflow the stack; Lean runs it as
   a loop. Rust's `move` closures make the loop form safe.

Then R6 (two Lean modules silently map to one Rust file: wrong result) and R7
(`Array.modify` in a loop does not compile).

## Ranked findings

Severity: wrong result > crash > compile error / type unsoundness > perf
cliff > ergonomics > style. Status: **confirmed** (reproduced here) or
**suspected** (from reading only).

| # | Finding | Severity | Status |
|---|---|---|---|
| R1 | `set!` (and every `!` accessor's bounds check) clones the array: quadratic loops | perf cliff | confirmed |
| R2 | JSON parser recursion: nested input aborts any `from_json` | crash (host boundary, DoS) | confirmed |
| R3 | Recursive types as `Box`: O(n) clones make recursions quadratic; recursive `Drop`/`==` overflow | perf cliff + crash | confirmed |
| R4 | UIntN literals default to `Nat` where the expected type is dropped | compile error | confirmed |
| R5 | `for` loop with a closure in its body stays recursive | crash | confirmed |
| R6 | Lean modules differing in case/underscores map to one `.rs` file, silently | wrong result | confirmed |
| R7 | `Array.modify` inside a `for` loop: `b.set(&i, ())` | compile error | confirmed |
| R8 | Derived `PartialEq`/`Ord`/`Hash` contradict the type's own Lean `BEq`/`Ord` | type unsoundness (API) | confirmed |
| R9 | `Nat53`/`Int53` are bare `u64`/`i64`: host values past the bound overflow | type unsoundness (host boundary) | confirmed |
| R10 | Decoding a long `Nat` digit string is quadratic (400 KB: 3.9 s) | perf cliff (host boundary, DoS) | confirmed |
| R11 | Function values and every `Codec` are `!Send + !Sync`; codecs rebuilt per call | ergonomics | confirmed |
| R12 | `cargo clippy -- -D warnings` (bin/test's own gate) fails on ordinary code | style (breaks CI) | confirmed |
| R13 | Proof preconditions erased from signatures; panics on host input, undocumented | ergonomics / type unsoundness | confirmed |
| R14 | Generic structure at an `Option` is a separate mangled type (`BoxAtOptionNat`) | ergonomics | confirmed |
| R15 | Lean docstrings dropped; no docs on any type, field or variant | ergonomics | confirmed |
| R16 | By-value API, `Clone` bounds everywhere, dictionaries instead of traits, eta-expanded closures | ergonomics | confirmed |
| R17 | Cargo.toml: no `rust-version` (needs ≥ 1.88), non-additive `bigint` feature, no license, one runtime copy per crate | ergonomics (hygiene) | confirmed |
| R18 | 110 redundant clones in the fixture crate, some forcing O(n) copies | perf (linear factor) | confirmed |
| R19 | Tree and mutual recursion overflow at modest depth (documented) | crash (documented) | confirmed |
| R20 | rw/rustic-crow: `str_find`/`str_rev_find`/`str_find_str` panic on a mid-character position | crash (host boundary) | confirmed |
| R21 | Documented gaps measured: nested field push ×7 per doubling; string append while reading its length; cons while reading the list | perf cliff (documented) | confirmed |
| R22 | Style: `Box<Option<T>>`, single-constructor types as enums, `Result_`/`type_2` names, 24 s release build of the fixture crate | style | confirmed |

What was checked and found right is at the end ("Verified").

---

### R1. Every `Array.set!` copies the whole array (perf cliff, confirmed)

`Probe/Perf.lean`, `host/src/bin/perf.rs`, `lean/PerfLean.lean`:

```lean
@[leanto] def setBangLoop (n : Nat) : Nat := Id.run do
  let mut arr := (List.replicate n 0).toArray
  for i in [0:n] do
    arr := arr.set! i (i + 1)
  return arr.size + arr[n / 2]!
```

Generated (gen/perf/src/probe/perf.rs):

```rust
(b, i) = (rt::panic_unless(i < b.length(), &String::from("Error: index out of bounds"),
          b.clone().set(&i, &i + 1)), &i + &range.step);
```

`b.clone()` makes the `Arc` shared, so `set` (`Arc::make_mut`) copies all
n elements on every iteration.

| | n = 20,000 | n = 40,000 |
|---|---|---|
| Lean (`lean --run`, interpreted) | 5 ms | 10 ms |
| Rust (release) | 0.47 s | 1.89 s (×4.0) |

Same for a tail-recursive `setBangRec` (×4.1). The same shape is in the
committed snapshot: tests/rs/gen/src/fixtures/regress.rs:1040 (`set_bang`),
:1035 (`erase_bang`), :754-755 (`set_cell`). docs/costs.md says Rust's
`array_set` is O(n) only "when the index or value reads the array"; with
`set!` the bounds check always reads it.

**Cause.** Leanto/Backend/Rust.lean:286-292 (`movable`): a read may move only
if every other read of the variable in the statement is in a value context
(`vctx`). `panic_unless` is not in `valuePrims` (Rust.lean:260), and the
condition `i < b.length()` is a borrow, so the move is refused. Rust
evaluates the arguments left to right and the condition is a finished
`bool`, so moving `b` in the third argument is sound.

**Fix.** In `occs`/`movable`, treat reads under primitives that return a
`Copy` value (comparisons, `length`, `is_empty`, `contains`) as finished
borrows that do not block a later move, and add `panic_unless`/`panic` to
`valuePrims`. That should also remove most of R18. Add `set!` in a loop to
Fixtures/Perf.lean so `bin/test --perf` keeps it linear.

### R2. `from_json` aborts the process on nested input (crash, confirmed)

`host/src/bin/json_depth.rs` decodes `[[[…]]]` with `Chain::from_json`
(any generated type would do):

```
json_depth 1000           -> rejected: $: expected a Chain (an object with a "tag"), got an array
json_depth 100000         -> thread 'main' has overflowed its stack / fatal runtime error: stack overflow, aborting
json_depth 10000 thread   -> (2 MiB thread, as in thread pools and async runtimes) same abort
```

A stack overflow is an abort, not a panic: `catch_unwind` cannot stop it,
so a 20 KB request body kills a server. The decoders of recursive types,
`to_json`, and derived `Debug` recurse the same way.

**Cause.** runtime/rs/rt.rs:1618 `JsonParser::value` recurses once per `[`
or `{` with no depth limit.

**Fix.** A depth limit in the parser (e.g. 512, as serde_json's default 128
recursion limit does) that returns a `DecodeError`, or an explicit-stack
parser. The generated decoders of recursive types then stay within the
limit too.

### R3. Recursive types are `Box` trees: O(n) clones, recursive drop (perf cliff + crash, confirmed)

An inductive that holds itself gets `Box<T>` fields (Rust.lean:1941,
`boxedFields` at :667). `Box` is an owned tree, so:

**(a) Clone deep-copies.** Generated code clones a value it uses twice,
which for a `Box` tree copies every node, where Lean bumps a reference
count. `Probe/BoxClone.lean`:

```lean
@[leanto] def countLinks : Chain → Nat
  | .nil => 0
  | .link _ r => (if isNil r then 0 else 1) + countLinks r
```

```rust
let y = if is_nil(rest.clone()) { Nat::from(0) } else { Nat::from(1) };   // copies the whole rest
```

`host/src/bin/box_clone.rs` against `lean/BoxLean.lean`:

| | n = 5,000 | n = 10,000 |
|---|---|---|
| Lean | 3 ms | 9 ms |
| Rust | 0.35 s | 1.50 s (×4.3) |

The committed snapshot has the same: tests/rs/gen/src/fixtures/cases.rs:237
clones a tree three times to compute its size, depth and labels.

**(b) Drop and derived `==` recurse.** `Probe/Deep.lean`
(`run.sh Deep dropCase`, `eqCase`; `host/src/bin/drop_depth.rs`):

```lean
@[leanto] def chainFirst (n : Nat) : Nat :=
  match build n .nil with      -- `build` is a loop; the chain is never walked
  | .nil => 0
  | .link k _ => k
@[leanto] def chainEq (n : Nat) : Bool := build n .nil == build n .nil
```

Lean: `chainFirst 1000000` = 0, `chainEq 100000` = true. Rust: stack overflow
in both (the compiler-generated `Drop` of `Box<Chain>`, and
`#[derive(PartialEq)]`). Lean frees objects with a work list, never by
recursion.

**Fix.** Hold recursive fields in `Arc<T>` (or an `Rc`-like shared pointer),
not `Box<T>`: clones become O(1) as in Lean, and matching can use
`Arc::unwrap_or_clone` to move out when unique, as `List` already does. Give
each recursive type a `Drop` that unlinks children into a `Vec` work list
(only when the `Arc` is unique), and generate `PartialEq`/`Hash`/`Ord` with
an explicit stack, or at least not derive them recursively. Taking a
read-only parameter by reference (`is_nil(&rest)`) would fix (a) for that
call only.

### R4. UIntN literals print as `Nat::from(n)` without an expected type (compile error, confirmed)

`Probe/ULit.lean` (`run.sh ULit`), 22 functions; these 8 fail (10 errors,
E0308 and E0599):

```lean
@[leanto] def inList : List UInt8 := [1, 2]              -- List::cons(Nat::from(1), …) in List<u8>
@[leanto] def inArray : Array UInt32 := #[1, 2]          -- List::new().push(Nat::from(1))
@[leanto] def mapKey (m : HashMap UInt8 Nat) := m.insert 5 1   -- m.insert(Nat::from(5), …)
@[leanto] def mapVal (m : HashMap Nat UInt8) := m.insert 5 1
@[leanto] def mapGet (m : HashMap UInt8 Nat) : Nat := m.getD 5 0
@[leanto] def mkS : S := { a := 1, b := [2, 3] }         -- b : List UInt8
@[leanto] def genAt : List UInt8 := gen 3                -- gen_(Nat::from(3))
@[leanto] def lam : List UInt8 := [1, 2].map (· + 1)     -- Nat has no wrapping_add
```

`Probe/Odd.lean` (`u8s`, `sumU8 [200, 100]`) and the first version of
`Probe/Num.lean` (a `List (UInt8 × UInt8)` of literals) fail the same way.
Pairs, `some`, `.ok`, `if` branches, `getD` defaults and comparisons work.
Lean accepts all of these, and leanto reports no error: the crate does not
build.

**Cause.** IR literals are untyped (`.lit (.nat n)`); Rust.lean:1016-1042
(`litP`) prints `Nat::from(n)` when `exp` is `none`. Several printers drop
`exp`: `list_cons` prints its tail with `v t` (Rust.lean:1475), `map_insert`
its key and value with `v k`/`v x` (:1588), `map_get_d` the key with `rf k`
(:1592), `array_push` takes the element type from the receiver's
`typeOf` (which is `List<Nat>` for a literal), `callP` substitutes type
variables only from argument types (:1085-1096).

**Fix.** Type literals in the IR (Lower knows the type: `.lit (.uint bits n)`
or a typed wrapper), or pass the expected type down every printer (tail of
`list_cons` = the whole list's type, map key/value types from the map's
`typeOf`, unify call parameter types with the expected result type).

### R5. A `for` loop whose body builds a closure stays recursive (crash, confirmed)

`Probe/LoopRec.lean` (`run.sh LoopRec`):

```lean
@[leanto] def loopCapture (n : Nat) : Nat := Id.run do
  let mut fs : List (Nat → Nat) := []
  for i in [0:n] do
    fs := (fun x => x + i) :: fs
  return fs.length
```

Lean: `loopCapture 1000000` = 1000000. Rust: stack overflow, already at
n = 100,000 (release):

```rust
pub(crate) fn loop_capture_legacy_range_for_in_loop(range: StdLegacyRange, b: List<Arc<dyn Fn(Nat) -> Nat>>, i: Nat) -> … {
    if i < range.stop {
        loop_capture_legacy_range_for_in_loop(range.clone(), List::cons({ let i = i.clone(); Arc::new(move |x3: Nat| x3 + &i) … }, b), &i + &range.step)
    } else { b }
}
```

**Cause.** Leanto/Lower.lean:2099-2103: "A loop rebinds its parameters, so a
lambda that captures one would see later values: keep such functions
recursive." That holds for languages whose closures capture variables by
reference; Rust's printer already writes `move` closures over a fresh clone
(`let i = i.clone(); Arc::new(move …)`), so the loop form is safe there.

**Fix.** Make the decision per backend (loop for Rust, and for the others
bind a fresh per-iteration `const` that the closure captures), instead of
falling back to recursion for everyone.

### R6. Two Lean modules can map to one Rust file, silently (wrong result, confirmed)

`Probe/Mods.lean` imports `Probe.Mods.HTTPServer` (`port := 80`) and
`Probe.Mods.HttpServer` (`port := 8080`) and reports both:

```
leanto gen: wrote .lake/modsgen/src/probe/mods/http_server.rs
            wrote .lake/modsgen/src/probe/mods/http_server.rs
Lean: [80, 8080]     Rust: [8080, 8080]
```

The crate compiles and returns the wrong value; nothing warns. (The probe's
second module is now `Probe.Mods.Http_Server`, also `http_server.rs`: two
files differing only in case cannot both be in the repository, since macOS
checkouts merge them.) Fields and
functions get this check ("differ only in case or underscores … rename one
of them"); module paths do not.

**Cause.** Rust.lean:69-71 (`modPath`/`modFile`): `snakeId` per component,
with no collision check. Probably the same in the other snake-casing
backends (Ruby, Python, Go): not checked.

**Fix.** Reject, with a located error, two modules whose paths are equal
after `modPath` (as for fields), or disambiguate (`http_server_2`).

### R7. `Array.modify` inside a `for` loop does not compile (compile error, confirmed)

`Probe/Modify.lean`:

```lean
@[leanto] def modifyLoop (n : Nat) : Nat := Id.run do
  let mut arr := (List.replicate n 0).toArray
  for i in [0:n] do
    arr := arr.modify i (· + 1)
  return arr.size + arr[n / 2]!
```

```rust
let v = b.at(&i);
let xs_ = b.set(&i, ());          // error[E0308]: expected `Nat`, found `()`
xs_.set(&i, v + 1)
```

Inside the loop's specialisation, Lean's own `Array.modify` body is inlined
(it stores `unsafeCast ()` in the slot to keep the array unique), and the IR
carries `array_set b i (lit unit)` (`leanto dump-ir Probe.Modify`). The
`array_modify` primitive (Lower.lean:112) is bypassed. Dynamic languages
accept the `()`; Rust does not.

**Fix.** Map Lean's `Array.modifyMUnsafe`/`modifyM` (or whatever the spec
inlines) to `array_modify`, or reject an ill-typed `array_set` in Lower
with a located error.

### R8. Derived traits contradict the type's own Lean instances (type unsoundness in the API, confirmed)

Every generated type derives `Clone, Debug, PartialEq, Eq, PartialOrd, Ord,
Hash` (Rust.lean:1937-1938), structurally, even when the Lean type has its
own `BEq` or `Ord`. Generated functions use the Lean instance (correctly:
`run.sh Eq` agrees); a host using `==`, `<`, `sort`, `BTreeMap` or
`HashSet` gets the derived one. `Probe/Eq.lean`, `host/src/bin/derived_traits.rs`:

```
Lean `a == b` (generated key_eq): true       Key has a case-insensitive BEq
Rust `a == b` (derived PartialEq): false
Lean `x < y` (generated rev_lt):  false      Rev has a reversed Ord
Rust `x < y` (derived Ord):       true
```

**Fix.** When a type has a user `BEq`/`Ord`/`Hashable` instance, implement
`PartialEq`/`Ord`/`Hash` by calling it (or do not implement them), and
derive only when the instance is derived. Also implement `Default` from a
user `Inhabited` (not derived today).

### R9. `Nat53`/`Int53` are bare `u64`/`i64` (type unsoundness at the host boundary, confirmed)

In Lean a `Nat53` carries a proof that it is at most 2^53 − 1; the Rust API
takes any `u64`. `Probe/Bounded.lean`, `host/src/bin/bounded.rs`:

```
release: add_n(u64::MAX, 1) = 0          add_i(i64::MAX, 1) = -9007199254740991
         neg_i(i64::MIN) = -9223372036854775808
debug:   panicked at rt.rs:1492: attempt to add with overflow   (add_n53)
         panicked at rt.rs:1515: attempt to add with overflow   (add_i53)
         panicked at probe/bounded.rs:23: attempt to negate with overflow  (i53_neg)
```

**Cause.** rt.rs:1491 `add_n53` (`a + b`), :1514 `add_i53`, Rust.lean:1498
(`i53_neg` as `-x`) rely on the bound the host never had to respect.

**Fix.** Newtypes `Nat53(u64)`/`Int53(i64)` with `TryFrom` (the JSON
decoder already checks the bound), or saturating arithmetic in rt.rs
(`saturating_add`, `checked_neg`) so out-of-range input saturates like
`Nat53.ofNat`.

### R10. Decoding a long `Nat` is quadratic (perf cliff at the host boundary, confirmed)

`host/src/bin/nat_digits.rs`, `nat_codec().decode("\"99…9\"")`:

```
 50000 digits: 0.077 s    100000: 0.264 s    200000: 0.957 s    400000: 3.859 s
```

A 4 MB field costs minutes of CPU. rt.rs:1948 `nat_codec` → `FromStr`
(rt.rs:148) → num-bigint's decimal parse, which is quadratic. `to_string`
of the same values is fast.

**Fix.** A digit limit on decode (configurable), or a subquadratic
divide-and-conquer parse.

### R11. Function values and codecs are `!Send + !Sync` (ergonomics, confirmed)

`Arc<dyn Fn(…)>` without `+ Send + Sync` (Rust.lean:739; rt.rs:1876-1877 for
`Codec`). `host/src/bin/send_sync.rs`: `Nat`, `List<Nat>`, `Pair<Nat,
String>` are `Send + Sync`; a structure with a function field (`Handler`)
and every `Codec<T>` are not (E0277 when the commented lines are enabled).
Consequences: such values cannot cross threads; a codec cannot be kept in
a `static`/`LazyLock`, so `to_json`/`from_json` rebuild the codec tree (one
`Arc` per field codec) on every call, and the encoder of a structure
builds its fields' codecs again for every value it encodes (e.g.
`crate::rt::list_codec(crate::rt::nat_codec()).encode_into(…)` inside the
closure). lib.rs allows `clippy::arc_with_non_send_sync` to hide this.

**Fix.** `Arc<dyn Fn(…) + Send + Sync>` everywhere (Lean closures are pure),
then cache codecs in `LazyLock`s.

### R12. `cargo clippy -- -D warnings` fails on ordinary code (style, breaks CI, confirmed)

bin/test runs clippy `-D warnings` on the fixture crate only. On the probe
crates: `Probe/Own2.lean` `optSelf` (`o.getD []`) gives
`o.clone().unwrap_or(List::new())`, rejected by `clippy::unwrap_or_default`
(gen/own2/src/probe/own2.rs:123). A host whose CI uses `-D warnings` fails
on generated code. lib.rs's `#![allow(…)]` list (11 lints) is curated
against the fixtures only.

**Fix.** Print `unwrap_or_default()` for a default that is `List::new()`,
`Nat::ZERO`, `String::new()` or `Map::new()`; and since generated code is
not meant to be edited, allow `clippy::all` (and `clippy::pedantic`,
`clippy::nursery`) in generated modules, keeping the strict gate for
leanto's own tests.

Stricter lints over tests/rs/gen (`clippy.sh`, clippy-summary.txt): 2,340
diagnostics with pedantic + nursery + `missing_docs`; rustc's `unused`
group is clean. The ones that matter for users are `redundant_clone` (110,
R18), `needless_pass_by_value` (343, R16), `missing_docs` (336, R15),
`or_fun_call` (21: `unwrap_or(Nat::from(999))`, harmless since Lean is
strict too), `option_option` (9). The rest (`must_use_candidate`,
`redundant_else`, `needless_continue`, `use_self`) are style.

### R13. Proof preconditions are erased from signatures (ergonomics, confirmed)

`Probe/Pre.lean`:

```lean
@[leanto] def getAt (xs : Array Nat) (i : Nat) (h : i < xs.size) : Nat := xs[i]
@[leanto] def finGet (xs : Array Nat) (i : Fin xs.size) : Nat := xs[i]
@[leanto] def pos (n : {k : Nat // 0 < k}) : Nat := 100 / n.val
```

```rust
pub fn get_at(xs: List<Nat>, i: Nat) -> Nat { xs.at(&i) }   // panics "leanto: index in range" if i is out of range
pub fn fin_get(xs: List<Nat>, i: Nat) -> Nat { xs.at(&i) }
pub fn pos(n: Nat) -> Nat { 100 / n }                          // n = 0 is accepted and returns 0
```

Nothing in the signature or docs says that `i < xs.len()` is required.
rt.rs:1053 and :1343 (`at`) `expect`; a host calling with a bad index gets
a Rust panic, which Lean code can never produce.

**Fix.** Write the erased hypotheses into the doc comment (`/// Requires:
i < xs.size`, `# Panics`), and optionally a `debug_assert!` on entry.

### R14. A generic structure at an `Option` type is a separate, mangled type (ergonomics, confirmed)

`Probe/Shape.lean`: `Box' Nat` is `Box_<Nat>`, but `Box' (Option Nat)` is
`BoxAtOptionNat`, a different type with its own codec (whose errors say "a
Box__at_OptionNat (an object)"). Rust's `Option` nests, so the copy is only needed by
TypeScript, Ruby and Python (design.md §3.3), but it leaks into the Rust
API: a host cannot write code over `Box_<T>` for both. On rw/happy-seal the
copy becomes generic (`HolderAtOptionT<T>`, tests/rs/gen/src/fixtures/
generic_option.rs), still distinct from `Holder<Option<T>>`.

**Fix.** Skip the `_at_Option…` copies for Rust (as `eraseOptionBoxes`
already does for the primitives), or emit `pub type BoxAtOptionNat =
Box_<Option<Nat>>`.

### R15. Lean docstrings are dropped (ergonomics, confirmed)

`/-- Built by a tail-recursive loop … -/` on `Probe.Deep.build` becomes only
`/// Lean: \`Probe.Deep.build\` (Probe/Deep.lean:10)`. Types, fields and
variants get no doc at all (336 `missing_docs` in the fixture crate).
rustdoc of a generated crate documents nothing the Lean author wrote.

**Fix.** Copy `findDocString?` of each declaration, structure field and
constructor into `///`.

### R16. API shape: by value, `Clone` everywhere, dictionaries, eta-expansion (ergonomics, confirmed)

From the generated code (gen/generic, tests/rs/gen):

- Every function takes every argument by value (`same_amount(a: Money, b:
  Money) -> bool`): hosts clone to keep their values. 343
  `needless_pass_by_value` in the fixture crate.
- Every type parameter gets `Clone` (`swap<A: Clone, B: Clone>`), and
  `Clone + 'static` when the function has a closure.
- Type classes are dictionary structs (`max_by(inst: Ord<A>, …)`, `BEq {
  beq: Arc::new(…) }`), not trait bounds: a Rust caller builds the
  dictionary by hand (tests/rs/tests/classes.rs:36-38).
- A Lean function returning a function is eta-expanded: `def adder (n : Nat)
  : Nat → Nat` is `pub fn adder(n: Nat, x: Nat) -> Nat`; a host cannot get
  `adder n` as a value.
- `do` blocks in `Except` with binds become nested `Arc::new(move |…|)`
  continuations (`except_bind_at_option_nat`) rather than `?`.

**Fix (incremental).** Borrow parameters that are only read (`&T`; the
liveness analysis knows); map `BEq`/`Ord`/`Hashable`/`ToString` dictionaries
of derived instances to trait bounds; keep the Lean arity for functions
whose declared type returns a function.

### R17. Cargo.toml hygiene (ergonomics, confirmed)

Rust.lean:2355-2363 writes:

```toml
[package]
name = "probe_num"      # from the module name; `Probe.Gen` gives "probe_gen_"
version = "0.1.0"
edition = "2024"
publish = false
[dependencies]
num-bigint = { version = "0.5", optional = true }
…
[features]
default = ["bigint"]
bigint = ["dep:num-bigint", "dep:num-integer", "dep:num-traits"]
```

- No `rust-version`: rt.rs uses let-chains (rt.rs:224 `if let … && let …`),
  stable since Rust 1.88, while edition 2024 alone suggests 1.85. Older
  toolchains get syntax errors instead of cargo's MSRV message.
- `bigint` is not additive: `cargo build --no-default-features` on a crate
  that uses `Nat` fails with `unresolved imports crate::rt::Int,
  crate::rt::Nat` (gen/num). A dependent with `default-features = false`
  breaks. The feature should only exist for crates that can build without it.
- No `license`, `description`, `repository` (needed to publish; `publish =
  false` blocks it anyway).
- Each generated crate has its own `rt` module (`pub mod rt`), so `Nat`,
  `List`, `Map` of two generated crates are different types: a host using
  two leanto crates converts between them by hand (known: README "Not yet:
  published runtime packages").

### R18. Redundant clones (perf, linear factor; confirmed by clippy)

`clippy::redundant_clone` finds 110 in the generated fixture crate
(clippy-summary.txt). Some force a full copy because the clone makes an
`Arc` shared just before an update:

```rust
return (acc.clone(), acc.clone().reverse());                         // fixtures/aliasing.rs:101: copies acc to reverse it
let y = if is_nil(rest.clone()) …                                    // R3
(n, acc) = (n2.clone(), Chain::Link { n: n2.clone(), … })            // Probe/Deep build
```

Same root cause as R1 (Rust.lean:286-292).

### R19. Tree and mutual recursion use the host stack (crash, documented)

`run.sh Deep spineCase`: `size` (two recursive calls) on a 100,000-deep
left spine overflows; `run.sh Deep evenCase`: mutual `isEven 1000000`
overflows (Lean: both fine; `evenSmall`, 100,000, works). docs/
limitations.md documents both; listed for the numbers.

### R20. rw/rustic-crow: searches panic on a mid-character position (crash at the host boundary, confirmed)

`pos/run.sh` checks rw/rustic-crow's `str_get`, `str_is_valid`, `str_prev`
and `str_extract` against Lean's `String.Pos.Raw` functions at every byte
offset of six strings (including past the end): all 344 lines agree.
`pos/src/bin/find_mid.rs`: `str_find("é!", …, 1)`, `str_rev_find`,
`str_find_str` panic ("byte index 1 is not a char boundary";
rt.rs on the branch:846, :854, :862) because they slice `s[i..]`. Lean's
`String.Pos` is valid by construction, so only a host passing a bare `Nat`
reaches this, but the other position functions tolerate any offset.
**Fix:** start the search at the next char boundary, or return Lean's value
for an invalid position.

### R21. Documented gaps, measured (perf cliffs, documented)

- Nested field push (`{ o with inner := { o.inner with arr := o.inner.arr.push i } }`
  in a loop, `Probe/Perf.lean` `nestedPush`): ×7.1 per doubling, 1.8 s at
  n = 40,000 (`let x4 = b.inner.clone();`). Documented on rw/brisk-crane
  (costs.md "A field of a field pushed to in a loop … Rust moves whole
  variables, not fields").
- `s := s ++ toString s.length` in a loop (`Probe/Own.lean` `strAndLen`):
  `b.clone() + &rt::str_length(&b).to_string()`. Documented ("appending to
  a string that is also read in other ways").
- `{ s with xs := i :: s.xs, n := s.n + s.xs.length }` (`stUpdateLoop`):
  clones `s.xs` and conses onto the shared copy. Documented ("consing onto
  a list that is also read").

All three would be linear if the read (`length`) were evaluated into a
`let` before the update. Lean's LCNF already orders it that way, and Rust
allows it since the read returns a `Copy` value (the R1 fix).

### R22. Style (confirmed by reading the probes' output)

- A field holding an `Option` of the type itself is `Box<Option<Node>>`
  (gen/rec), which allocates for `None`; `Option<Box<Node>>` would not.
- A single-constructor inductive is an `enum` with one struct variant
  (`Node::Mk { … }`), not a `struct`.
- Reserved names get a trailing `_` (`Result_`, `Vec_`, `Box_`, `Some_`
  variant), and a function whose name collides becomes `type_2`; raw
  identifiers (`r#type`) would keep Lean's names for functions and fields.
- Compile time and size: the 13,233-line fixture crate builds in 24 s in
  release on 2 cores (2.9 s `cargo check`); its release rlib is 10 MB. A
  crate with one 30-line module still compiles rt.rs + lean.rs (3,039
  lines): 2.3 s in release.
- No `unsafe` anywhere (good); no `#![forbid(unsafe_code)]` to promise it.

## Verified (no defect found)

- **Nat/Int semantics**, small and big, at the u64/i64 boundaries
  (`run.sh Num`, 50 cases; `run.sh Fuzz`, 3,000 random pairs of 0 to 200
  bits): `+ - * / %`, truncated `Nat` subtraction, division and modulo by
  zero, `^`, `&&& ||| ^^^`, shifts, comparisons, `Int` Euclidean `/` and `%`
  (with `i64::MIN / -1`), `toNat`, `natAbs`, `emod`/`ediv`, `sign`, negation.
  `Int.tdiv`/`fdiv`, `Nat.gcd`/`log2`, signed `Int32` are rejected by leanto
  with located errors (fine).
- **UIntN**: wrapping `+ - *`, division and modulo by zero, shifts by ≥ the
  width (taken modulo the width, as Lean), `~~~`, `ofNat` of numbers past
  2^64, conversions between widths (`run.sh Conv`).
- **Strings and Char** (`run.sh Str`, 251 lines; `run.sh StrConv`):
  `length`, `splitOn` (empty, overlapping and multi-byte separators),
  `replace` with an empty pattern, `take`/`drop`/`takeEnd`/`dropEnd`,
  `trimAscii`, `startsWith`/`endsWith`, `dropPrefix?`/`dropSuffix?`,
  `<`, `toUTF8`, `Char.ofNat` on surrogates and past U+10FFFF,
  `Char.toUpper`/`toLower`/`isAlpha` (ASCII-only, as Lean) on `ß`, `ǅ`, `İ`.
- **User instances inside generated code** (`run.sh Eq`): a custom `BEq`
  in `List.contains`, a custom `Ord` in `max`/`<`, a custom `Inhabited` as
  the default of `xs[i]!`/`head!`; maps keyed by a non-structural `BEq` are
  rejected with a clear error. Panics print Lean's message and return the
  default.
- **Nested `Option`, `Except`, `do` in `Except`** (`run.sh Generic`,
  `run.sh ExcFold`).
- **Names**: keywords and prelude names as types, fields, constructors and
  parameters (`Result`, `Vec`, `Some`, `None`, `Box`, `self`, `type`,
  `move`, `match`, `fn`, `loop`), Unicode and `?`/`'` identifiers, a user
  `Ordering` next to Lean's, functions `type` and `type_` (`run.sh Names`,
  `Clash`, `Odd` minus R4), a module named `Match`.
- **Liveness**: 20 aliasing shapes, none a use-after-move (`run.sh Own`,
  `Own2`): a list captured by a closure and used after, a field and its
  structure passed to one call, fields swapped, a value moved into a tuple
  twice, `match xs, xs`, arrays snapshotted inside a loop.
- **Recursive types**: through `Option`, `Prod`, `Except`, `List`, mutual
  inductives (`run.sh Rec`); structural recursion with one call per step and
  tail recursion at depth 1,000,000 (`run.sh Deep chainCase`, `sumCase`).
- **Visibility**: a non-tagged structure in a tagged signature is made `pub`
  (`run.sh Vis`).
- **Branches**: rw/rustic-crow's position functions agree with Lean at every
  byte offset (R20 aside). rw/brisk-crane's ownership pass (Leanto/Own.lean)
  runs for ts/rb/java/go only and does not change Rust
  output (rw/brisk-crane Main.lean:80). rw/happy-seal changes Rust only through R14's copies.
