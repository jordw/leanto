# Audit: the Ruby backend (Leanto/Backend/Ruby.lean, runtime/rb)

Audited `main` at efa0ee2 (2026-12-05), with Ruby 3.4.7 and Lean 4.36.0 in
the dev image. No leanto code or snapshot was changed: everything is under
`audit/rb/`.

## Contents

- **Top 5 to fix first**, then **every finding, ranked**. Each finding has a
  minimal repro (Lean source, the generated Ruby, and Lean's result against
  Ruby's), the leanto code responsible (file:line), and a suggested fix.
- *Confirmed* means a repro in this directory shows the failure. *Suspected*
  means it was reasoned from the code and not reproduced.
- **What was checked and held** lists the areas that came out clean, so the
  findings can be read against what was covered.

## How to run

```sh
bin/dev sh audit/rb/run.sh            # build probe/, regenerate gen/, regenerate and run expect/*.rb
bin/dev sh audit/rb/run.sh Coll       # one probe
bin/dev ruby -w audit/rb/<repro>.rb   # one standalone repro (uses the committed gen/)
bin/dev sh audit/rb/warnings.sh       # load all generated Ruby with every warning category, YJIT and frozen literals
```

- `probe/` is a host Lean project, like tests/host. It requires leanto by
  path and has three libraries: `Probe` (the probes), `Other`, and
  `Comparable`.
- `probe/expect/X.lean` prints one Ruby line per check:
  `chk(label, -> { ruby call }, expected)`. Lean computes `expected` and
  `probe/Probe/Rb.lean` renders it as a Ruby literal. No expected value is
  written by hand.
- `expect/x.rb` is the generated check script, and `harness.rb` reports each
  mismatch.
- `gen/`, `gen-other/` and `gen-comparable/` are the `leanto gen --to rb`
  output, committed so the repros can be read and run without Lean.

**Totals: 14,306 checks against Lean, 23 mismatches.** All 23 come from
findings 1, 7, 10 and 18 below.

| probe | checks | mismatches |
|---|---|---|
| num (Nat/Int/UIntN/Fin arithmetic over edge values, incl. bignums) | 3,605 | 14 (USize, #10) |
| str (String/Char over non-ASCII, combining marks, ß, İ, ǅ, NBSP, VT/FF, NUL, U+2028, emoji, splitOn/replace/trim/toNat?/positions) | 5,269 | 0 |
| coll (lists, arrays, compound map keys, nested Option, Except, panics) | 338 | 4 (eraseDups, #1) |
| big (bignum indices, counts, shifts, positions: 2^62 to 2^70) | 110 | 0 |
| json (encode against `Leanto.EncodeJson`, round trips) | 16 | 0 |
| fuzz (seeded: persistent map/array/state histories, splitOn/replace/find/extract/next/prev) | 4,920 | 0 |
| names2 (keyword and builtin names) | 22 | 0 |
| closure, long, mapget | 26 | 5 (stack: #7, #18) |

## Status

As of 2026-12-05 the findings are fixed, documented or handed to other work: each one's status is under its heading.

## Top 5 to fix first

1. **`List.eraseDups` crashes** on any non-empty list, as does any partial
   application of a function-valued variable (#1). It is a common stdlib
   function, and the same code also breaks TypeScript (a tsc error) and
   Python. The fix is a small one in Lower.
2. **Unqualified `Leanto::Rt`, `String`, `Array` in generated code** (#2).
   A Lean type named `Leanto`, or a sibling Lean module `MyLib/String.lean`
   or `MyLib/Array.lean`, makes every function that uses the runtime, a
   string builder or `List.replicate` raise. Whether it fails depends on
   which files the host loaded first. The fix is to print `::`.
3. **Two leanto-generated libraries in one process give wrong results** (#3).
   The second `runtime.rb` replaces `Leanto::Rt::Ok`, `Err` and `Some`.
4. **`m[k]` with a membership proof is O(n) per read** (#4), because
   `PMap#fetch` copies the map. A loop over it is quadratic: 7.1 s against
   0.12 s at n = 64,000. docs/costs.md says O(1). The fix is one line in the
   runtime.
5. **Array and list literals are rebuilt as nested splats on every call** (#5).
   That is O(n²) per call (2.8 ms per lookup in a 1,000-entry table, where
   Lean builds the table once) and unreadable.

Next in line: hostile or deep JSON raises `SystemStackError` instead of
`DecodeError` (#6), and an unknown enum symbol silently returns `nil` (#8).

## Findings, ranked

Severity labels: **wrong result**, **crash**, **type unsoundness**,
**perf cliff**, **ergonomics**, **style**. "All backends" marks a defect in
shared code (Lower, IR) that Ruby shows.

### 1. Partial application of a function-valued variable: `List.eraseDups` raises ArgumentError

**Status (2026-12-05): open here; being fixed in Lower separately (eta-expansion). Repro kept.**
**Crash. All backends. Confirmed.** Repros: `erase_dups.rb`, `expect/coll.rb`.

```lean
@[leanto] def dedup (xs : List Nat) : List Nat := xs.eraseDups
```
Lean's `List.eraseDupsBy.loop` contains `as.any (r a)`, which applies the
two-argument parameter `r` to one argument. Generated (gen/lean.rb):
```ruby
def list_erase_dups_by_loop(r, a2, a3)
  ...
    if a3.any?(&r.(head))       # r = ->(x1, x2) { ... }: a lambda checks its arity
```
- Lean: `dedup [5, 1, 5, 2, 1] = [5, 1, 2]`.
- Ruby: `ArgumentError: wrong number of arguments (given 1, expected 2)` on
  every non-empty list.
- TypeScript prints `a3.some(r(head))`, which fails tsc with TS2554 and
  TS2345. Python prints `any(map(r(head), a3))`, a TypeError.

**Where:** Leanto/Lower.lean:2051 (`| .fvar f args => return .apply (← varOf f) (← valueArgs args)`).
It never compares `args.size` with the arity of `f`'s type. `applyConst`
(Lower.lean:1437) does this for constants.

**Fix:** when the variable's LCNF type has more binders than `args`,
eta-expand into `.lambda rest … (.apply f (args ++ rest))`, as `applyConst`
does. Add `eraseDups` and a user-written `xs.any (r a)` to Fixtures.

### 2. Generated code names `Leanto::Rt`, `String` and `Array` relative to the current module

**Status (2026-12-05): fixed.** Every name the printer writes is `::`-prefixed. tests/rb/host/expect/Names.lean.
**Crash. Ruby. Confirmed.** Repro: `consts_shadow.rb`.

The printer writes `Leanto::Rt.f` (Ruby.lean:164-170), `String.new(s)` for
string builders (Ruby.lean:460) and `Array.new(n, a)` for `List.replicate`
(Ruby.lean:477). Ruby resolves each through the lexical scope first. Only
`::Data` is already absolute (Ruby.lean:791).

- A Lean type named `Leanto` (Probe/Consts.lean) breaks every runtime call
  and codec in its module: `NameError: uninitialized constant
  Probe::Consts::Leanto::Rt`.
- A Lean module `Probe/String.lean` (a string-utilities file is common)
  becomes `module Probe; module String`. From then on, every string-building
  loop in any `Probe::*` module raises `NoMethodError: undefined method 'new'
  for module Probe::String`, including `Probe::Consts.str_build`.
- `Probe/Array.lean` does the same to `List.replicate`. This failure depends
  on load order: `Probe::String.reps(2)` returns `[7, 7]` until
  `probe/array.rb` is loaded, then raises.

**Fix:** print `::Leanto::Rt`, `::String.new` and `::Array.new`, and the
same for every core constant the printer emits. Add a fixture with a type
`Leanto` and modules `X.String` and `X.Array`.

### 3. Two generated libraries in one process: the second runtime replaces `Ok`, `Err` and `Some`

**Status (2026-12-05): fixed.** runtime.rb skips an identical copy and raises LoadError for a different one; Lean's helpers are `<Module>::LeanLib`. tests/rb/host/expect/TwoLibs.lean.
**Wrong result and crash. Ruby. Confirmed.** Repro: `two_libs.rb`, which
loads `gen-other/` (Lean lib `Other`) and then `gen/` (Lean lib `Probe`).

Each `leanto gen` output ships its own `runtime.rb`, which defines
`::Leanto::Rt`, and its own `lean.rb`, which defines a top-level `::Lean`
module. Loading the second one reassigns `Leanto::Rt::Ok`, `Err` and `Some`
(runtime.rb:14-19) and prints over 300 "already initialized constant" and
"method redefined" warnings. A `match` on `Except` prints as
`x.is_a?(Leanto::Rt::Ok)` (Ruby.lean:601), so an `Ok` made before the second
load is now treated as an error:
```
before: is_ok(early) = true
after:  is_ok(early) = false  (Lean: true)
after:  Other.parse("42") == early: false  (Lean: true)
after:  except codec encodes early: NoMethodError undefined method 'error' for an instance of Leanto::Rt::Ok
```
This is realistic: two gems, or a gem and an app, each with leanto-generated
rules. `::Lean` is shared in the same way. Helper names are numbered per
generated set (`declIdents`), so the same Ruby name can mean different Lean
functions in two `lean.rb` files.

**Fix:**
- Make the runtime one shared, versioned dependency: publish the
  `leanto-runtime` gem and `require "leanto/runtime"`, or guard the file
  (`return if defined?(::Leanto::Rt::VERSION)`) and fail loudly on a version
  mismatch.
- Put the Lean-library helpers under the library's own root (for example
  `Billing::LeanLib`), not under a global `::Lean`.

### 4. `m[k]` with a proof copies the whole map: quadratic

**Status (2026-12-05): fixed.** `PMap#fetch` looks up under the lock. Benchmark `perf.mapGetPresent`.
**Perf cliff. Ruby runtime. Confirmed.** Repro: `map_get_present.rb`; values
are checked in `expect/mapget.rb`.

```lean
@[leanto] def sumGet (n : Nat) : Nat :=
  let m := build n          -- a HashMap of n entries
  (List.range n).foldl (fun acc k => if h : k ∈ m then acc + m[k] else acc) 0
```
`HashMap.get` lowers to `map_get_present`, which is `m.fetch(k)`
(runtime.rb:365). `PMap#fetch` is `to_h.fetch(...)` (runtime.rb:52), and
`to_h` is `own.dup.freeze`, so each read copies all n entries:

| n | `m[k]` (with proof) | `m[k]?` |
|---|---|---|
| 1,000 | 11.4 ms | 1.8 ms |
| 16,000 | 395 ms | 33 ms |
| 64,000 | **7,124 ms** | 123 ms |

docs/costs.md:81 lists `map_get_present` as O(1) in Ruby.

**Fix:** `def fetch(k, *rest, &) = @lock.synchronize { own.fetch(k, *rest, &) }`.
Add `perf.mapGetPresent` to tests/perf/benches.tsv.

### 5. Array and list literals print as nested splats, rebuilt on every call

**Status (2026-12-05): fixed.** Flat literals; constants computed once and frozen (`Leanto::Rt.memo`, `frozen`). tests/rb/host/expect/Table.lean.
**Perf cliff and style. Ruby. Confirmed.** Repro: `table_literal.rb`; the
source is `probe/Probe/Table.lean`.

```lean
def tbl : Array Nat := #[495, 256, 17, …]     -- 300 entries
@[leanto] def lookup (i : Nat) : Nat := tbl[i]!
```
```ruby
def tbl
  [*[*[*[*[*[*[*[*[*[*[*[*[*[*[*[*[*[*[*[*[*[*[*[*[*[ … 300 deep … ], 17], 256], 495]
end
def lst
  y = [495, *[256, *[17, *[778, *[539, *[]]]]]]
  y2 = [690, *[451, *[212, *[973, *[734, *y]]]]]
```
- `array_push` prints `[*a, x]` and `list_cons` prints `[h, *t]`
  (Ruby.lean:409-410). A literal of n elements therefore copies O(n²)
  elements and allocates 2n arrays.
- A closed constant (`tbl`) becomes a method that runs on every call. Lean
  computes it once.
- Measured: 210 µs per `lookup` (300 entries) and 2,810 µs per `lookup_big`
  (1,000 entries). That is quadratic. Lean's lookup is O(1).
- `freshLit` (Ruby.lean:449-451) already recognises these chains, but uses
  that only to drop a `.dup`.

**Fix:**
- Print a chain of `array_push` or `list_cons` that ends in a literal as one
  flat literal `[a, b, c]`.
- Print a parameterless, non-exported constant as a memoized frozen value
  (`TBL = [...].freeze`, or `@tbl ||= …`).

The literal form is also a readability problem for any lookup table.

### 6. JSON: deep values raise SystemStackError, not DecodeError; parsing has no depth limit

**Status (2026-12-05): fixed.** `MAX_NESTING` 10,000 and stack overflow give `DecodeError`/`EncodeError`. tests/rb/host/expect/Deep.lean.
**Status (2026-12-06): fixed further.** Generated codecs move to a fresh Fiber's stack every 25 levels (`Leanto::Rt::STACK_LEVELS`), paths are built lazily, and a value too deep for `JSON.generate` is written with a work list: 20,000 levels decode and 100,000 encode, as in Lean; `MAX_NESTING` is 100,000. tests/rb/host/expect/Deep.lean.
**Crash on hostile input. Ruby. Confirmed.** Repros: `json_hostile.rb`,
`depth_limits.rb`; `probe/expect_depth.lean` shows Lean at depth 100,000.

| operation (type `Ev` with `batch (evs : List Ev)`) | deepest value Ruby handles | Lean |
|---|---|---|
| `ev_codec.decode` (generated decoder) | **935** | 100,000 |
| `ev_codec.encode` | 1,844 | 100,000 |
| `JSON.parse(max_nesting: false)` (`parse_json`) | 65,459, then SystemStackError | n/a |
| generated `ev_count`, `Data#==`, `#hash`, `#inspect` | about 3,600 | 100,000 |

- A 1,000-level JSON document (a 24 KB request body) is enough.
- `SystemStackError` is not a `StandardError`, so the host's
  `rescue Leanto::Rt::DecodeError` and `rescue => e` both miss it. A web
  endpoint that decodes untrusted JSON can be crashed this way.
- `parse_json` turns off the json gem's nesting limit on purpose
  (runtime.rb:555-556).

**Fix:**
- Give `parse_json` and `Codec#decode` a finite `max_nesting` (for example
  10,000) and map `JSON::NestingError` to `DecodeError`.
- Rescue `SystemStackError` in `Codec#decode` and `#encode` and raise
  `DecodeError.new(path, "nested too deeply")` (or an `EncodeError`).
- Document the decodable depth.

Making the codecs iterative would be the full fix. Decoding uses about ten
Ruby frames per level, through lambdas, `decode_field` and `list_codec`.

### 7. A loop that stores a closure capturing its variable stays recursive: SystemStackError at about 10,000 iterations

**Status (2026-12-05): open here; being fixed in Lower/Unrecurse separately. Repro kept.**
**Status (2026-12-06): fixed for Ruby.** The Ruby backend makes such a function a loop (`IR.tailLoop`) whose body first copies the captured parameters (`i_ = i`), printed as `loop do`: 100,000 iterations. tests/rb/host/expect/Loops.lean.
**Crash. All backends; Ruby's stack is the smallest. Confirmed.** Repros:
`closure_recursion.rb`, `expect/closure.rb`.

```lean
@[leanto] def forAdders (n : Nat) : List Nat := Id.run do
  let mut fs : Array (Nat → Nat) := #[]
  for i in [0:n] do fs := fs.push (fun x => x + i)
  return fs.toList.map (· 100)
```
```ruby
def for_adders_legacy_range_for_in_loop(range, b, i)
  if i < range.stop
    for_adders_legacy_range_for_in_loop(range, Leanto::Rt.push_owned(b, ->(x3) { x3 + i }), i + range.step)
```
- Lean: `forAdders 100000` ends in 100099.
- Ruby: `SystemStackError` from n = 10,000. n = 9,000 still works.
- The cause is deliberate: Lower.lean:2437-2441 and Unrecurse.lean:294-297
  keep such functions recursive because "a loop rebinds its parameters".
- Lean's specialiser removes the lambda when it is passed straight to
  `filter`, `any` or `map`: `countAbove` (filter by the loop variable) is a
  loop and passes at 100,000. So only closures that are stored, or passed to
  a primitive that is not specialised, hit this.

**Fix:** loopify anyway and give each iteration its own copy of the
captured parameters. In Ruby, use the `loop do` form (Ruby.lean:533-537)
with `k_ = k` at the top of the body, and have the lambdas capture `k_`.
`capturesLoopLocal` already makes per-iteration locals for variables bound
inside the body. TypeScript: `const k_ = k`.

### 8. Host values are not checked: an unknown enum symbol returns `nil`, and unions have no common type

**Status (2026-12-05): fixed.** `case` gets `else bad_ctor`, unions are marker modules, `@[leanto]` functions check numeric arguments, codecs check what they encode, `sig/*.rbs` is generated and checked (rbs validate, rbs/test/setup). tests/rb/host/expect/Host.lean.
**Status (2026-12-06): fixed deeply.** Structures and union values check their fields when host code builds them (`new`, `[]`, `with`; `Leanto::Rt.guard`), and `@[leanto]` functions their arguments, inside lists, options, pairs, `Except` and maps, with `Fin`, `Vector` and invariants; `Leanto::Rt::InvalidValueError` names the path. Generated code uses `lean_new`/`lean_with` and `LeanImpl` bodies, unchecked. `area(Circle.new(r: -2))` raises. tests/rb/host/expect/Nested.lean.
**Type unsoundness and ergonomics. Ruby. Confirmed.** Repro: `host_boundary.rb`.

```lean
@[leanto] inductive Level | low | mid | high
@[leanto] def levelRank : Level → Nat | .low => 1 | .mid => 2 | .high => 3
```
```ruby
Level = %i[low mid high].freeze
def level_rank(x)
  case x
  when :low then 1 ...       # no else
```
- `level_rank(:hihg)` returns `nil` and `bump(:hihg)` returns `nil`: a typo
  becomes a `nil` far from its cause. An exhaustive Lean match prints with
  no `else` (Ruby.lean:611-619).
- `area(St.new(...))` (a union function given a struct) returns `nil`.
- `Shape::Circle.new(r: 1).is_a?(Shape)` is `false`. A union is a plain
  module holding unrelated `Data` classes (Ruby.lean:634-636), so the host
  cannot test or match "any Shape".
- `Nat` parameters and fields take negative numbers, Floats and `nil`:
  `area(Circle.new(r: -2))` is 12, `area(Circle.new(r: 1.5))` is 6.75, and
  codecs encode such values (`"qty":"-5"`, `"delta":"1.5"`, `"tag_":null`)
  into JSON every other language rejects (`json_hostile.rb`).
- No type information is generated: no RBS, no Sorbet `sig`, no YARD tags.
  The only comment is `# Lean: name (file:line)`. Nothing in the Ruby
  toolchain can catch any of the above.

**Fix:**
- Give every exhaustive `case` over a host-visible enum or union
  `else ::Leanto::Rt.bad_value(x, "Level")`, which raises ArgumentError
  (cheap, and YJIT-friendly).
- Define a union's constructor classes with `include` of a marker module:
  `Circle = ::Data.define(:r) { include Shape }`, with `module Shape` a
  real module.
- Emit `sig/*.rbs` next to the code. RBS can say all of it: `Nat` →
  `Integer`, `Option α` → `α?`, enums → `:low | :mid | :high`, unions →
  `Shape::Circle | Shape::Square`, `Except` → `Leanto::Rt::Ok[A] |
  Leanto::Rt::Err[E]`, `Data` members with types. It is generated from the
  same IR types as the TS declarations.
- Optionally, add `Data` `initialize` guards (`raise ArgumentError unless
  qty.is_a?(Integer) && qty >= 0`) for exported structures.

### 9. Host strings that are not UTF-8 give wrong results

**Status (2026-12-05): fixed.** `str!`/`char!` at `@[leanto]` functions' String/Char arguments. tests/rb/host/expect/Text.lean.
**Status (2026-12-06): fixed deeply.** Strings inside structures, lists, maps and results are converted or rejected too (#8). tests/rb/host/expect/Nested.lean.
**Wrong result (host input). Ruby. Confirmed.** Repro: `encodings.rb`.

Strings tagged ASCII-8BIT come from `File.binread`, sockets and some HTTP
and DB clients. Ruby compares and measures them by their encoding tag, and
generated code passes them on unchecked:

| call | Lean | Ruby |
|---|---|---|
| `eq("café", "café".b)` | true | false |
| `len("café".b)` | 4 | 5 |
| `drop("café".b, 3)` | "é" | "\xC3\xA9" (binary) |
| `push("café".b, "é")` | "caféé" | Encoding::CompatibilityError |
| `eq(ISO-8859-1 "café", "café")` | true | false |

The JSON decoders do check encodings. Function parameters are not checked.

**Fix:** at each exported function with `String` (or `Char`) parameters,
add `::Leanto::Rt.utf8!(s)`. That is O(1) for a UTF-8 string, raises on
invalid bytes, and could `force_encoding` ASCII-8BIT input that is valid
UTF-8. At least, document it in the Ruby section of guide.md.

### 10. `USize` arithmetic does not wrap

**Status (2026-12-05): open here; being fixed separately (USize). Repro kept.**
**Wrong result. All backends. Confirmed.** Repros: `usize.rb`, `expect/num.rb`
(14 mismatches).

```lean
@[leanto] def usizeAdd (a b : USize) : USize := a + b
```
- Lean (64-bit): `usizeAdd (2^64-1) 1 = 0`.
- Ruby: `18446744073709551616`.
- Lower.lean:101-104 maps `USize.add` to `nat_add` and the type to `.nat`
  (Lower.lean:778), assuming a `USize` only appears as an array loop index.
  User code with `USize` values is accepted anyway. (`USize.ofNat` is
  rejected, but literals and `UInt64.toUSize` reach it.)

**Fix:** treat a user-written `USize` as `.uint 64` (Lean on 64-bit hosts),
or reject `USize` outside the array-index pattern.

### 11. `?`, `!` and `'` all become `_`; clashes are numbered, so a new function can take an existing Ruby name

**Status (2026-12-05): fixed.** `?`/`!` kept, `'` → `_prime`, clashes numbered in a fixed order (exported, canonical name first) with a warning. Clashes are not rejected: corpus verina_basic_57 has `countBelow` and `CountBelow`. tests/rb/host/expect/Fns.lean.
**Status (2026-12-06):** the second of two clashing names keeps its Lean name (`CountBelow`), so no name depends on another function; a number (and the warning) only if that is taken too. A specialisation's `'` is `_prime` too (`for_in_prime`, was `for_inprime`). tests/rb/host/expect/Clash.lean.
**Ergonomics (silent wrong call across versions). Ruby. Confirmed.** Repro:
`rename.rb`.

- Lean `get?`, `get!`, `get'` and `get_` all snake to `get_`. They are
  numbered in declaration order by `IR.declIdents` (IR.lean:1018):
  `get?` → `get_`, `get!` → `get_2`, `get'` → `get_3`, `get_` → `get_4`
  (gen/probe/names2.rb).
- Version 1 of a library with only `get_` exports Ruby `get_`. Version 2
  adds `get?` above it, and the Ruby name `get_` now runs `get?`:
  ```
  v1: get_([5], 3) = 2    (Lean get_ [5] 3 = 2)
  v2: get_([5], 3) = nil  (the same host call now runs Lean get?: none)
  ```
  The arity is the same, so nothing fails.
- Ruby has native `?` and `!` method names (`valid?`, `get!`); dropping
  them is also unidiomatic: `is_valid_`, `respond_to_missing_`.

**Fix:**
- Keep `?` and `!` as Ruby method suffixes. They are legal for methods, and
  for `Data` members use a reader alias `def valid? = valid_`.
- Map `'` to `_prime` (or `_p`).
- Number only true clashes, and say so in the `# Lean:` comment.

### 12. Function names that are Ruby hook methods are not escaped

**Status (2026-12-05): fixed.** The hooks listed are escaped (`respond_to_missing_?`). tests/rb/host/expect/Fns.lean.
**Crash (contrived names). Ruby. Confirmed.** Repro: requiring
`gen/probe/names.rb` fails.

`moduleMethods` (Ruby.lean:57) misses the hooks Ruby calls on a module.
- `@[leanto] def singletonMethodAdded (n : Nat) := n + 20` becomes a module
  function `singleton_method_added`. Ruby calls it for every later `def` in
  the module, and the file fails to load:
  `NoMethodError: undefined method '+' for an instance of Symbol`.
- `privateClassMethod` replaces `Module#private_class_method`, which the
  generated file itself calls at its end (Ruby.lean:787).
- `methodMissing` and `constMissing` turn every later typo or missing
  constant into a call of the user's function.

**Fix:** add `method_missing`, `respond_to_missing`, `const_missing`,
`const_added`, `method_added`, `method_removed`, `method_undefined`,
`singleton_method_added`, `singleton_method_removed`,
`singleton_method_undefined`, `private_class_method`, `public_class_method`,
`module_function`, `included`, `extended`, `prepended`, `inherited`,
`instance_methods`, `define_singleton_method` and `ruby2_keywords` to
`moduleMethods`.

### 13. A Lean root module named like a Ruby core module or class reopens it

**Status (2026-12-05): fixed.** Refused without `--rb-namespace A::B`, which nests the output. tests/rb/host/run.sh, expect/Core.lean.
**Crash or global pollution. Ruby. Confirmed.** Repro: `core_module.rb`
(Lean lib `Comparable`).

`printModule` opens `module <Root>` at the top level (Ruby.lean:797):
- `Comparable` (or `Kernel`, `Math`, `Enumerable`) reopens the core module.
  `module_function` then adds a private instance method `cmp` to every
  Integer and String: `1.respond_to?(:cmp, true)` becomes true, and
  `"a".send(:cmp, 1, 2)` returns `true`.
- `Data`, `Set`, `Time`, `Range`, `Random` and the like fail at load:
  `TypeError: Data is not a module`.

**Fix:** reject (or prefix) a top-level module that names a Ruby core
constant. Better, add a `--rb-namespace Foo` option that nests all output
under one host-chosen module. That would also fix the shared `::Lean` in #3.

### 14. `PMap`, the map type host code receives: not a Hash, and reads take a Mutex

**Status (2026-12-05): fixed** (Hash methods, `to_json`, one-lock `getD`). tests/rb/host/expect/Maps.lean.
**Status (2026-12-06): reads without the lock.** An update detaches the version's Hash before changing it, so a read of the newest version that finds the same Hash after its lookup takes no lock: `getD` 1.25x a Hash's read (was 3.7x; YJIT 1.27x, was 4.3x), `[]` 1.0–1.6x. `PMap#freeze` (`Ractor.make_shareable`) makes a map shareable. tests/rb/host/expect/MapShare.lean (4 threads, a Ractor).
**Ergonomics and constant-factor perf. Ruby runtime. Confirmed.** Repros:
`perf_micro.rb`, `json_hostile.rb`.

- `JSON.generate(result.by_name)` writes `"#<PMap {\"a\" => 1}>"`, a
  string, because PMap has no `to_json`. `is_a?(Hash)` is false.
  `select`, `map` and `filter_map` come from Enumerable and return arrays of
  pairs. `fetch` copies (#4).
- Every read (`[]`, `key?`, `size`) takes the shared Mutex, and
  `map_get_d` takes it twice (`key?` then `[]`, runtime.rb:368). 10,000
  `getD` reads cost 7.6 ms on a PMap against 2.5 ms on a frozen Hash: 3.0x
  without YJIT, 2.8x with it.

**Fix:**
- Add `to_json` (as a Hash), `fetch`, `dig`, `transform_values`,
  `each_pair` and `filter_map` that keep Hash semantics.
- Make `map_get_d` one locked lookup: `own.fetch(k, d)`.
- Consider reads without the lock on the newest version (`@data` non-nil),
  since only updates mutate.

### 15. The JSON decoder accepts input the TypeScript decoder rejects, and some errors differ

**Status (2026-12-05): fixed** for duplicate keys, comments and ok+error. The lone-surrogate message is unchanged (limitations.md). tests/rb/host/expect/Json.lean.
**Ergonomics and interop. Ruby. Confirmed.** Repro: `json_hostile.rb`.

- `/* comments */` inside a document are accepted. The json gem (2.9.1)
  allows them; `JSON.parse` in JS does not.
- Duplicate keys: the last one wins silently (`"qty":"1","qty":"999"` gives
  999). The same happens for a duplicate union `"tag"`. JS behaves the same,
  but json gem ≥ 2.13 warns on this (*suspected*: the container has 2.9.1).
- `{"ok": …, "error": …}` decodes as `Ok`.
- A lone surrogate escape (`"\ud800"`) fails at `$` with the parser's
  message (`$: not JSON: incomplete surrogate pair at …`). The documented
  behaviour (TS) is a field path, `$.name`, and "a string with a lone
  surrogate is not a Lean String". runtime.rb's comment says
  "errors are the TypeScript decoders', word for word".

**Fix:**
- Pass `allow_duplicate_key: false` where available (json ≥ 2.13), or detect
  duplicates with a custom `object_class`.
- Reject objects with both `ok` and `error`.
- Comments: newer json versions have `allow_comments`; with 2.9.1 a
  pre-check is needed. Or document the leniency.

### 16. Generated decoders build their field codecs again for every value

**Status (2026-12-05): fixed.** `(fc1 ||= …)` per codec method.
**Perf (constant factor). Ruby. Confirmed.** Repro: `perf_micro.rb`.

`decField` and `encField` (Ruby.lean:692-700) inline `codecOf f.ty`, for
example `Leanto::Rt.list_codec(item_codec)`, inside the decode lambda. So
every decoded `Doc` builds about 8 new `Codec` objects, each with 2 lambdas.
Decoding 2,000 Docs (1 MB) took 179 ms against 159 ms with the codecs built
once (YJIT: 188 against 133 ms, 1.41x), with 336k against 248k objects
allocated.

**Fix:** build compound field codecs once per codec (`items_c =
Leanto::Rt.list_codec(item_codec)` before the lambdas, inside the `||=`).
For generic codecs, inside the method body.

### 17. Codecs cannot be used from a non-main Ractor

**Status (2026-12-05): fixed.** Runtime constants shareable; generated constants and codecs per Ractor. tests/rb/host/expect/Ractor.lean.
**Ergonomics. Ruby. Confirmed.** Repro: `ractor.rb`.

Plain functions and maps work in a Ractor. `item_codec.encode` raises
`Ractor::IsolationError: can not set instance variables of classes/modules
by non-main Ractors` (the `@x_codec ||=` memo). `Leanto::Rt.nat_codec`
raises "can not access non-shareable objects in constant
Leanto::Rt::NAT_CODEC". Ractors are experimental, so this is low priority.

**Fix:** `Ractor.make_shareable` the runtime codec constants (their lambdas
capture nothing mutable) and build generated codecs eagerly as shareable
constants.

### 18. Mutual and tree recursion use Ruby's stack: about 10,000 frames

**Status (2026-12-05): documented** (limitations.md, Ruby: stack figures and `RUBY_THREAD_VM_STACK_SIZE`).
**Status (2026-12-06): fixed for recursion through a lambda.** A function that calls itself inside a lambda counts its depth and continues on a fresh Fiber's stack every 25 levels: `evCount` and `evSum` give Lean's answer at 100,000 levels (no `RUBY_THREAD_VM_STACK_SIZE`). Mutual recursion already runs as a loop (Machine). Still on the stack: mutual recursion through a lambda, and Ruby's own `==`/`hash`/`inspect` of deep values. tests/rb/host/expect/Deep.lean.
**Crash at depth. All backends (documented); Ruby-specific limit. Confirmed.**
Repro: `expect/long.rb`.

Mutual recursion (`isEven`/`isOdd`) fails at depth 10,079. Lean computes
`isEven 100000`. limitations.md documents "uses the host's call stack", but
not how small Ruby's is. Structural recursion over a nested inductive
(`ev_count`) fails at about 3,600 levels, and the codecs fail far earlier
(#6). Linear recursion is converted to loops and works at 200,000
(`ev_depth`, `doubled`, `summed`, `evensLen`).

**Fix:** document the Ruby figure and the host-side remedy:
`RUBY_THREAD_VM_STACK_SIZE` (process start), or running the call in a
`Thread` started after setting it. Unrecurse for mutual recursion would be
the real fix.

### 19. Readability and idiom of the output

**Status (2026-12-05): open,** except the literals (#5).
**Status (2026-12-06):** the instance plumbing and every other function host code does not call are in `<Module>::LeanImpl`, so a module's methods are its `@[leanto]` functions and codecs (tests/rb/host/expect/Clash.lean). The other style points stay open.
**Style. Ruby. Confirmed by reading.** Sources: gen/, apps/billing/gen/rb, tests/rb/gen.

- Constants with underscores, which RuboCop flags as
  `Naming/ClassAndModuleCamelCase`: `Lean::Std_Legacy_Range`,
  `Substring_Raw`, `String_Legacy_Iterator`. These are not idiomatic
  CamelCase.
- Very long helper names: `_private_init_data_repr_0_char_quote_core_small_char_to_hex`,
  `list_find_idx__go` (double underscore),
  `for_adders_legacy_range_for_in_loop`. `Probe.Array'.one` becomes
  `array__one`.
- Multi-line lambdas passed with `&`: `(0...n).to_a.reduce(0, &->(acc, k) {`.
  A `do |acc, k| … end` block reads better whenever the body has no `return`.
- SSA temporaries left in the output: `x3 = 0; if subtotal <= x3`,
  `x7 = cents`, `val = coupon` (billing/invoice.rb `discount_of`).
- Lean instance plumbing is in the public module API with no marker:
  `Billing::Invoice.inst_inhabited_coupon_default`,
  `inst_b_eq_coupon_duration_beq`. TypeScript marks these `@internal`.
  Suggest `# @api private` (YARD) or an `Internal` submodule.
- Literals as nested splats (#5).

### 20. Packaging

**Status (2026-12-05): fixed** on main (lib/leanto/runtime.rb, by the install-from-GitHub work); the gem now also ships `sig/leanto/runtime.rbs`.
**Status (2026-12-06):** `leanto gen Shelf --to rb` writes `shelf.rb`, which requires every generated module. tests/rb/host/expect/Clash.lean.
**Ergonomics. Confirmed by reading.**

- runtime/rb/leanto-runtime.gemspec has `require_paths = ["."]` and the
  single file `runtime.rb`, so the gem would be `require "runtime"`, a
  feature name any gem could shadow. Suggest `lib/leanto/runtime.rb` and
  `require "leanto/runtime"`.
- The gem is not published (limitations.md). See #3 for why one shared
  runtime matters.
- A generated module requires every module it uses through relative paths.
  That is fine, but there is no single entry file for a library (`gen/probe.rb`)
  that requires all its modules.

### 21. Other observations (not Ruby defects)

**Status (2026-12-05): documented** (limitations.md).
- Rejections that `@[leanto]` reports cleanly, but that real code meets
  often: `Nat.gcd`/`lcm`, `Nat.log2` (so `Nat.sqrt`), `Nat.pred`,
  `Int.tdiv`/`tmod`/`fdiv`/`fmod`, `Int.shiftRight`, `UInt8.neg`/`log2`,
  `Array.swap` (so `Array.qsort` and `insertIdx`), `Array.pop`,
  `String.toUpper`/`toLower`/`capitalize`/`map`, `String.quote`,
  `Option` inside string interpolation (`s!"{some n}"`),
  `Int8`/`Int16`/`Int32`/`Int64`, `HashMap` keys of type `Option`/`List`/a
  union.
- `HashMap.alter` and `modify` are rejected when Lean specialises them
  inside a loop (`…Raw₀.Const.modify._at_…spec_0 has no native mapping`).
  The message then lists `alter` and `modify` as supported, which
  contradicts itself. *(2026-12-06: the message now says that they are not
  supported in a `do` block, why, and what works: a fold. Lean inlines the
  function into the specialisation, so it cannot be mapped.)*
- The panic messages of `get!`, `head!`, `Option.get!` and `panic!` are
  identical to Lean's, checked line by line (`probe/panic_messages.lean`
  against `coll.rb`).

## What was checked and held

These areas were checked and came out clean.

- **Integer vs bignum.**
  - Nat and Int over 0, ±1, ±7, 2^32-1, 2^53+1, 2^64, 2^100: sub, div, mod
    (all signs and zero), pow, shifts, xor, testBit, `Int.bmod`, toNat,
    natAbs, sign, repr.
  - UInt8, UInt16, UInt32 and UInt64: wrapping, shifts by ≥ width, div and
    mod by 0, not, conversions.
  - Fin arithmetic and an FNV-1a hash over UInt64.
  - Bignum indices, counts and positions (2^62 to 2^70) in
    `take`/`drop`/`extract`/`rotateLeft`/`eraseIdx`/`set!`/`getD`/`[i]?`
    and in string positions: no RangeError anywhere.
- **Strings and Chars.**
  - 5,269 checks over non-ASCII text (combining marks, ß, İ, ǅ, NBSP, VT,
    FF, NUL, U+2028, emoji, fullwidth and Arabic-Indic digits): `splitOn`,
    `replace` (a `\0` in the replacement stays literal), `trimAscii`,
    `toNat?`/`toInt?`, `take`/`drop`/`dropEnd`, positions, comparison
    (`<`, `compare`), `Char.isAlpha`/`isWhitespace`/`toUpper` (ASCII-only,
    as in Lean), and `Char.ofNat` on surrogates and > U+10FFFF.
  - Seeded fuzzing of `splitOn`, `replace`, `find`, `extract`, `next` and
    `prev` over {a, b, é, 😀}.
- **Maps and keys.**
  - Compound keys (pairs, structures with Int and String fields, enums):
    `eql?`/`hash` agree with Lean's `BEq`/`Hashable`, and composed vs
    decomposed é stay distinct, as in Lean.
  - 40 random histories of 100 operations each on persistent map versions:
    PMap's undo notes are right.
- **In-place updates (Own.lean) never touch host values.** Host arrays,
  frozen arrays, structure fields called twice and frozen strings were all
  left unchanged. 40 random array-version histories and threaded-state
  histories match Lean.
- **Nested `Option`, `Option Unit`, `Except` of `Option`:** boxing is right
  in results, matches and codecs.
- **JSON encoding is byte-identical to `Leanto.EncodeJson`.** Checked on
  control characters, `"`, `\`, U+2028, U+FFFF vs 😀 key ordering, a field
  named `tag` (`tag_`), maps and sets, and a 50-deep union. Big and odd
  numbers are rejected with TS's messages (`1e400`, 2^53+1, `-0`, UInt8
  256). A Char of two code points is rejected.
- **Warnings: none.** All generated Ruby (tests/rb/gen, apps/billing,
  tests/host and these probes) loads silently with `-w -W:deprecated
  -W:performance -W:experimental --enable-frozen-string-literal --yjit`.
  `ruby --parser=parse.y -wc` is clean. The whole Ruby test suite (60 runs,
  18,757 assertions) passes under the same flags.
- **YJIT** helps every benchmark tried (tests/rb/perf.rb on
  `perf_subset.tsv`, n = 16,000), with no regressions:

  | benchmark | speedup |
  |---|---|
  | consLoop | 4.2x |
  | strPush | 4.6x |
  | matchRec | 1.9x |
  | parserRest | 2.0x |
  | posWalk | 1.8x |
  | pushField | 1.2x |
  | mapInsert | 1.3x |
  | mapTwoVersions | 1.3x |

  Map benchmarks gain least (the Mutex, #14).
- **Identifiers.**
  - Ruby keywords as names (`end`, `self`, `then`, `__FILE__`) are escaped.
  - Functions named `print`, `puts`, `p`, `loop`, `raise`, `it`, `exit`
    and `sleep` work.
  - Locals named `loop`, `it`, `p` and `self` work, including `loop`
    alongside a `loop do` block.
  - `Data` members named `with`, `hash`, `class`, `members`, `to_h`,
    `send`, `method`, `freeze`, `object_id` and `then` work.
  - A type named `Data` is fine (`::Data`).
  - Names that differ only in case or underscores (constructors `a`/`A`,
    fields `fooBar`/`foo_bar`) are rejected at elaboration with a clear
    message (`probe/rejected/Clash.lean`).
