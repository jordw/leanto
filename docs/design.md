# leanto: design

How leanto works and why, as built as of 2026-12-09, after 0.5.0; unreleased
changes: see CHANGELOG.md. It is written so an
agent picking up the project can start without the conversations that
produced it. Read it before changing anything, and update it when a decision
changes. What was learned on the way (spikes, backend notes, measurements,
open questions) is the dated log in [findings.md](findings.md).

## 1. What leanto is

A code generator for the Lean programming language. Developers (mostly AI
agents) write an application's logic in Lean 4, state and prove properties
about it, and leanto generates **readable TypeScript, Ruby, Python, Java, Go
and Rust** that behaves exactly like the Lean code. The host app (Rails, a TS
frontend, a Python service, a JVM or Go service) becomes a thin imperative
shell around the generated code.

The name: it's a shed propped against your app, and it's Lean *to* TS, Lean
*to* Ruby, Lean *to* Python. TypeScript, Ruby and Python were the first
targets; Java, Go and Rust followed on the same Core IR without IR changes.

### What exists today

- **Six backends** (`leanto gen <Module> --to ts|rb|py|java|go|rs`) from one
  Core IR, each with a small runtime, output that passes the language's
  strictest checker (tsc strict, `ruby -wc`, pyright strict, javac
  `-Xlint:all -Werror`, gofmt/go vet/staticcheck, cargo clippy `-D
  warnings`), and a test suite in that language replaying the same expected
  values and Lean-computed vectors (§4, §5).
- **Showcase programs** (`Examples/`): single-decree Paxos and Raft, Cart,
  FeatureFlags, Money, ORSet, Semver and Validators in idiomatic Lean; the
  generated Paxos and Raft clusters reproduce 240 and 180 Lean runs exactly in
  every language. `apps/billing` is a subscription billing app laid out as a
  host repository would be, and `apps/refund` a workflow run by TypeScript,
  Ruby and Python hosts.
- **Specs and proofs** for Paxos (agreement) and Raft (election safety), and
  for FeatureFlags, Money, ORSet and Validators, in `Specs/` and `Proofs/`,
  with an axiom check (`Proofs/Axioms.lean`: no `sorry`, only Lean's standard
  axioms). Semver's spec is marked `@[leanto_unproved]`: checked by its tests
  only.
- **A bounded exhaustive explorer** (`leanto explore`, §5): BFS over the
  reachable states of a Lean state machine, shortest counterexamples and
  witnesses, for a user's own models (`@[leanto_explore]`) as well as
  leanto's Paxos and Raft models and the mutants it must catch.
- **A measurement corpus** (`corpus/`, `bin/corpus`): 170 VERINA tasks run
  through every backend against Lean's own results (findings.md).
- **An assumption kit for Raft** (§3.8, docs/assumptions.md): the
  environment faults the spec allows as a Lean value proved equal to the
  spec's model, `leanto-kit` showing which assumptions each safety
  property needs, and a TS host harness auditing a host against them.
- **Demos** (`demo/`): a site with a browser page per example (the billing portal, the Raft console, Paxos, an OR-Set, rollouts, money, check digits, semver) running the generated TS.
- **Language coverage**: `Float` (IEEE-754 binary64) and the signed fixed-width
  integers `Int8`..`Int64` and `ISize` (added in 0.5.0), and `Std.TreeMap` and
  `Std.TreeSet` in their v1 subset (unreleased; §3.3.1), in all six languages.
- **The public API snapshot** (`tests/abi/`): what each generated module shows
  host code, per language, checked by `bin/test`; a change in it is a
  breaking-change review item (CONTRIBUTING.md, "The public API snapshot").
- **Releases**: `bin/release` (the standalone binary and the npm runtime
  tarball), `bin/verify-release` (each language's install from the published
  tag, run by hand after a release) and a weekly release rehearsal in
  `slow.yml` (docs/releasing.md).

### Goals
- Lean is the single source of truth for domain logic; generated code is
  committed and never hand-edited.
- Generated code has **exactly** Lean's semantics for the supported subset,
  enforced by shared conformance tests.
- Output is idiomatic enough to read in a stack trace and review in a PR.
- The agent gets fast, precise feedback: unsupported constructs are rejected
  at elaboration time with a source location and a suggested fix.
- The host app has no runtime dependency on Lean.

### Non-goals (for now)
- Compiling all of Lean, `IO`, `Task`, or the Lean compiler itself.
- Mathlib support (too heavy; core Lean tactics `omega`, `decide`, `simp`,
  `grind` cover business logic).
- Performance parity with native Lean.
- Being a company or a product. It's an open-source tool.

### Positioning against prior art (surveyed 2026-11-27)

The idea of proving code in one language and shipping it in another is not
new. leanto's claim rests on three things together that no existing tool
combines: **(1) output a reviewer can read**, **(2) Ruby**, and **(3) a
repo workflow where agents write the logic and the proofs while humans own
the specs.** Everything else (bigint semantics, JSON codecs, testing against
Lean) also exists elsewhere and is table stakes.

| Tool | Source → targets | Output | Notes |
|---|---|---|---|
| **leanfran** ([conao3/lean-leanfran](https://github.com/conao3/lean-leanfran)) | Lean 4 → Rust, Python, TS, Clojure, PHP, Go, C | λRC IR transliterated: `l_Mod_fn___redArg(x_1)`, `lean_dec(x_7)`, tag-number `switch`, block dispatch loops; a typed pydantic/TS wrapper on top | **Closest competitor.** Started 2026-06, ~580 commits (most in 2026-11), v0.7.0, on PyPI/npm/crates. Lean embedded as strings in host files; theorems sit next to code. Backends tested against Lean's C backend. Also translates host functions *into* Lean for checking. Has no Ruby, but a Ruby backend is one agent task (`docs/add-language.md`). |
| lean-ts, lean-py (same author) | Lean 4 → TS / Python | as above | Merged into leanfran. |
| lean2js, LeanReact, Emscripten ports | Lean 4 → JS/wasm | runtime-level JS | Goal is running Lean (even the frontend) in browsers, not app logic. |
| Ansatz | Lean 4 → JVM | interprets packaged Lean IR | Runtime dependency; first-order boundary only. |
| **Dafny** | Dafny → C#, Java, JS, Go, Python, Rust | readable-ish Rust; other targets reportedly hard to read; `_dafny` runtime | **Strongest proof the concept works in production**: AWS's Cryptographic Material Providers Library ships Java/.NET/Python/Rust/Go from one verified Dafny source. SMT-based auto-active verification. No Ruby, no TS types. |
| Cedar (AWS) | Lean model + hand-written Rust | n/a | Different pattern: prove the Lean model, then differentially test a hand-written implementation against it on millions of inputs. That works, but it takes two implementations and a dedicated team. leanto automates away the second one. |
| provable-ruby | Ruby subset → Lean | n/a | Opposite direction: Ruby is the source of truth and a trusted translator turns it into Lean. Early (9 commits). |
| Rocq extraction, Isabelle codegen, F\*/KaRaMeL | → OCaml/Haskell/SML/Scala; F\* → C | KaRaMeL aims for readable C | Not aimed at app languages. KaRaMeL (HACL\*) is a precedent for "readable output matters to adopters". |
| Agda, Idris 2 JS backends | → JS | runtime-level | General compilers, not for embedding into host apps. |
| Leanstral, Aristotle, CLEVER-style agent results | Lean proving agents | n/a | Not competitors. They are why agent-written Lean is now practical, and they back leanto's premise. |

**What leanto has to be better at, concretely:**

1. **A better compiler, measurably.** leanfran converts the compiled
   form after reference counting was inserted, so its output emulates
   Lean's runtime: constructor objects, `lean_inc`/`lean_dec`, tag numbers,
   and a conversion step at every call between host values and Lean values.
   leanto starts from the checked definitions (kernel `Expr` through the
   public `Meta` API; its first versions used LCNF base phase, §3.1) and
   emits code over **native host values**. Concretely:
   - **No conversion at the boundary.** Generated functions take and return
     the same frozen dataclasses, TS interfaces, and Ruby `Data` objects the
     app uses, which pass straight into ActiveRecord, JSON, and type checkers.
     leanfran converts arguments and results on every call, at a cost that
     grows with value size (its docs: 0.84 ms per call for 100 items), and
     offers a "handles" API to work around it.
   - **A small runtime**: only the primitives in §3.4, with no emulated heap,
     reference counting or constructor layout.
   - **Native collection operations** instead of copies of specialised stdlib
     code (`List.foldl___at___…_spec__0`).
   - **Stable diffs in committed code.** Names come from Lean source rather
     than compiler-generated `_redArg`/`spec__N`, and a toolchain bump should
     not rewrite every generated file.
   - **Types all the way through**, so `tsc`/`pyright` check the generated
     internals and `match` exhaustiveness, not only a wrapper.
   - **Agent-grade diagnostics.** Out-of-subset code is rejected at the user's
     source location, with a suggested fix, before code generation, rather
     than failing later on a missing extern.
   Readability comes along with these, but it is not the selling point.
   **The cost is a harder lowering and more translation risk.** Pay it with
   per-function conformance vectors (M2) plus differential testing against
   native Lean, as leanfran does.
2. **Ruby, done well.** No Lean or Dafny tool targets Ruby, and Rails is
   where business logic with many rules (billing, refunds, entitlements)
   lives. This lead is real but thin: it lasts only as long as nobody adds a
   Ruby backend elsewhere.
3. **A workflow, not only a compiler.** Lean lives in its own Lake project
   (no Lean strings in host files). `Specs/` are human-owned and covered by
   CODEOWNERS, proofs are kept separate, and PR summaries report proof tiers
   with `#print axioms`/`sorry` checks. Effects stay outside Lean (`Step`, M4)
   instead of IO externs, and incidents can be replayed. leanfran checks that
   proofs compile but has nothing that keeps a human in charge of what is
   claimed.
4. **Conformance per user function, inside the host's own test suite**
   (vitest/pytest/Minitest), not only conformance of the generator against
   Lean's C backend.

**How to know the compiler is actually better** (measure on
`Examples/Billing` and later examples, against leanfran at the same
inputs):
- the cost of one call as input size grows, in Python and TS;
- generated lines of code and runtime size;
- the size of the diff in generated files after a Lean toolchain bump;
- conformance: zero divergences from native Lean on the shared vectors.

**What would make leanto's compiler pointless:** leanfran grows a path from
LCNF to native values (that means a new frontend; all its emitters walk the
IR after RC insertion), or the numbers above don't show a real gap.

**What to borrow:** leanfran's differential testing against Lean's native
backend, its marshalling of invariants in proof fields into runtime checks
at the boundary, and Dafny's handling of the runtime library.

## 2. How it is used (target experience)

In a host repo:

```
my-app/
  logic/                         # the Lean project
    lakefile.toml
    Billing/Types.lean           # data                      (agent)
    Billing/Refund.lean          # implementation            (agent)
    Specs/Refund.lean            # properties as Prop defs   (human-owned, CODEOWNERS)
    Proofs/Refund.lean           # proofs of Specs           (agent)
  app/logic/generated/*.rb       # @generated, committed
  app/javascript/logic/*.ts      # @generated, committed
  app/logic/adapters/*.rb        # ActiveRecord <-> logic structs (generated later, M5)
  bin/logic                      # wraps leanto in Docker
```

```lean
@[leanto] structure LineItem where
  sku : String
  unitCents : Nat
  qty : Nat

@[leanto] def subtotal (items : List LineItem) : Nat :=
  items.foldl (fun acc i => acc + i.unitCents * i.qty) 0
```

```
leanto gen --to ts --to rb --to py
```

Specs are `Prop` definitions; proofs are separate theorems. CI checks that
every `Spec.*` has a matching theorem and that none depend on `sorry` or
custom axioms. Humans review specs; Lean checks proofs; conformance tests
check the generator.

```lean
-- Specs/Refund.lean (human-owned)
def Spec.refundsBounded : Prop := ∀ p prior req r,
  approve p prior req = .ok r → totalRefunded (r :: prior) ≤ p.amountCents

-- Proofs/Refund.lean (agent)
theorem refundsBounded : Spec.refundsBounded := by ...
```

Proof tiers, reported per spec in PR summaries:

| Tier | Meaning |
|---|---|
| typed | compiles under the export rules |
| tested | checked by property tests / vectors, not proven |
| proven | a theorem proves the `Spec.*` |

## 3. Architecture

```
Lean source (@[leanto] decls)
   │
   │  Frontend (Lean, written once)
   │   1. collect @[leanto] decls + their transitive dependencies
   │   2. read each one's kernel `Expr` through the public `Lean.Meta` API
   │      (equation lemmas undo the recursion encodings, matchers unfold
   │      to `casesOn`; §3.1)
   │   3. check the export subset; reject with located errors
   │   4. lower the `Expr` → Core IR
   ▼
Core IR (language-neutral, typed, statement-oriented)
   │   - serialisable to JSON (`leanto dump-ir`) for debugging and snapshots
   │
   ├── TS backend      → printer + runtime/ts
   ├── Ruby backend    → printer + runtime/rb
   ├── Python backend  → printer + runtime/py
   ├── Java backend    → printer + runtime/java
   ├── Go backend      → printer + runtime/go
   └── Rust backend    → printer + runtime/rs (ownership analysis: moves at
   │                     last use, clones before)
   │
Conformance vectors (JSON, produced by evaluating the real Lean code)
   └── replayed by node:test / Minitest / pytest / JUnit / go test /
       cargo test against each backend
```

All backends are written **in Lean** so there is one toolchain.

### 3.1 Why public `Lean.Meta` / `Expr`, not LCNF or IR
- Lean's `IR` (λRC) is untyped and full of RC/boxing instructions.
- Earlier versions of leanto lowered from LCNF (`Lean.Compiler.LCNF`,
  running `toDecl` + early passes with `@[csimp]` disabled to avoid
  compiler specialization of `List.foldl`/`Array.forIn'`/`HashMap.alter`).
  That coupled leanto tightly to private compiler internals that change
  between Lean releases, and still required workarounds for compiler
  specialization (`HashMap.alter` inside `do`-loops, `stored` LCNF fallback
  on large list literals).
- leanto now lowers directly from kernel `Expr` and public `Lean.Meta` APIs
  (`Leanto/Lower.lean`, `Leanto/Lower/{Prims,Basic,Do,Expr,Driver,Inline}.lean`),
  with zero imports of `Lean.Compiler.LCNF`:
  - `Meta.getUnfoldEqnFor?` yields clean equational definitions with
    `brecOn`/`WellFounded.fix`/mutual recursion encodings already removed.
  - Unfolding `match_1` / `_sparseCasesOn_*` matchers recovers plain
    `T.casesOn` and non-recursive `T.rec` splits directly.
  - `do`-blocks (`Id`, `Except`, `Option`, `ForIn`, `ForIn'`) lower directly
    to `Stmt.loop` over `Array`/`List`/`Vector`/`ByteArray` and Lean 4.36
    `Nat` ranges (`Std.Legacy.Range`, `Std.Rco`..`Std.Ric`).
  - Library calls (`List.foldl`, `HashMap.alter`, etc.) remain unspecialized,
    so `HashMap.alter` inside `for` loops lowers cleanly and order-blind
    table sinks like `freq.toList.any` stay recognizable.

### 3.2 Core IR (the original sketch; `Leanto/IR.lean` is the real one)

```lean
inductive Ty
  | nat | int | bool | string | unit
  | uint (bits : Nat)                -- UInt8/16/32/64, wraparound semantics
  | list (t : Ty) | array (t : Ty) | option (t : Ty)
  | except (e a : Ty)
  | fn (args : List Ty) (ret : Ty)
  | named (n : Name) (args : List Ty) -- user structures/inductives
  | var (n : Name)                    -- type parameters

structure Field where (name : String) (ty : Ty)
structure Ctor  where (name : String) (fields : List Field)

inductive TypeDecl
  | struct (n : Name) (params : List Name) (fields : List Field)
  | enum   (n : Name) (ctors : List String)             -- no fields anywhere
  | union  (n : Name) (params : List Name) (ctors : List Ctor)

-- Statement-oriented: Python has single-expression lambdas and statement-only
-- match, so everything is lowered to blocks that all three can print.
inductive Expr        -- pure, side-effect free, cheap
  | var (n : String) | lit (l : Lit)
  | call (f : Name) (args : List Expr)        -- user fn or runtime prim
  | field (e : Expr) (f : String)
  | construct (ty : Name) (ctor : String) (args : List Expr)
  | lambda (params : List (String × Ty)) (body : Block)

inductive Stmt
  | let_ (n : String) (ty : Ty) (e : Expr)
  | match_ (scrut : Expr) (arms : List Arm) (default : Option Block)
  | if_ (c : Expr) (t e : Block)
  | loop (body : Block) | break_ | continue_ | assign (n : String) (e : Expr)
  | return_ (e : Expr)

structure FnDecl where
  name : Name; params : List (String × Ty); ret : Ty; body : Block
  source : SourceLoc; proven : List Name   -- for doc comments
```

Rules:
- Every arithmetic op is a `call` to a named runtime primitive
  (`nat_sub`, `int_ediv`, …), never a raw operator. Backends decide whether a
  primitive prints as an operator (e.g. `nat_add` → `+`) or a helper call.
- Recursion is lowered to loops where possible (self tail calls at minimum).
- Names are kept as Lean `Name`s in the IR; each backend applies its own
  casing and reserved-word escaping.
- Lowering shapes (findings.md; first written against LCNF, §3.1): `x # i` → `field` (name from the
  kernel `StructureInfo`); `cases` on a structure → `let`s of fields;
  `cases` on `Bool` → `if_`; `Decidable` is a `Bool` (`d # 0` is the
  identity); `⊥` → an unreachable runtime error; `jp`/`goto` → a local block
  or function; local `fun` → `lambda`; `@C.mk ty… args` → `construct`;
  `.type` args and type params are dropped from values and turned into `Ty`
  generics; `lcErased`/`◾` params and args (proofs, `Prop`) are dropped.

### 3.3 Type mapping

| Lean | TypeScript | Python | Ruby | Java | Go | Rust |
|---|---|---|---|---|---|---|
| `structure` | `interface` (readonly) + constructor fn | `@dataclass(frozen=True, slots=True)` | `Data.define` | nested `record` | struct (value semantics), keyed literals | `pub struct` (snake_case `pub` fields) |
| enum-like `inductive` | `"a" \| "b"` | `Literal["a","b"]` | symbols | nested `enum` | named `string` type + one constant per ctor | `pub enum` (`Copy`) |
| tagged union | `{ tag: "x", ... }` | frozen dataclass per ctor + `type T = A \| B` alias | `Data` class per ctor in a module | `sealed interface` + one `record` per ctor | sealed interface (unexported marker method) + struct per ctor, type switch | `pub enum` with struct variants; recursive fields `Box`ed |
| `Nat` / `Int` | `bigint` | `int` | `Integer` | `BigInteger` | `rt.Nat` / `rt.Int`: immutable, `uint64`/`int64` fast path, big values as bytes in a string (`==` works) | `rt::Nat` / `rt::Int` (`u64`/`i64`, promoted to `num-bigint`) |
| `UInt64` etc. (`USize` is `UInt64`: 64-bit platforms only) | `bigint` + masking | `int` + masking | `Integer` + masking | `long` + masking (`UInt64`: bit pattern, unsigned ops) | `uint8`…`uint64` (native wrap; shifts `% N`; `rt.UDiv`/`UMod` for ÷0) | `u64` etc., `wrapping_*`, shifts modulo width |
| `Int8`..`Int64`, `ISize` (64-bit platforms only) | `bigint` + `asIntN` | `int` + wrap | `Integer` + wrap | `long` + `sintSignExtend`/`sintDiv`/`sintMod` | `int8`…`int64` (native wrap; `rt.SDiv`/`SMod` for ÷0 and `min/-1`) | `i8`..`i64` (`wrapping_*`, `checked_div`/`checked_rem`) |
| `Float` | `number` | `float` | `Float` | `double` | `float64` | `f64` |
| `Bool` / `String` | `boolean` / `string` | `bool` / `str` | `true/false` / `String` | `boolean` / `String` (length in code points) | `bool` / `string` (`rt.StrLength` counts runes) | `bool` / `String` |
| `Char` (a Unicode scalar value) | `string` of one code point; `<`/`<=` through `rt.charLt`/`charLe` (code points), native only against a literal below U+D800 | `str` of one code point (compares by code point) | `String` of one code point (UTF-8 byte order = code point order) | `int` code point (`Integer` boxed; `char` is a UTF-16 unit and cannot hold astral ones); literals `(int) 'a'`, `0x1D11E` | `rune` | `char` |
| `Option α` | `α \| null`; `rt.Some<A> \| null` (`{ some: v }`) when `α` is an `Option` or `Unit` | `α \| None`; `rt.Some[A] \| None` likewise | `nil` or the value; `Rt::Some.new(v)` likewise | `Optional<A>` (nests without boxing) | `rt.Option[T]` (a struct: nesting never collapses) | `Option<A>` (nesting is fine) |
| `Prod α β` | `readonly [A, B]` | `tuple[A, B]` | 2-element `Array` | `leanto.rt.Pair<A, B>` | `rt.Pair[A, B]` | `(A, B)` |
| `Except ε α` | `rt.Result` | `rt.Except[E, A]` = `rt.Ok \| rt.Err` dataclasses | `Rt::Ok \| Rt::Err` | `leanto.rt.Result<E, A>` (sealed: `Ok`/`Err`) | `rt.Except[E, A]` | `Result<A, E>` |
| `List` / `Array` | `readonly T[]` | `tuple[T, ...]` | frozen `Array` | immutable `java.util.List` | `[]T`, never written through (`rt.Push` clips first) | `rt::List<T>` (`Arc<VecDeque>`, copy-on-write) |
| `Std.HashMap` | `rt.HashMap` | `Mapping` over a fresh `dict` per update | frozen `Hash` | immutable `java.util.Map` | `rt.HashMap[K, V]` (copy on update) | `rt::Map<K, V>` (`Arc<BTreeMap>`) |
| `Std.HashSet α` | the map type of `α` to `Unit` (`ReadonlyMap<A, undefined>`, …): `insert`, `contains`, `erase`, `size`, `isEmpty` are the map primitives | `Mapping[A, None]` | frozen `Hash` to `nil` | `Map<A, Unit>` | `rt.HashMap[A, rt.Unit]` | `rt::Map<A, ()>` |
| `Std.TreeMap α β cmp` (ordered by the builtin `compare` of a scalar key type, §3.3.1) | `rt.TreeMap<K, V>` (persistent, in key order) | `TreeMap[K, V]` | `Leanto::Rt::TreeMap` | `leanto.rt.TreeMap<K, V>` (a comparator per map) | `rt.TreeMap[K, V]` (a comparator per map) | `rt::TreeMap<K, V>` (persistent, `Arc` nodes) |
| `Std.TreeSet α cmp` | `rt.TreeMap<K, undefined>` | `TreeMap[K, None]` | `Leanto::Rt::TreeMap` to `nil` | `leanto.rt.TreeMap<K, Unit>` | `rt.TreeMap[K, rt.Unit]` | `rt::TreeMap<K, ()>` |
| `match` | `switch` on tag | `match` / `case ShapeCircle(r=r)` (`if xs`/`is None` for List/Option) | `case/when` on the `Data` class | exhaustive pattern `switch` (record patterns) | `switch x := x.(type)` / `if x.IsNone()` | `match` |
| function values | arrow functions | `Callable` | lambdas | `java.util.function.Function` / `leanto.rt.Fn3`… | `func` values | `Arc<dyn Fn + Send + Sync>`; plain closures for `map`/`fold`/… |

### 3.3.1 Ordered maps: `Std.TreeMap` and `Std.TreeSet` (2026-12-08)

Status: implemented in all six languages (2026-12-08; the test inputs are
Fixtures/OrderedMap.lean and Fixtures/Replay/OrderedMap.lean, the refusals
Fixtures/OrderedMapUnsupported.lean; docs/findings.md has what was learned).
The `HashMap` mapping above cannot iterate in Lean's order (§3.4); `TreeMap`
can, because its order is part of its definition: the keys' `compare`.

**Lean 4.36 facts** (checked with `#check` and `#eval`). `Std.TreeMap α β cmp`
is a structure over `DTreeMap α (fun _ => β) cmp`; `Std.TreeSet α cmp` is a
structure over `TreeMap α Unit cmp`. `cmp` is a parameter of the *type*: its
default (`by exact compare`) makes `TreeMap String Nat` elaborate to
`TreeMap String Nat (@compare String String.instOrd)`. Core has no
`Ord (α × β)` instance, so a pair key needs an explicit `cmp`. Operations
that exist: `insert`, `erase`, `get?`, `m[k]?`, `m[k]!`, `getD`, `contains`,
`k ∈ m` (decidable), `size`, `isEmpty`, `toList`, `keys`, `values`,
`keysArray`, `toArray`, `foldl` (`TreeMap` has no `fold`), `forIn`
(`for (k, v) in m`), `ofList`, `ofArray`, `insertIfNew`, `alter`, `modify`,
`filter`, `any`, `all`, `minKey?`, `maxKey?`, `minEntry?`, `maxEntry?`,
`union`, `inter`, `diff`, `map`, `beq` (`==`, with `[BEq β]`). `TreeSet` has
`insert`, `erase`, `contains`, `size`, `isEmpty`, `toList`, `toArray`,
`ofList`, `ofArray`, `foldl` (no `fold`), `filter`, `any`, `all`, `min?`,
`max?`, `forIn`, `union`. `TreeSet.keys` and `TreeMap.min?` do not exist.
`ofList` with a repeated key keeps the last value. `TreeMap` has no
`ToJson` instance.

**Supported in v1**; anything else is a located error that names it:
`∅`/`empty`, `insert`, `erase`, `get?`/`m[k]?`, `getD`, `contains`/`∈`, `size`, `isEmpty`,
`toList`, `keys`, `values` (maps), `toList`/`toArray` (sets), `foldl`, `for`
over entries (`for (k, v) in m`) and over set elements, `ofList`/`ofArray`,
`minKey?`/`maxKey?` (maps), `min?`/`max?` (sets), `filter`, `any`, `all`.
`get!`/`m[k]!` is rejected in v1: its panic text is Lean's library text, which
leanto would have to copy (§3.4), and `getD` is the total form.
Not in v1: `==` (`TreeMap.beq`; a later step, for scalar values first),
`union`, `inter`, `diff`, `map`, `alter`, `modify`, `insertIfNew`,
`insertMany`, `minEntry?`, `maxEntry?`, `keysArray`, `toArray`, `get!`.
A map whose values are `Option`s or `Unit` is refused (a `none` value and an
absent key share the representation in TypeScript, Python and Ruby).

**Key types in v1**: `Nat`, `Int`, `String`, `Char`, `Bool`, `UInt8`,
`UInt16`, `UInt32`, `UInt64`, with the comparator `@compare K inst` where
`inst` is the library's instance: an allowlist of names (`instOrdNat`,
`instOrdInt`, `String.instOrd`, `instOrdChar`, `instOrdBool`,
`UInt8.instOrd`, …), so a user's own `Ord Nat` instance does not count.
Rejected with a located error:
- **any other comparator**: `fun a b => compare b a`, `lexOrd.compare`, a
  hand-written `cmp`. The generated map orders keys by the builtin
  `compare` of their type and nothing else.
- **user `Ord` instances**, hand-written or `deriving Ord`, as `BEq` on a
  `HashMap` key is rejected.
- **pairs, `Option`, `List`**: Lean has an `Ord` for `Option` and `List`
  (`instOrdOption`, `List.instOrd`); pairs have none by default. They come
  in a later step, once their orders are tested against Lean.
- **`Int8`..`Int64`, `ISize`, `Nat53`, `Int53`, `Float`, `Unit`**: no
  allowlisted instance here, and v1 adds none.

**The order each host implements** (Lean's `compare`, exactly):
- `Nat`, `Int`: arbitrary precision, the ordinary order.
- `UInt8`..`UInt64`: unsigned. Java's `UInt64` is a `long` bit pattern and
  compares with `Long.compareUnsigned`.
- `Bool`: `false < true`.
- `Char` and `String`: by Unicode scalar value (code point). That is also
  the UTF-8 byte order, so `"" < "a"`, `"a" < "ab"`, `"z" < "é"`, and
  `"\u{E000}" < "😀"` (U+E000 is below U+1F600; UTF-16 orders them the other
  way, so TypeScript and Java compare code points, not `<`/`compareTo`).
  Python, Ruby, Go and Rust compare the UTF-8 bytes or code points directly.
  The replay suite pins these cases against Lean's own results.

**Representation.** One persistent AVL tree per map, in every language.
Nodes (`key`, `value`, `left`, `right`, `height`, `size`) are never changed
after they are made. An update copies the O(log n) nodes on its path and
shares the rest, so an older version is still exact. Values are immutable
everywhere (§3.4), so no version bookkeeping (Baker's trick, as `PMap` does
for `HashMap`) is needed. Costs: insert, erase, get and contains are
O(log n), shared or not, as in Lean; size O(1); `toList`, `keys`, `values`,
`filter`, `any`, `all` O(n); `ofList` O(n log n); min and max O(log n). The
comparator is stored in each map when the map is made (`tmap_empty`,
`tmap_of_list`, a codec), so the operations take no key function.
Rejected: a sorted array (every insert copies it, so n inserts are O(n²));
the host's sorted maps (none in TypeScript, Python or Ruby; Java's and Go's
are mutable and would need the version machinery; Rust's `BTreeMap` in an
`Arc` costs O(n) when shared). An AVL tree is at most about 1.44·log₂ n
high, so the recursive walks stay shallow (a million keys: 30 levels).

**IR.** `Ty.tmap (k v : Ty)`; a `Std.TreeSet` is `tmap k .unit`, as a
`HashSet` is `map k .unit`. Primitives, all `tmap_*`: `tmap_empty kind` and
`tmap_of_list kind xs` / `tmap_set_of_list kind xs` take the key kind as a
literal (`"nat"`, `"int"`, `"string"`, `"char"`, `"bool"`, `"uint8"`, …),
because the map they make carries its comparator. `tmap_insert m k v`,
`tmap_erase m k`, `tmap_get m k` (an `Option`), `tmap_get_d m k d`,
`tmap_contains m k`, `tmap_size m`, `tmap_is_empty m`, `tmap_to_list m`
(pairs in key order), `tmap_keys m`, `tmap_values m`, `tmap_foldl f init m`
(`f acc k v`), `tmap_set_foldl f init m` (`f acc k`), `tmap_filter f m`,
`tmap_set_filter f m`, `tmap_all m f`, `tmap_any m f`, `tmap_set_all m f`,
`tmap_set_any m f`, `tmap_min_key m`, `tmap_max_key m`. A set's `insert` is
`tmap_insert` with a `unit` value, and its `toList` is `tmap_keys`.
Lowering (Leanto/Lower/): `lowerTy` maps both types once the key and
comparator checks pass; the `cmp` argument is dropped from each call, as the
`[BEq]` argument is for `HashMap`; a `for` loop over a map becomes a loop over
`tmap_to_list` (over `tmap_keys` for a set), so no backend sees a `ForIn`.

**JSON** (§3.5). An array of `[key, value]` pairs in key order (a set: an
array of keys). The encoded text of a map is therefore determined by its
contents, as for `HashMap`, and `toList` agrees with it. Decoders require
the keys to be strictly increasing: a repeated or out-of-order key is
rejected with a `DecodeError` at its path (`$[3]: keys must be strictly
increasing: this key is not after the one before it`). Lean's `EncodeJson`/`DecodeJson` for the two
types (Leanto/Json.lean, JsonDecode.lean) do the same, so the vectors check
it.

**Per language.** The table row above gives each type. Each runtime gets a
`TreeMap` (the AVL tree, its comparator, the operations) next to its
`HashMap`, and a codec `treeMapCodec(k, v)` (`tree_map_codec` in Python and
Rust, `TreeMapCodec` in Go and Java) beside `mapCodec`. Sets are the map
operations on `unit` values.

### 3.4 Semantics that must be preserved (runtime primitives)

These are where naive translations silently diverge. Each runtime implements
them, and conformance vectors must include cases that exercise them: they are
`Fixtures/Semantics.lean`, whose cases (`Fixtures/Replay/Semantics.lean`,
~8,500) every language replays against Lean's results
(`tests/vectors/replay.json`).

- **`Nat` subtraction truncates at 0**: `3 - 5 = 0`.
- **Division by zero returns 0** (`Nat` and `Int`, `/` and `%`). JS, Python and
  Ruby all throw.
- **`Int` `/` and `%` are Euclidean** (`Int.ediv`/`Int.emod`; remainder never
  negative). JS truncates; Python and Ruby floor. All three differ on some
  negative inputs.
- **`UIntN` wraps** modulo 2^N. `USize` is a `UInt64` (Lean's on 64-bit
  platforms, the only ones leanto supports), except a `for` loop's array
  index, which never wraps and stays a `Nat` (`loopIndexVars` in Lower).
- **`IntN` (`Int8`..`Int64`, `ISize`) wraps** modulo 2^N, and its `/` `%`
  are the twos-complement machine ops (`BitVec.sdiv`/`srem`): `-7 / 2 = -3`
  and `-7 % 2 = -1` (truncating, sign of the dividend), so they differ from
  `Int.ediv`/`emod` (Euclidean). `div` by 0 is 0 and `mod` by 0 is the
  dividend; `min / -1` wraps to `min`. Shifts move by the amount `smod` the
  width made non-negative, and right shifts are arithmetic. `ofNat`/`ofInt`
  take the value modulo the width; `toNat` maps negatives to 0; widening
  sign-extends and narrowing truncates to the target width. `IntN.toFloat`
  is round-to-nearest (exact for the small widths); `Float.toIntN`
  truncates toward zero, maps `NaN` to 0, and clamps to `±2^(bits-1)`.
- **`String.length` counts Unicode code points.** JS `.length` counts UTF-16
  units; use a helper. Python/Ruby match. Positions (`String.Pos`) count
  UTF-8 bytes instead: see "String positions" below.
- **`Char` is a code point** (`Ty.char`). `Char.ofNat n` is `'\0'` unless `n`
  is a scalar value (a surrogate or anything past U+10FFFF, including values
  past 2^32, gives `'\0'`). Ordering is by code point: JS compares strings by
  UTF-16 units, which puts U+E000–U+FFFF above astral characters, so TS
  compares through `codePointAt` unless one side is a literal below U+D800.
  Lean's `Char.isUpper`/`toUpper`/… are ASCII-only: they are lowered from
  Lean's own definitions, never mapped to the host's Unicode-aware ones.
  `Char.ofNat 65` is a literal (`IR.peephole`), and comparisons through
  `c.val` become `Char` comparisons.
- **Strings are mapped as whole-string operations** where Lean has them:
  `toList`/`mk`/`ofList`, `push`, `singleton`, `splitOn`.
  `splitOn ""` is `[s]`; otherwise the leftmost non-overlapping occurrences
  with empty parts kept (Ruby's `split` drops trailing empties, maps `""` to
  `[]` and treats `" "` as awk-style whitespace, so its runtime wraps it;
  Java's `split` takes a regex and drops trailing empties, so its runtime
  scans with `indexOf`).
- **A `String.Slice` is its contents.** Lean's `take`, `drop`, `takeEnd`,
  `dropEnd`, `takeWhile`, `dropWhile`, `takeEndWhile`, `dropEndWhile`,
  `dropPrefix?`, `dropSuffix?`, `dropPrefix`, `dropSuffix`, `trimAscii*`,
  `startsWith`, `endsWith`, `contains`/`any`, `all` and `replace` return or
  take slices (byte positions into a string) and are generic in a pattern
  (`Char`, `Char → Bool` or `String`). leanto represents a slice by the
  string it covers, lowers `copy`/`toString`/`toSlice` to nothing, and
  redirects each function, per pattern kind, to a definition over code
  points in `Leanto.Impl`; `contains` and `replace` with a string pattern
  are the host's substring search and replace instead (`strReplace` in
  TypeScript splits and joins, since `replaceAll` reads `$&` in the
  replacement; Ruby's `gsub` takes a block for the same reason with `\1`;
  Java's replaces an empty pattern by code point, not UTF-16 unit). The
  pattern's searcher and iterator instances are dropped. A slice's
  underlying string and its bounds in it (`Slice.str`, `startInclusive`,
  `endExclusive`, `Slice.Pos.str`) are rejected where Lean's compiler has
  not already worked them out (`(s.toSlice.drop 1).str` is `s` by the time
  leanto reads it); `String.Slice.mk str b e` is the contents between `b`
  and `e`.
- **String positions are UTF-8 byte offsets, as in Lean** (decided
  2026-12-04). `String.Pos.Raw`, `String.Pos s` and `String.Slice.Pos s`
  lower to a `Nat`, the offset `p.byteIdx` Lean computes with; the proof
  that a position is valid is erased, and a slice's positions count from
  the slice's start, which agrees with a slice being its contents. The
  offset is the value, rather than a host index (a UTF-16 index in
  TypeScript and Java, a code point index in Python), because Lean code
  sees it: `p.byteIdx`, `⟨n⟩ : Pos.Raw`, `p + c` (`c.utf8Size` bytes on),
  `offsetBy`, and positions in the middle of a character, which `Pos.Raw`
  allows and a host index cannot express. Five runtime primitives give
  Lean's meaning on any offset, mid-character and past the end included:
  `string_utf8_size` (`utf8ByteSize`), `string_get` (`Pos.Raw.get`: the
  character starting at the offset, else `'A'`, Lean's `default`),
  `string_is_valid` (the end, or a character's first byte),
  `string_prev` (the start of the character before, or of the one the
  offset is inside; `p - 1` past the end) and `string_extract` (nothing
  unless `b` starts a character before `e`; to the end if `e` is not a
  position). Three more search from a position, so that a search costs
  what it skips, as in Lean: `string_find` and `string_rev_find` with a
  `Char` or a predicate, `string_find_str` with a string. Go, Rust and
  Ruby index the string's own UTF-8 bytes. TypeScript, Java and Python
  read a UTF-8 copy of a non-ASCII string, made on first use and kept for
  the 4 strings used last (an ASCII string needs none: a byte offset is
  its index; Python's `isascii` is O(1), TypeScript and Java check once
  per string). TypeScript empties its cache once the host's synchronous
  code is done (a microtask), so the copies do not outlive the call (TS
  audit #13: a module-level cache held ~200 MB after four searches in
  20 MB strings). Each cache entry is keyed by the string object last passed,
  behind an O(1) test of the last string: an equal string held by another
  object would otherwise be compared character by character on every
  lookup (bin/test --perf found this: a parser was quadratic in all
  three). Everything else is `Leanto.Impl` ("Positions") or written out by
  Lower over those: `next` (`p + (get s p).utf8Size`, so `next` past the
  end or mid-character gives Lean's `p + 1`), `atEnd`, `get?`, `get!`,
  `next?`, `prev?`, `pos?`, `sliceFrom`/`sliceTo`/`slice?`, equality and
  `IsAtEnd` decisions, and `split`/`splitInclusive` (the pieces of a
  split are an iterator, `Std.Iter`, of which only `toList` and `toArray`
  are supported: a `for` loop over it is inlined by Lean into the
  iterator's internals; `split ""` matches before every character and at
  the end, unlike `splitOn ""`). Library code over positions (the legacy
  `String.Iterator`, `splitToList`, `Substring.Raw`, `offsetOfPos`,
  `substrEq`) translates from Lean's own definitions. In Rust a string
  passed to a function and used again is cloned, so the `Option` and
  panicking forms (`get?`, `next?`, `pos?`, …), which are `Leanto.Impl`
  functions, cost O(n) per call there; `get`, `next` and the searches do
  not (docs/costs.md). Fixtures/StrPos.lean checks every byte offset of
  text with 1- to 4-byte characters against Lean's own results.
- **Hash map and set iteration order is not reproduced.** `toList`, `fold`,
  `keys`, `forIn` and the like on `Std.HashMap`/`HashSet` are rejected with
  an error naming the operation: Lean's order comes from its bucket layout,
  which depends on the hash functions (a MurmurHash variant for strings) and
  on the whole insertion/erasure/resize history, so reproducing it would mean
  emulating Lean's hash table in all six runtimes instead of using host maps.
  Measured on the corpus (2026-11-28): this blocks 4 functions (verina
  advanced_29/35/55, basic_22), all of which use the order in an
  order-independent way (`any`, a max fold, `find?` of a unique element,
  `mergeSort` afterwards) that a checker cannot tell from an
  order-dependent one. Order-independent operations are supported; in
  do-blocks they reached the stored LCNF (when lowering started there, §3.1) as `Raw₀.insertIfNew`/`contains`
  specialisations wrapped in `HashSet.mk`/`HashMap.mk`/`DHashMap.mk`, which
  Lower sees through (only `Raw.mk` is a fresh, empty table).
- **Map updates** must leave the old map as it was, and should not copy it.
  Lean updates a map in place when its reference count is 1, so a loop that
  inserts 16,000 keys is linear; copying on every insert made it quadratic
  in the garbage-collected languages (6.5 s in TypeScript). Their runtimes
  now keep versions (Baker's trick): a map (`PMap` in TypeScript, Python,
  Ruby and Java; `HashMap` in Go) is either the newest version of its line
  of updates, holding a host map, or an older one, holding the next version
  and the entries to restore. An update changes the host map in place, gives
  it to the new version and turns the old one into an undo note, O(1)
  whatever holds the old version. Reading an old version first rebuilds a
  private copy for it from the newest one (what every update cost before),
  after which it is the newest of its own line. Iteration runs over a copy,
  since a callback may update the map being iterated. A host map passed in
  is never changed: the first update copies it. The versions of one line
  share a lock in Python, Ruby, Java and Go, so threads can share maps as
  they would any immutable value; JavaScript has no shared memory. No
  analysis is involved, so the result is correct however a map is aliased:
  through variables, structures, lists, closures, other maps, or host code.
  Rust needs none of this (`Arc::make_mut` sees the count).
  An old version reaches every later one through the notes, so a version
  host code keeps would keep every update made after it (TS audit #5: +36
  MB per 100,000 updates of a 10-key map). Every runtime with versions
  (TypeScript, Ruby, Python, Java, Go) cuts the line: once
  the notes since its last copy outnumber 2n + 16, the next update copies
  the map (O(1) per update amortized) and the version before it keeps its
  own entries, so a kept version holds O(n) notes and one copy.
- **Array updates in place.** Host arrays have no version or count, so
  `Leanto/Own.lean` decides statically which arrays nothing else can see.
  It tracks ownership per *place*: a variable and a chain of structure
  fields (`s`, `s.log`, `s.a.b`). An update (`push`, `++`, `set`) whose
  array is an owned place that is dead afterwards is done in place
  (`array_push_owned`, …); a place moves with its value (a `let`, a field,
  a `return`, an argument) only when it is dead after the statement, path
  by path (`s.count` read later does not keep `s.log` alive), and occurs
  nowhere else in it; any other use (an argument the callee does not
  consume, a closure, a `match`) gives up ownership. Joins intersect;
  loops and folds take a greatest fixpoint. Ownership starts only at a
  private copy (`array_own`), placed on demand at a loop's or fold's entry
  or at a literal, and written only when an in-place update consumes it.
  Across calls, each function has the parameter places it consumes, and a
  call that can pass those places owned (and dead) calls a hidden *owned
  variant* of the callee (`step_owned`), whose result places are owned per
  a summary (a greatest fixpoint over all variants). A `@[leanto]`
  function, called by host code that may keep what it passes, never owns
  its arguments: host values are never updated behind the host's back.
  Not for Rust, which counts references itself. In Python, whose arrays
  are tuples, an owned array is a list (`rt.own`, an `rt.Owned` list typed
  as the tuple it stands for), and ownership never just ends: wherever an
  owned place stops being owned while its value is still seen (an escape,
  a join or loop back edge that does not keep it, a `return` its caller
  does not own, every `return` of a `@[leanto]` function), it is made a
  tuple again (`array_freeze`, `freeze_fields`). Lists therefore never
  reach host code, `==`, hashing or a codec; an `Owned` list raises if
  compared, so a mistake fails loudly instead of answering `False`.
- **Lists built by `::`.** `x :: xs` puts `x` in front, which copies a host
  array. A list variable (or `foldl` accumulator) that is only consed onto,
  and otherwise read only for its length or emptiness, holds a private array
  of its elements in reverse (`list_rev_own`, once), so `x :: v` is a push
  (`array_push_owned`). Where a `return` reads it, `list_unrev` gives the
  list (a reversed copy), and `v.reverse` there is the array itself
  (`array_freeze`). Loops `Unrecurse` makes of a recursion that conses onto
  its own result (`(f x) :: go xs`) are covered: the unwinding loop conses
  onto `result`. In Python too, whose builder is a list the generated code
  types as the tuple it stands for, and which `unrev`/`freeze` turn into a
  tuple before anything else sees it.
- **Strings built in place.** A string variable (or `foldl` accumulator)
  that is only appended to (`push`, `++`) and read only in a `return`
  becomes a builder of type `Ty.strBuf`: Java's `StringBuilder`, Go's
  `*strings.Builder`, a mutable Ruby `String`, a Python list of pieces
  (`strbuf_of`, `strbuf_push`, `strbuf_append`, `strbuf_str`). A parameter
  gets a builder of its own. Not for TypeScript, whose engines concatenate
  strings in constant time (ropes), or Rust, which appends in place already.
- **Costs** are part of the semantics a user sees: generated code that is
  quadratic where the Lean is linear is a bug of the same kind as a wrong
  result. Since control flow is translated one for one, only an operation
  can cost more in a host than in Lean, and the operations are a closed
  set: [costs.md](costs.md) lists every primitive and printer pattern with
  its cost in Lean and in each language, and marks the ones a language
  pays asymptotically more for. `bin/test` fails when a primitive has no
  row (tests/perf/check_costs.py); `bin/test --perf` times a benchmark per
  marked row (Fixtures/Perf.lean) at four sizes in Lean and every language
  and fails when the growth exponents disagree with the table
  (tests/perf/compare.py). The marks are the list of what to fix.
- **Nested `Option`** must not collapse: `some none ≠ none`. TypeScript,
  Ruby and Python box the value of an `Option` whose argument is an
  `Option` or `Unit` (§3.3); Lower marks the primitives that build or take
  apart such an `Option` (`option_some_boxed`, `list_find_boxed`, …, see
  "Nested `Option`" in Leanto/IR.lean), and `eraseOptionBoxes` drops the
  marks for Java, Go and Rust, whose options nest. Generic code cannot box
  by its type argument: in `def lastOf : List α → Option α`, `some x` is
  `x` whatever `α` is. So a call of a generic function with a nullable type
  argument goes to a copy of the function at that argument's *shape*: its
  `Option`s down to a non-nullable type, which is a hole, a type parameter
  of the copy. `lastOf (α := Option Nat)` and `lastOf (α := Option β)`
  inside generic code over `β` both call `lastOf._boxed.OptionT`
  (`lastOf_at_OptionT<T>` in generated code), lowered with `α := Option
  T`, where `some x` boxes like any other nested `Option`;
  `Option (Option Nat)` is `OptionOptionT`, `Unit` is `Unit`
  (`Lower.instCall?`, `nullableShape`). This is sound because generic code
  only ever runs at non-nullable type arguments: every call at a nullable
  one goes to a copy, inside copies too, so a hole is never `null`, and
  `Option β` in generic code is `β | null`. Host code calling a generic
  `@[leanto]` function is the exception (limitations.md). The function's
  other type arguments stay type parameters; a call inside the copy at the
  same shape is the copy itself (recursion, loops). A function that calls
  itself at a deeper `Option` would need a copy per depth: copies stop at 8
  nested `Option`s with an error. A type with a field `Option α` (directly
  or through another type) at a nullable `α` is likewise a copy of the type
  at that shape (`Holder_at_OptionT<T>`), with its own JSON codec. Keying by
  shape, not by the concrete type, matters for Java, Go and Rust:
  `Holder (Option Nat)` built by generic code over `β` and by concrete code
  must be one nominal type. Copies are made in every language (Java, Go
  and Rust do not need them, but the IR is shared and they are the same
  code at a narrower type). Before 2026-12-04 copies were per concrete type
  (`lastOf_at_OptionNat`), and a call at an `Option` of the caller's own
  type parameter was rejected.
- **Structural equality**: Python dataclasses and Ruby `Data` have it; TS needs
  generated `equals`/`hash`.
- **Recursion depth**: Python's default limit is 1000. Self tail calls are
  loops; other linear self recursion becomes a loop with explicit stacks
  (`Leanto/Unrecurse.lean`). Tree recursion over a recursive type and
  mutual recursion become a loop over the bodies of the group, with a state
  number and typed stacks (`Leanto/Machine.lean`), entered only below a
  depth of 200 so that shallow calls stay calls; mutual tail calls are a
  loop outright. Calls inside lambdas (`cs.attach.map fun c => f c`) still
  use the host stack.

### 3.5 JSON encoding (generated codecs in all six languages)

One encoding, written by Lean (`Leanto.EncodeJson`, Leanto/Json.lean, with
`deriving Leanto.EncodeJson`) and by the generated codecs, and read by the
vectors:

- `Nat`/`Int`/`UIntN` → JSON **strings** of decimal digits (no float loss).
  Decoders take the canonical form only: no leading zeros, no `"-0"`, no
  JSON numbers; `UIntN` below 2^N.
- `Bool` → boolean; `String` → string (a lone surrogate is rejected);
  `Char` → a string of one code point; `Unit` → `null`.
- `Float` → the string of its IEEE-754 bits, `"0x"` + 16 hex digits
  (`0x4008000000000000` for `3.0`), so every value round-trips exactly in
  every language: `-0.0`, `±Inf` and subnormals keep their bits. Lean has
  one NaN (0x7ff8000000000000): its `Float.ofBits` — and so its decoder —
  canonicalises a non-canonical payload at once, and the generated decoders
  and every Float operation do the same, so a NaN's bits are always the
  canonical ones. Decoders take exactly that form.
- Structures → objects keyed by Lean field names exactly as written
  (camelCase, and `get?`, `head!`, `x'` too, though the generated property
  is `get_`), in declaration order; proof fields are left out.
- `Fin n` → its value (a `Nat`), `Vector α n` → an array, `{x // p x}` →
  `x`. Decoders check what the types promise and the encoding drops: a
  `Fin n` below `n`, a `Vector` of `n` elements, and each proof field
  (`decide p` over the decoded fields, a generated `T.<field>_ok`). An
  invariant they cannot check (not decidable, a bound leanto cannot
  compute) makes `leanto gen` refuse the type's codec with a located error
  (docs/limitations.md, "JSON codecs").
- Enums → strings. Unions → `{"tag": "<ctor>", ...fields}`. The strings are
  Lean's constructor names as written (`on'`; in TypeScript and Python an
  enum value is that string). A field named `tag` is written `tag_`, in
  structures and unions alike (as the TS property is). Lower keeps Lean's
  names in the IR next to the generated ones (`Field.key`, `Ctor.tag`, an
  enum's `tags`), and every backend's codec writes those.
- `Option` → `null` for `none`, the value for `some`; when the inner type's
  encoding can itself be `null` (`Unit`, `Option`) `some` boxes it as
  `{"some": ...}`. In TypeScript that is also the boxed value (§3.3), read
  and written by `rt.boxedOptionCodec`.
- `Except` → `{"ok": value}` / `{"error": value}`; an object with both is
  rejected.
- `List`/`Array` → arrays; `α × β` → a 2-element array (so `α × β × γ` is
  `[a, [b, c]]`).
- `Std.HashMap` → an array of `[key, value]` pairs; `Std.HashSet` → an
  array of elements. Both are sorted by the JSON text of the key in code
  point order, so equal maps give equal text in every language, whatever
  their history. Decoders reject duplicate keys. Generated code represents
  `HashMap α Unit` as a set, so it is encoded as one.
- `Std.TreeMap` → an array of `[key, value]` pairs in key order, `Std.TreeSet`
  an array of keys in key order; decoders reject a key not greater than the
  one before it (§3.3.1).
- Text is what `JSON.stringify` writes: no whitespace, only `"`, `\` and
  characters below U+0020 escaped (`\b \t \n \f \r`, else `\u00xx`).
- An object with a repeated key is rejected, anywhere in the text (Lean's
  `Json.parse` rejects it; `JSON.parse` would keep the last value, so two
  parsers could read different values): every runtime's parser fails with
  `$: duplicate key "k" in an object`. TypeScript decodes parsed values, so
  JSON text from elsewhere goes through `rt.parseJson(text)` (`JSON.parse`
  plus that check), not `JSON.parse`.
- Decoders ignore object fields the type does not have, and throw an error
  naming the JSON path of the first malformed value (`$.items[2].qty:
  expected a Nat as a string of decimal digits, got the number 3`).
- Types with a function field (type class records such as `BEq`), and types
  containing one, have no codec.

**TS** (`leanto gen --to ts`, unless `--no-codecs`): `M.codec.ts` next to
`M.ts` exports `TCodec: rt.Codec<T>` per type (`TCodec(cA, …)` for a
generic one, from the codecs of its parameters), and `encodeT`/`decodeT`
for a type without parameters; the runtime has the builtin codecs
(`rt.natCodec`, `rt.listCodec(c)`, `rt.mapCodec(k, v)`, …), `rt.Json` and
`rt.DecodeError`. Codecs recurse on the JS stack; an outermost
`encode`/`decode` that runs out of it falls back to an explicit work stack
(the `encodeSteps`/`decodeSteps` generators of a type that nests), so depth
is bounded by memory (tests/vectors/DeepCodecs.lean: 100,000 deep). Ground
truth is Lean: tests/vectors/Codecs.lean writes 92
values of the fixture and example types (Paxos and Raft clusters, steps,
ORSet replicas, Semver, Billing, …) with the derived encoder;
tests/ts/codec.test.ts checks that each decodes to the value TS computes
and that TS encodes that value to the same text, then round-trips random
values and checks decoder errors.

**Rust** (`leanto gen --to rs`, unless `--no-codecs`): each module has a
`t_codec() -> rt::Codec<T>` per type (`t_codec(c_a, …)` for a generic one),
and `T::to_json`/`T::from_json` for a type without parameters. `rt::Codec`
holds an encoder and a validating decoder (`encode(&v) -> String`,
`decode(&str) -> Result<T, rt::DecodeError>`); the runtime has the builtin
codecs (`rt::nat_codec()`, `rt::list_codec(c)`, `rt::map_codec(k, v)`, …)
and its own small JSON parser, so codecs add no dependency (only
`nat_codec`/`int_codec` need `Nat`/`Int`, which a crate using them always
builds; a crate without them gets them from its optional `bigint` feature). Errors are the TypeScript decoders', word for
word. tests/rs/tests/codec.rs replays the same vectors as the TS test and
checks the same malformed inputs, plus `Nat53`/`Int53` numbers and map
fields.

**Java** (`leanto gen --to java`, unless `--no-codecs`): each type has
static members: `T.CODEC` (a `leanto.rt.Codec<T>`), or `T.codec(cA, …)` for
a generic one, and `toJson()`/`T.fromJson(text)` for a type without
parameters. `Codec` has `encode(v)` and `decode(text)`, which throws
`leanto.rt.DecodeError` (`path()`, `detail()`); `leanto.rt.Codecs` has the
builtin codecs (`Codecs.NAT`, `Codecs.uint(8)`, `Codecs.list(c)`,
`Codecs.map(k, v)`, …) and `leanto.rt.JsonValue` the parser: plain JDK.
tests/java/CodecTest.java replays the vectors and the Rust test's checks.

**Go** (`leanto gen --to go`, unless `--no-codecs`): each package has a
`TCodec() rt.Codec[T]` per type (`TCodec(cA, …)` for a generic one).
`rt.Codec` has `Encode(v) string` and `Decode(text) (T, error)`, the error
an `*rt.DecodeError` (`Path`, `Message`); `rt/json.go` has the builtin
codecs (`rt.NatCodec()`, `rt.ListCodec(c)`, `rt.MapCodec(k, v)`, …) and
the parser, standard library only. tests/go/codec_test.go replays the
vectors and the Rust test's checks. In both, errors are the TypeScript
decoders' word for word.

**Python** (`leanto gen --to py`, unless `--no-codecs`): each module ends
with `t_codec: rt.Codec[T]` per type (a function `t_codec(c_a, …)` for a
generic one). `rt.Codec` has `encode(v) -> str` and `decode(text) -> T`, plus
`encode_value`/`decode_value` for data already parsed (`json.loads`); the
runtime has the builtin codecs (`rt.nat_codec`, `rt.list_codec(c)`,
`rt.map_codec(k, v)`, …) and `rt.DecodeError` (a `ValueError` with `path`
and `message`). Only the standard library: text is `json.dumps` without
whitespace or ASCII escaping, numbers in messages are written as JavaScript
writes them, and `NaN`/`Infinity` are not JSON. **Ruby** (`--to rb`, unless
`--no-codecs`): a module function `t_codec` per type (memoized;
`t_codec(c_a, …)` for a generic one) returning a `Leanto::Rt::Codec` with
the same four methods, over `JSON.generate`/`JSON.parse` (decoded values are
frozen); `Leanto::Rt::DecodeError` has `path` and `reason`. Enums are
symbols in Ruby, so an enum codec maps each constructor name to its symbol
(`"electionTimeout"` ↔ `:election_timeout`). In both, `some v` is `v`,
except for an `Option` of a type whose encoding can be `null` (`Option
(Option α)`, `Option Unit`), whose values are boxed (`rt.Some`,
`Leanto::Rt::Some`) and encoded `{"some": v}` by `boxed_option_codec`, as in
TypeScript; `option_codec` raises on such a type. Errors are the
TypeScript decoders', word for word, with one exception: Ruby's `JSON.parse`
rejects a lone high surrogate escape itself, so that error is `$: not JSON:
…`. tests/py/codec_test.py and tests/rb/codec_test.rb replay the same
vectors and malformed inputs as the TS and Rust tests.

### 3.6 Export subset and rejected constructs

Allowed (grows by milestone): structures, inductives (non-indexed, no
dependent fields), `Nat`/`Int`/`Bool`/`String`/`UIntN`, `List`/`Array`/
`Option`/`Except`, `let`, `match`, `if`, closures, a fixed set of type
classes (`BEq`, `Ord`, `Hashable`, arithmetic), total recursion, `Id`/`Except`
do-blocks with `let mut`/`for`/`return`/`break`.

Always rejected in exported code and its dependencies, with a located error:
`partial`, `unsafe`, `@[extern]` (other than the library ones with a
primitive), `dbg_trace`, `IO`, `ST`, `Float32` (a 32-bit float does not
round-trip a `Float`), `sorry`. Proofs and `Prop`-typed arguments are erased.
`Float` itself (IEEE-754 binary64, §3.3) is supported, edge for edge: NaN
(which is one value: every operation produces the canonical NaN),
±Infinity, ±0, ties-to-even rounding, division by zero, `Float.toString`
(C `%f`), the truncating `Float.toUInt8`..`toUInt64` and the signed
`Float.toInt8`..`toInt64` (toward zero, `NaN` to 0, clamped to the range).
One caveat: `Float.pow` is the host's `pow` (libm where there is one), and
`pow` is not bit-identical across platforms (Go's `math.Pow` disagrees with
glibc's libm at the last ulp on ~0.15% of random inputs; the other runtimes
call their host's libm). `pow`'s reproducible cases (NaN for a negative
base with a non-integral exponent, `±0`/`±Inf` signs, the overflow
boundary, the `±1`/`NaN`/`±Inf` special values) are pinned by the replay
suite, but its low bits can differ between hosts.

`panic!` and the `!` accessors (`xs[i]!`, `get!`, `Array.set!`, …) are
supported as Lean runs them: print Lean's message (the same text, read from
the library for the accessors) and go on with `default` or the accessor's
own value (§3.4). A panic is an effect: the IR passes never drop one or move
it into a branch or past another. (Lean's own compiler may: compiled Lean
floats `let x := panic! …` into the branch that uses it and drops an unused
one, so a panic whose value is not needed can print in the generated code
and not in compiled Lean, never the reverse.)

`@[implemented_by g]` on a user function `f`, reached by exported code (its
definition, not only a proof, uses `f`): rejected, with an error naming `f`
and `g`, before any LCNF is taken (`checkTrusted` in Leanto/Lower/Driver.lean).
Proofs are about `f`, Lean runs `g` (`#eval`, compiled code, and so every
conformance vector Lean computes) and never checks that they agree, so
there is no consistent choice: translating `f` (what the `early` LCNF has)
would make the generated code disagree with Lean's own runs, translating `g`
(what the stored LCNF has, sometimes inlined so that no call names it) with
the proofs. Replacements Lean generates itself (`T.ctorIdx` by
`T.ctorIdx._impl` for every inductive) are Lean's code and trusted.

The same walk over the kernel definitions behind each lowered user function
(and, transitively, the user declarations they use) rejects two more
things: a dependency on `sorryAx`, in a value or in a proof
(`Nat53.mk (max53 + 1) (by sorry)` would lower to a value its type rules
out), and a call of a function that a user `@[csimp]` lemma replaces when
that lemma's proof uses `sorryAx` or an axiom beyond `propext`,
`Classical.choice` and `Quot.sound` (LCNF has the replacement, so an
unproved lemma would silently change the code). A user `@[csimp]` lemma
proved with the standard axioms is trusted: it is a proof that the two
functions are equal. Kernel definitions are not recursive, so the walk is a
DAG traversal, cached per constant; library declarations are not walked
(they cannot use user ones). *Trust boundary:* library code
(`Init`, `Std`) is trusted. Its stored LCNF, `@[implemented_by]`
replacements and `@[csimp]` lemmas are taken as they are (user `@[csimp]`
lemmas, which may replace library functions too, are checked as above), and its `@[extern]`
functions map to primitives that are written to match their Lean
definitions (`String.compare`, for one, is redirected to a Lean definition,
see `Leanto.Impl`). A library replacement that disagrees with its
definition would be translated as the replacement.

The definitions in `Leanto/Impl.lean` that Lower calls instead of a library
function are inside this boundary too, so they are proved equal to the
function they replace wherever Lean 4.36's string lemmas make it reasonable:
Proofs/Impl.lean (checked by `#leanto_check_specs` with the other proofs, so
no `sorry` or non-standard axiom) states, for every argument, that each of
these is the library function, on a `String` and (with `Slice.copy`) on a
`String.Slice`: `stringCompare` (`compare`); `stringStartsWith`,
`stringEndsWith` (`startsWith`/`endsWith`/`isPrefixOf` with a `String` or
`Slice` pattern) and their `Char` forms; `stringIsNat`, `stringToNat?`,
`stringIsInt`, `stringToInt?`; `stringTake`, `stringDrop`, `stringTakeEnd`,
`stringDropEnd`; with a predicate (`…P`) and with a `Char` (`…C`):
`TakeWhile`, `DropWhile`, `TakeEndWhile`, `DropEndWhile`, `DropPrefix?`,
`DropSuffix?`, `DropPrefix`, `DropSuffix`, `StartsWith`, `EndsWith`,
`Contains`, `All`, `Split` (its `toList`); with a `String` pattern
(`…S`): `DropPrefix?`, `DropSuffix?`, `DropPrefix`, `DropSuffix`;
`stringTrimAscii`, `stringTrimAsciiStart`, `stringTrimAsciiEnd`; and, on
`String` positions (not yet `String.Slice.Pos`), `rawGet?`, `rawGetBang`,
`rawNext`, `posGet?`, `posGetBang`, `posNext?`, `posNextBang`, `pos?`,
`posBang`, `sliceFrom`, `sliceTo`. Checked only by the conformance vectors
(tests/vectors/): `stringReplaceP`/`C` (the library has no
lemmas about `replace`); the repeating `String`-pattern functions
`stringTakeWhileS`, `stringDropWhileS`, `stringTakeEndWhileS`,
`stringDropEndWhileS`, `stringAllS`; `stringSplitS` and the three
`stringSplitInclusive` forms; the `…S` prefix functions with a `Slice`
pattern; `posPrev`, `posPrev?`, `posPrevBang` (`Pos.Raw.prev` against the
byte-level `Pos.prev`), `extract`, `slice?`, `sliceBang`; and every
position function on `String.Slice.Pos` (offsets from the slice's start).

The errors come at elaboration time (`Leanto/Check.lean`): `@[leanto]` is
applied after compilation (`applicationTime := .afterCompilation`, so the
compiler's stored LCNF, which the do-block fallback needs, exists) and runs
`Lower.lowerRoots` on the tagged declaration. Each `LowerError` is logged at
the attribute with `leanto gen`'s message (`LowerError.body`; for a
dependency, `needed by` names the tagged declaration). The tag is still
added, so `leanto dump-ir` reports the same errors. Cost: an environment
extension remembers the functions already lowered in the file, and the
`@[leanto]` declarations of imported modules are skipped (checked when they
were built), so each function is lowered once per module: 0.2–0.55 s per
file on Examples/Paxos, Raft and Fixtures/Collections (1–1.5 s without). Options:
`leanto.check` (default true), `leanto.check.warn` (warnings, not errors).
The hook is installed by importing `Leanto.Check` (so by `import Leanto`);
a module importing only `Leanto.Attr`, like the corpus, gets the tag alone.
`Fixtures/Unsupported.lean` checks the diagnostics with `#guard_msgs`.
The check runs under `withoutModifyingEnv` (keeping only its cache):
`Lcnf.getDecl?` edits the `@[csimp]` table, which otherwise changed how
later declarations compile (the IR snapshot caught it).

### 3.7 Effects (M4): workflows as data

Most app behaviour is workflows that interleave logic and IO. Lean code never
performs effects. A workflow is a pure state machine (Leanto/Workflow.lean,
guide: [workflows.md](workflows.md)):

```lean
inductive Step (σ ρ α : Type) where
  | await (state : σ) (request : ρ)   -- perform request, then resume state response
  | done (result : α)

structure Workflow (Input State Request Response Result : Type) where
  start : Input → Step State Request Result
  resume : State → Response → Step State Request Result
```

The user's `start` and `resume` are ordinary `@[leanto]` functions; `Step`
is a generic union, generated into the `Lean` module like any library type
(`Leanto_Step` in TypeScript). Requests and responses are the user's own
types, one constructor per effect. The host's interpreter is a loop
(perform the request, `resume` with the response, until `done`), so stack
depth stays flat, and the state is plain data with a codec, so a host can
store it between steps (a timer that fires tomorrow). Concurrency (races
between two workflows) is outside the model; interpreters must
lock/transaction.

*Decided (2026-12-04): a state machine, not the continuation monad sketched
here before* (`loadPayment : PaymentId → (Option Payment → Step α) →
Step α`, `do` notation). Continuations are closures: they have no JSON
encoding, so the host could not store a paused workflow, record a trace or
replay one, and every target would need closures in data. The price is
that a workflow is written as `match state.waiting, response` instead of a
`do` block; proofs are about the same either way.

`Workflow.steps w input responses` is the run for a list of responses, so
specs quantify over every response sequence; `steps_invariant` and
`countP_stepsFrom_le` are the two lemmas such proofs need
(apps/refund/Proofs/Refund.lean). `Workflow.trace` writes a run as a
trace: the workflow's Lean name, the input, each step with the response the
host gave it. Vectors are arrays of traces computed by Lean; hosts record
traces in the same format (TypeScript: `<f>Recorder()`, generated in the
codec module for each `@[leanto]` definition of type `Leanto.Workflow`,
over `rt.WorkflowRecorder`).

`leanto replay <trace.json>...` (M5) imports the module holding the named
workflow, elaborates `Leanto.Workflow.replayText <name>` and evaluates it
(`Meta.evalExpr`; the interpreter runs the host project's compiled IR). It
starts the model on the recorded input, compares each step's JSON with the
recorded step (a structural JSON diff, by field name and array index), and
resumes with the recorded response: exit 0 agrees, 1 diverges (step,
response, both steps, differing paths), 2 unreadable. Reading host JSON
back needs `Leanto.DecodeJson` (Leanto/JsonDecode.lean, derivable), the
inverse of `EncodeJson` with the generated decoders' errors.

### 3.8 Assumption kits (prototype, 2026-12-04)

A proof covers a model of the environment; a kit makes that model a value
that the proofs, the explorer and the host can all be checked against
(docs/assumptions.md is the user's view). Raft has the only one.

**Pieces.**
- `Examples/RaftKit.lean` (`@[leanto]`, generated in every language):
  `Fault` (loss, duplication, reordering, misdelivery, forgery, crash,
  loseTerm, loseVote, loseLog, sendBeforeSync), `Faults` (one flag per
  fault: may the environment commit it), `Faults.spec` (the declaration:
  loss, duplication, reordering, crash), `Faults.le`, `Persistent`,
  `Node.persistent`/`Node.recover` (the host's restart from storage;
  `recover_persistent`: it is `Node.restart`), `HostEvent` (a host's trace)
  and `Audit` (the monitor).
- `Specs/Raft.lean` (namespace `Examples.RaftEnv`): the meaning of a
  `Faults`, as a relation `EnvStep f size` over the spec's own `System` plus the history the
  faults need (`previous`: each node's persistent state before its latest
  step; `delivered`: transmission ids, i.e. positions in `System.sent`).
  Duplication, FIFO order and loss are conditions on which positions may
  be delivered; misdelivery and forgery add delivery to another node or of
  any packet; `Restorable` says what a restart may come back with.
- `Proofs/RaftKit.lean`: `reachable_of_env` (under any `f` with
  `f.le Faults.spec`, every reachable world's system is `Spec.Reachable`),
  hence `electionSafety_under`; and `env_of_reachable` (every spec-reachable
  system is reached under `Faults.spec`). Together: the declaration is
  exactly the spec's model, and the proof covers every stronger one.
- `Examples/Explore/RaftKit.lean` and the `leanto-kit` executable
  (`Kit.lean`): the explorer model with the environment as a parameter. The
  network is a set when duplication and reordering are both allowed (the
  spec's), a multiset when only reordering is, per-link FIFO queues
  otherwise; misdelivery adds a delivery to every other node; restarts
  come back exact, with term 0, no vote, an empty log, or as before the
  last step, per allowed fault (the worst case of each). `report` runs the
  safety properties under the declared set, stronger sets and each single
  weakening, one combined search first (any property failing), then one
  per property for its shortest run. tests/explore/kit.sh snapshots it.
- `tests/ts/raftkit/`: a TypeScript host (seeded fault-injecting network,
  storage, crashes, optional bugs), the harness feeding its events to the
  generated `Audit.step`, a CLI (`run.ts`); tests/ts/raftkit.test.ts and
  Lean vectors (tests/vectors/RaftKit.lean: traces built by a scripted
  Lean host, one per fault, audited by Lean under four declarations).

**The monitor.** It classifies each host event into the faults it commits
(a delivery of an id already delivered is duplication; of an id below the
highest delivered on its link, reordering; to a node other than `dst`,
misdelivery; of a packet different from the transmission's, or a send of a
packet no step returned, forgery; a send while storage differs from the
node's state, sendBeforeSync; a restart, crash plus the lost fields;
undelivered ids at `quiesced`, loss), counts them all, and keeps the first
one the declaration forbids. A restart with two explanations (fields lost,
or a stale store) is accepted when either is declared, as `Restorable`
says. It also tracks the run's election and committed-log ghosts, so a
report shows the broken assumption before the safety violation it causes.

**What worked.** Writing the monitor in Lean and generating it: the
harness and Lean agree by construction, and Lean's vectors pin it. Proving
the declaration against the spec was cheap (the relation reuses
`System.apply`/`update`, so both directions are a case split). The
explorer found a shortest counterexample for every weakening it models
(5 to 13 steps), and the TS harness caught each of six host bugs with the
right assumption; the log-dropping store breaks state machine safety in a
1,466-event run, 1,100 events after the monitor flagged it. Dogfooding the
monitor through all six backends found four backend bugs (findings.md).

**What did not, or not yet.**
- Weakenings that only matter with client traffic are expensive: losing
  the log needs 2 requests and 1 restart, 950k states to the 13-step run,
  and proving the other properties hold at those bounds runs out of time.
  The report caps each search (`--max-states`, default 500k) and says
  "holds (bound)"; misdelivery's network is too large to finish even at 1
  restart.
- Loss cannot break a safety property on its own (a run with a packet
  never delivered is a prefix of runs with it delivered later), so the
  kit's "loss" only matters for FIFO links. The monitor can only see loss
  when the host declares the network drained (`quiesced`).
- Fault classification is per event and sometimes ambiguous (above); the
  monitor follows the relation, but its messages pick one explanation.
- The kit's vocabulary is Raft's: `Persistent` and the restart faults name
  Raft's fields. A generic kit would take the persistent projection and
  the packet type as parameters.

**Spec text.** `electionSafety_under` and `env_of_reachable` are theorems
about definitions outside the reviewed statement unless the relation is in
`Specs/`. Adopted (2026-12-05): `Specs/Raft.lean` now holds `World`,
`EnvStep` and `EnvReachable` (moved from `Examples/RaftEnv.lean`, which
imported the spec, so the spec could not import it; names unchanged) and

```lean
def electionSafetyUnderKit : Prop :=
  ∀ f : Examples.RaftKit.Faults, f.le Examples.RaftKit.Faults.spec = true →
    ∀ size w, Examples.RaftEnv.EnvReachable f size w →
      ∀ t i j, (t, i) ∈ w.sys.elected → (t, j) ∈ w.sys.elected → i = j
```

proved in `Proofs/RaftKit.lean`. Still proposed, on hold until the kit
design settles:

```lean
/-- The kit declares exactly the spec's environment. -/
def kitIsSpec : Prop :=
  ∀ size s, Reachable size s ↔
    ∃ w, Examples.RaftEnv.EnvReachable Examples.RaftKit.Faults.spec size w ∧ w.sys = s
```

(`kitIsSpec` is `env_of_reachable` plus `reachable_of_env` at
`Faults.spec`.)

**For the explore API.** `Examples/Explore/RaftKit.lean` and `Kit.lean`
are separate from `Explore.lean` because the explorer is being made
attribute-registered. What should move onto it: the kit model as a model
family parameterised by a `Faults` (the registry would need a way to pass
`--allow`/`--forbid`), the report as a query over a family (`report`:
every variant × every property, combined search then per property), and
`Property` metadata saying which ones `Proofs/` proves. The fault
vocabulary itself could become a library type once a second kit exists.

## 4. Repository layout (this repo)

```
lakefile.toml, lean-toolchain     the package hosts require: the Leanto library
                                  and the leanto command, Lean v4.36.0
dev/lakefile.toml                 leanto's development package (requires
                                  leanto by path): Examples, Fixtures, Specs,
                                  Proposals, Proofs, Corpus, leanto-explore
                                  and leanto-kit, sources at the repo root
                                  (srcDir = "..")
Leanto.lean, Leanto/              the library
  Host.lean                       the pinned Lean version (checked when
                                  leanto is compiled and against a host's
                                  lean-toolchain), finding a host project's
                                  build output (--root, lake-manifest.json)
  Attr.lean                       @[leanto] / @[leanto private] attribute + exportedDecls
  IR.lean                         Core IR, JSON, name disambiguation for
                                  renaming backends
  IR/Simplify.lean                temp inlining, dead lets, boolean shapes
  Lower.lean, Lower/              public Meta/Expr → Core IR: collects dependencies,
                                  checks the subset, located errors
                                  (Lower/{Prims,Basic,Do,Expr,Driver,Inline}.lean)
  Backend/Common.lean             names and codec helpers every backend
                                  imports (no backend imports another)
  Backend/TS.lean                 Core IR → TypeScript
  Backend/Ruby.lean               Core IR → Ruby (mirrors TS.lean)
  Backend/Python.lean             Core IR → typed Python 3.12 (a package)
  Backend/Java.lean               Core IR → Java 21 (mirrors TS.lean)
  Backend/Go.lean                 Core IR → Go (type-directed; gofmt's spacing)
  Backend/Rust.lean               Core IR → a Cargo crate; ownership analysis
  Json.lean, JsonDecode.lean      the JSON encoding in Lean (§3.5): EncodeJson,
                                  DecodeJson (both derivable)
  Workflow.lean                   Step, Workflow, traces, replay (§3.7)
  Explore/Core.lean               the bounded exhaustive explorer (§5),
                                  namespace Leanto.Explore
  Explore/Spec.lean               the user's model: Spec, Check, ModelEntry
  Explore/Attr.lean               @[leanto_explore], leanto_explore_models%
  Explore/Cli.lean                the explorer's command line (leanto
                                  explore, and compiled explorers)
Main.lean, Leanto/Cli.lean        `leanto` CLI: list, dump-ir, gen,
                                  check, summary, replay, eval, init (Cli.lean;
                                  Leanto/Lang/ one record per language,
                                  Leanto/Exe/ the one-language executables)
Examples/                         showcase programs: Cart, FeatureFlags, Money,
                                  ORSet, Paxos, Raft, Semver, Validators;
                                  RaftKit: Raft's assumption kit (§3.8)
  Explore/                        explorer models (@[leanto_explore]): Paxos,
                                  PaxosMutant, Raft; RaftKit (Raft under a
                                  fault set, run by leanto-kit)
Kit.lean                          `leanto-kit`: the kit report and queries (§3.8)
Fixtures.lean, Fixtures/          test inputs (Lean lib Fixtures): Spike, Lib,
                                  Classes, Numbers, Collections, Regress
                                  (corpus regressions), Semantics (§3.4 edge
                                  cases and special code shapes), Unsupported
                                  (expected errors). The root `Fixtures`
                                  imports Examples and every fixture except
                                  Unsupported: it is the one generation root
Specs/, Proofs/                   specs (human-owned) and proofs for Paxos and
                                  Raft; Proofs/Axioms.lean checks the axioms
proposals/                        proposed specs not yet moved into Specs/
                                  (proved in Proofs/, checked the same way)
runtime/{ts,rb,py,java,go,rs}/    runtimes (embedded in the binary), with
                                  unpublished package manifests; runtime/ts
                                  builds as the npm package @leanto/runtime
                                  (pack.sh, tsconfig.json)
tests/errors                      snapshots: located errors of
                                  Fixtures.Unsupported and the refused codecs
tests/ir/Fixtures.json            Core IR of Fixtures (bin/gen; not committed)
tests/vectors/*.lean → *.json     conformance vectors computed by Lean (Paxos,
                                  Raft runs; Semantics), shared by every
                                  language's tests; generated by bin/gen,
                                  checksums committed in SHA256SUMS
tests/<lang>/gen                  `leanto gen Fixtures --to <lang>` (bin/gen;
                                  not committed: bin/gen-diff <rev> shows how
                                  it changed), and the language's tests next
                                  to it:
  tests/ts/*.test.ts              node:test; tests/ts/raftkit/ is the Raft
                                  kit's host and conformance harness (§3.8)
  tests/rb/*_test.rb              Minitest
  tests/py/*_test.py              pytest (pyright strict)
  tests/java/*Test.java           JUnit 5 (Json.java reads vectors)
  tests/go/*_test.go              go test, module leanto.test (replace → ./gen)
  tests/rs/tests/*.rs             cargo test; tests/rs is a workspace holding
                                  the generated crate `fixtures` (serde_json
                                  only in the tests, for the vectors)
tests/lean                        #guard tests of DecodeJson and Workflow replay
tests/explore                     run.sh (explorer verdicts) and its snapshot;
                                  kit.sh (leanto-kit) and its snapshot
tests/npm                         run.sh: the TS runtime packed (npm pack),
                                  installed by a host app that imports two
                                  trees generated with --ts-runtime package;
                                  tsc strict ("types": []), node against
                                  Lean's results (Cases.lean)
tests/runtimes                    run.sh: the Go, Rust, Python, Ruby and Java
                                  runtimes installed with each language's tool
                                  from a local repository at GitHub's layout
                                  and tags, offline; two trees generated with
                                  --runtime package on each, against Lean's
                                  results (Cases.lean)
tests/host                        a host Lean project requiring leanto by
                                  path: run.sh builds it, generates TS and
                                  Ruby (tests/host/gen), runs them,
                                  and runs the binary outside Lake; its
                                  model Shop/Stock.lean and compiled
                                  explorer are run by tests/explore/run.sh
corpus/, bin/corpus               VERINA corpus (vendored, Apache-2.0, Lean lib
                                  `Corpus`) and the measurement: results.json,
                                  REPORT.md (corpus/README.md)
demo/                             the demo site (demo/build, published by
                                  .github/workflows/pages.yml): one page per
                                  example running tests/ts/gen/Examples/*.ts
apps/billing, apps/refund         host-style projects (requiring leanto by path)
                                  with run.sh, run by bin/test: billing (TS and
                                  Ruby hosts) and a refund workflow (TS, Ruby,
                                  Python hosts; leanto replay of their traces)
docker/Dockerfile, bin/dev        dev environment (elan, Node 24, tsc, Ruby 3.4,
                                  Temurin JDK 25, JUnit 5 console launcher,
                                  Go 1.27.4 + staticcheck 2026.2.2,
                                  CPython 3.12.16 + pytest + pyright,
                                  Rust 1.99 + clippy)
bin/test [--update]               build, snapshots, explorer checks, every
                                  language's checker and tests, tests/host
bin/test --perf                   the scaling benchmarks (tests/perf/,
                                  docs/costs.md)
bin/fuzz [--seed N] [--time S]    differential fuzzing: random inputs Lean
                                  evaluates (tests/fuzz/Gen.lean), run in every
                                  language and diffed (tests/fuzz/README.md)
bin/release [--native]            dist/leanto-<version>-<os>-<arch>.tar.gz and
                                  (not --native) dist/leanto-runtime-<version>.tgz
docs/design.md, docs/findings.md  this file; the dated findings log
docs/costs.md                     what every primitive costs, per language
```

## 5. Development workflow

- Everything runs through Docker; nothing is installed on the host:
  `bin/dev lake build` (leanto), `bin/dev --dev lake build` (the dev
  package), `bin/dev --dev lake exe leanto list Examples.Cart`.
  The toolchain is cached in the `leanto-elan-toolchains` volume.
- `bin/test` runs every check; `bin/test --update` rewrites the snapshots
  (review the diff, it is the change in generated code).
- `bin/dev` runs as the host user. Test runners live in the dev image
  (Node + tsc, Ruby 3.4 + Minitest, CPython 3.12.16 + pytest + pyright, Go,
  JDK 25 + JUnit, Rust 1.99 + clippy, all pinned); nothing is installed on the host.
- `leanto gen <Module> --to go --out <dir> [--module <path>]` writes a Go
  module (`go.mod` saying `go 1.23`, default path `leanto.gen`): one package
  per Lean module (`examples/paxos`), runtime package `rt`. bin/test runs
  `gofmt -l`, `go vet`, `staticcheck -checks all`, `go build` on it, then
  `go test` in tests/go. The image compiles the standard library into its
  GOCACHE, so a fresh container does not rebuild it (`GOPROXY=off`,
  `GOTOOLCHAIN=local`: nothing is downloaded at test time).
- Java: Temurin JDK 25 and the JUnit 5 console launcher are in the dev
  image (pinned, checksummed). bin/test runs `javac --release 21 -Xlint:all
  -Werror` (generated code targets Java 21, the oldest LTS with record
  patterns) over the generated code and the tests, then JUnit. Each `gen`
  root writes only the library code it reaches, so a second root would
  need its own output tree and compilation, never the same directory; that
  is why every test input hangs off the one root `Fixtures`.
- Python: `leanto gen <Module> --to py --out <dir>` writes a package; import
  it as e.g. `gen.examples.billing`, `gen.fixtures.spike`.
- Rust: `leanto gen <Module> --to rs --out <dir>` writes a Cargo crate
  (`Cargo.toml`, `src/lib.rs` with one module per Lean module and one, `lean`,
for Lean's library, `src/rt.rs`).
  Rust builds go to `.lake/rs-target`; the crates.io registry is cached in the
  `leanto-cargo-registry` volume, and `tests/rs/Cargo.lock` pins the
  dependencies.
- `leanto gen <Module> --to ts|rb|py|java|go|rs --out <dir>`. A new backend ports every
  `tests/ts/*.test.ts` with the same expected values and replays the shared
  vectors in `tests/vectors/`; `bin/test` runs all of them.
- **Exploring models** (`leanto explore`; library `Leanto/Explore/`,
  leanto's own models `Examples/Explore/`, not imported by `Examples`): a
  bounded exhaustive explorer, Alloy's small-scope idea for Lean state
  machines. It enumerates every reachable state of a model (BFS, compiled,
  64-bit fingerprints as in TLC, or `--exact`) and answers with the
  SHORTEST run. It finds bugs and distinguishing scenarios; it never proves
  anything. A model is a `Leanto.Explore.Spec S E` (initial states, enabled
  actions, step, properties: `.invariant`, `.transition`, `.reachable`;
  printers default to `Repr`; optional `canon` for symmetry) tagged
  `@[leanto_explore]`, or a function to one from a configuration structure
  whose `Nat` fields (with defaults) become command-line bounds
  (docs/guide.md, "Exploring your own state machines"). The attribute
  defines `<decl>.exploreEntry`, the model with its types erased;
  `leanto explore <Module>` imports the module and runs the entries in
  Lean's interpreter, and `leanto_explore_models%` lists them for a
  compiled explorer (`Leanto.Explore.Cli.main`), which `leanto-explore` is
  for leanto's own models.
  ```
  bin/dev --dev lake exe leanto-explore list                       # models, properties
  bin/dev --dev lake exe leanto-explore paxos --nodes 2            # check every property
  bin/dev --dev lake exe leanto-explore paxos --nodes 2 violates agreement
  bin/dev --dev lake exe leanto-explore paxos witness someDecided
  bin/dev --dev lake exe leanto-explore paxos differ agreement stableAgreement
  bin/dev --dev lake exe leanto-explore paxos-own-value --nodes 2 violates agreement
  bin/dev --dev lake exe leanto-explore paxos --nodes 2 scenario "n0 proposes v0" "deliver n0→n1 prepare 1.0"
  bin/dev --dev lake exe leanto-explore raft --requests 1 --heartbeats 1 violates stateMachineSafety
  bin/dev --dev lake exe leanto explore Examples.Explore.Paxos paxos --nodes 2   # the same, interpreted
  ```
  Bounds: `--nodes --proposers --timeouts` (Paxos), `--nodes --timeouts
  --heartbeats --requests --restarts` (Raft); search limits `--depth`,
  `--max-states`, `--timeout`; `--no-symmetry` ignores `canon`; `--json`
  for tools. `check` (the default query) exits 1 when an invariant is
  violated or a reachable property is not reached. The last line says
  whether every reachable state was explored or a limit cut the search;
  time and states/s go to stderr. Models are built on the protocol's own
  `step`. Speed (compiled): 100-170k states/s for Paxos and ~35k for
  Raft, at ~200 bytes per state; 3 GB holds about 10M Paxos states;
  interpreted (`leanto explore`), about 30 times slower.
  Reach: Paxos 2 nodes × 2 proposers: 49,696 states, complete in 0.6 s.
  3 nodes × 1 proposer × 1 timeout: 11.3M states, complete. 3 × 2, no
  timeouts: depth 18 (8.7M states, 86 s) is the practical limit. Raft 3
  nodes: 3 timeouts complete (206k), or 2 timeouts + 1 heartbeat + 1
  request complete (75k); 3 + 1 + 1 doesn't finish in 5 minutes.
- **Using leanto from another repo** (README "Using leanto in your
  project"): the host's Lean project requires leanto with Lake (`git` +
  `rev`), pins `leanprover/lean4:v4.36.0`, imports `Leanto`, and runs `lake
  exe leanto gen <Root> --to <lang> --out <dir>` from its directory. What
  Lake builds for a dependent: `lake build` builds only the host's default
  targets and the modules they import (leanto's `Leanto` library), and
  `lake exe leanto` builds `Main` and the library, about a minute cold.
  The root package declares nothing else: leanto's examples, fixtures,
  specs, proofs, corpus and explorer are the separate package `dev/`, so
  no module of leanto's can take a host's name (`Specs.*`, `Examples.*`). The
  runtime is written next to the generated code (no package) by default.
  TypeScript can import it as the npm package `@leanto/runtime` instead
  (`gen --to ts --ts-runtime package`, Leanto/Backend/TSPackage.lean, a
  pass over the printed files): the package's name is one constant
  (`Host.tsRuntimePackage`), its version is always leanto's (`Host.version`,
  checked against runtime.ts's `VERSION` and package.json when leanto is
  compiled), and generated code calls `rt.requireVersion("<version>")`,
  whose parameter type is the installed runtime's version, so a mismatch
  fails `tsc` and throws at load. `runtime/ts/pack.sh` builds it (tsc to
  ES2022 + .d.ts with `"types": []`, `npm pack`, reproducible); bin/release
  packs it and the release workflow publishes it on a tag, by npm Trusted
  Publishing (npm mints a short-lived token from the job's GitHub OIDC
  token; no long-lived `NPM_TOKEN` secret is stored). Every other language
  has the same option, `gen
  --runtime package` (Leanto/Backend/Runtime.lean): the runtime is
  installed straight from the repository at the release tag (a Go module
  in runtime/go with its own tag `runtime/go/v<version>`, a Cargo git
  dependency on the crate `leanto-rt`, pip's `git+…#subdirectory=runtime/py`,
  Bundler's `git:`/`glob:`, JitPack building runtime/java), and generated
  code names a constant only that version's runtime has (Go, Rust, Java) or
  calls a version check typed with the version literal (Python) or checked
  at load (Ruby). Every runtime's version is checked against `Host.version`
  when leanto builds. tests/host, tests/npm and tests/runtimes cover this
  in bin/test.
- **Lean version**: leanto supports exactly the Lean it pins (LCNF APIs
  change between releases). `Leanto/Host.lean` fails the build of a host
  using another Lean with a message naming the version to pin, and the
  binary refuses a project whose `lean-toolchain` names another version.
  Bumping Lean bumps `Leanto.Host.leanVersion` with `lean-toolchain`.
  Policy (CONTRIBUTING.md, "Lean versions"): one Lean version per leanto
  release, following new stable Lean within about four weeks; the weekly
  `lean-latest` workflow builds leanto against the newest stable Lean in a
  throwaway checkout (patching `leanVersion` there) so breakage is known
  early. It is informational, not a required check.
- **The standalone binary** (`bin/release`): `.lake/build/bin/leanto`,
  stripped, statically linked except libc (~180 MB, 53 MB as .tar.gz), with
  the runtimes embedded. It needs the Lean toolchain installed (Init, Std
  and Lean's .olean files: bundling them would add about 2 GB, and the
  host needs the toolchain anyway to build its .olean files) and the host
  project built. The root is the current directory or `--root <dir>`; its
  search path is `<root>/.lake/build/lib/lean` plus that of every package in
  `<root>/lake-manifest.json` (a `path` package at its `dir`, a `git` one
  under `packagesDir`), and the sysroot is `LEAN_SYSROOT` or `lean
  --print-prefix` run in the root (so elan honours its lean-toolchain). The
  host's `Leanto` .olean files must come from the same leanto version as the
  binary (the `@[leanto]` attribute's state is read from them). Built in the
  dev container it is `linux-<arch>`; `--native` builds with the machine's
  own elan (macOS). `leanto --version` prints leanto's and Lean's versions;
  `bin/release` checks the former against lakefile.toml. Releases: pushing a
  tag `v<version>` runs `.github/workflows/release.yml`, which builds the
  binary for linux-x64 and linux-arm64 (dev image) and darwin-arm64
  (`--native`), each smoke-tested against tests/host, and publishes them with
  SHA-256 sums and the CHANGELOG.md section; the tag must match
  lakefile.toml's version. Versions are 0.x: generated code may change
  between minor versions (CHANGELOG.md, "Versioning").
- Keep commits small and buildable. `lake build` must pass on every commit.
- Lean compiler internals (LCNF APIs) change between releases. Pin the
  toolchain; when bumping it, re-run snapshots and fix breakage in one commit.

## 6. Milestones

Status as of 2026-12-09 (each row's date is when that item was done). The
milestones were planned for TS, Ruby and Python;
Java, Go and Rust were added on the way and are at the same level as the
first three.

| Milestone | Status |
|---|---|
| M0 frontend + Core IR | **done** (2026-11-27) |
| M1 types + JSON codecs | **done** in all six languages (codecs checked against Lean's `Leanto.EncodeJson`, §3.5) |
| M2 pure functions + conformance | **mostly done**: pure functions, runtimes for §3.4, Lean-computed vectors (Paxos, Raft, Semantics) replayed in all six languages, differential corpus (VERINA). **Not done**: `leanto vectors` (vectors from random inputs per exported function) |
| M3 `Except`/`Id` do-blocks | **done, first cut**: `let mut`, `for`, early `return`, `Except` lowered to loops/results (findings.md, "Do-blocks") |
| M4 `Step` workflows | **done** (2026-12-04): `Leanto.Step`/`Workflow` as a state machine (§3.7), apps/refund run end to end by TS, Ruby and Python hosts, trace vectors computed by Lean |
| M5 the agent loop | **mostly done**: elaboration-time `@[leanto]` checks, Specs↔Proofs pairing (`leanto check`, also run by `lake build` in Proofs/Axioms.lean), PR summaries (`leanto summary`) done (2026-11-29); `leanto replay`, generated TS trace recorders, the `CLAUDE.md` snippet (docs/agents.md) done (2026-12-04); **not done**: adapters, schema check against `db/schema.rb`, the typed/tested/proven tiers beyond "proved / tested only" |
| (new) explorer | **done**: `leanto explore` on a user's own `@[leanto_explore]` models (2026-12-04), Paxos and Raft models, mutants, a host project's model in tests/host |
| (new) assumption kits | **prototype** (2026-12-04): Raft only (§3.8) |

### M0: frontend spike + Core IR (done 2026-11-27)
Done when `leanto dump-ir Examples.Billing` prints stable JSON IR for every
`@[leanto]` decl in `Examples/Billing.lean`, checked by snapshot tests.

Status: done for `Examples/Billing.lean` and `Examples/Spike.lean` (now
`Fixtures/Spike.lean`), and
further than planned: a TypeScript backend (`leanto gen <Module> --to ts
--out <dir>`) whose output passes `tsc` with the strictest settings and
node:test behaviour tests. Supported today: structures (generic too),
enums, tagged unions, `Nat`/`String`/`Bool`/`List`/`Array`/`Prod`, `match`,
`if`, join points (variables assigned in each branch, then fall-through),
closures, self tail calls (loops), calls between user functions, proofs and
`Prop` arguments erased. Gaps found on the way are in findings.md ("After M0").

Tasks:
1. **Spike: obtain LCNF for a tagged decl.** Find the v4.36.0 API for getting a
   base-phase LCNF `Decl` for a definition, including ones from imported
   modules. Look in `src/Lean/Compiler/LCNF/` (e.g. `toDecl`, the base/mono
   decl environment extensions, `CompilerM`, `PassManager`). Stored LCNF may
   only exist for some decls; if so, run `toDecl` plus the needed early passes
   on demand inside `CoreM` (`Lean.Core.CoreM.toIO`). Write findings into this
   file (findings.md) before building on them.
2. Define `Leanto.IR` (types, decls, exprs, stmts) with `ToJson`.
3. Lower types: structures, enum-like inductives, tagged unions, the base types
   in §3.3. Use the kernel `InductiveVal`/`ConstructorVal` for type decls.
4. Lower functions for a tiny subset: params, `let`, `cases` → `match_`,
   literals, calls, field projection, `Nat` arithmetic → runtime prims.
5. Located errors for anything outside the subset (decl name + source range).
6. `leanto dump-ir <Module>` CLI command; snapshot tests under `tests/ir/`
   (compare output to committed `.json`; a `--update` flag rewrites them).

### M1: types + JSON codecs in TS, Ruby, Python
Lean-generated sample values round-trip through all three codecs. Type checkers
(`tsc --noEmit`, `pyright`) are clean on generated output.

### M2: pure functions + conformance
`leanto vectors` evaluates exported functions in Lean on random inputs (Plausible
or a hand-written generator) and writes JSON; vitest/pytest/Minitest runners
replay them. Runtime primitives from §3.4 implemented and covered, including
negative division and nested options.

### M3: `Except` and `Id` do-blocks
`let mut`, `for`, `while`, `break`, `continue`, early `return` lowered to loops.
No recursion-limit failures on long lists.

### M4: `Step` workflows
A refund workflow example runs end to end in all three languages with sample
interpreters; trace-based vectors (given these responses, expect these requests).

Status (2026-12-04): done, apps/refund. The workflow loads a payment, calls
a payment provider over HTTP with retries and backoff (a timer), records
the refund and emails the customer. Hosts: TypeScript (real HTTP to a local
server in its test, the generated recorder), Ruby (durable jobs, state
stored as JSON between timer firings), Python (a loop). Proved for every
response sequence: provider calls are idempotent (same key, payment and
amount) and at most 3. Vectors: 51 traces (11 scenarios, 40 seeded random
runs) replayed by the generated TS, Ruby and Python, which also check that
the TS recorder writes Lean's trace text exactly. Java, Go and Rust
generate too and pass the same checks (2026-12-09: apps/refund/check/java,
go, rs): each feeds Lean's responses to the generated `start`/`resume` and
writes the trace, which must equal Lean's trace text byte for byte. Only
TypeScript generates a trace recorder; the others record with their
generated codecs (docs/workflows.md). The two backend bugs recorded on
2026-12-04 (findings.md) no longer reproduce on Refund: Java's nested
`Response.Payment` clash is fixed (qualified names, 2026-12-06). For Rust,
the generated Refund `resume` passes `cargo clippy -D warnings`; the exact
2026-12-04 shape (a per-state single-arm `match` with an empty catch-all)
was not reproduced on 2026-12-09, so its fix is not confirmed.

### M5: the agent loop
`Specs/` ↔ `Proofs/` check, `#print axioms` check, generated adapters + schema
check against `db/schema.rb`, `leanto replay <incident.json>`, PR spec summary,
a `CLAUDE.md` snippet for host repos.

Status (2026-12-04): `leanto replay` and the TS trace recorders (§3.7), and
the `CLAUDE.md` snippet for host repos ([agents.md](agents.md)). Adapters and
the schema check are not done.

Status (2026-11-29), `Leanto/Specs.lean`, `Leanto/Summary.lean`:
- A spec is a `def` of type `Prop` with a `Spec` namespace component, in a
  spec module; its proof is any theorem whose type is exactly that constant.
  `Prop`-valued functions (`Equiv a b`) are helpers, not specs.
- `leanto check <Module|Dir>...` (`leanto check Specs Proofs`; a directory
  means every module in it) lists each spec as proved, `sorry`, non-standard
  axioms or missing, plus any theorem of the given modules that uses
  `sorryAx` or a non-standard axiom; exit 1 on any problem. A spec checked
  only by tests (the "tested" tier) is marked `@[leanto_unproved]`
  (`Specs.Semver.parsePrint`): listed, not a failure. bin/test runs it.
- `#leanto_check_specs Specs Proofs` runs the same check in
  `Proofs/Axioms.lean`, replacing its hand-maintained
  `#assert_standard_axioms` list. Both stay: the command keeps `lake build`
  failing on a `sorry` (no extra step to forget), the CLI gives the
  per-spec listing and the summary. Proof files must still be imported in
  Proofs/Axioms.lean; `leanto check Specs Proofs` does not depend on that.
- `proposals/` (2026-12-04): specs an agent proposes, since `Specs/` is
  human-owned. Same `Spec` namespace conventions; Proofs/Axioms.lean runs
  `#leanto_check_specs proposals Proofs` and bin/test runs `leanto check
  Specs proposals Proofs`. Adopting one means moving its text into `Specs/`.
- `leanto summary <Module|Dir>...`: Markdown for a PR description. Per spec
  module, its heading and the sentences of its module doc that state
  assumptions (a heuristic: paragraphs, list items or sentences mentioning
  "assumption"); per spec, status, proof name, docstring, the statement
  pretty-printed inside its namespace, and non-standard axioms (the
  standard ones are listed once at the top).

## 7. Decisions log
- Name: **leanto** (Lean *to* X). Packages planned: `leanto`, `leanto-ts`,
  `leanto-rb`, `leanto-py`. Lean FRO's trademark policy allows "Lean" in
  package names for compatible tools; don't imply official status or adapt the
  Lean logo.
- Six backends share one Core IR (2026-11-28: TS, Ruby, Python, Java, Go,
  Rust); a backend that renames identifiers calls `IR.disambiguate` and
  `FnDecl.uniqueLocals` (findings.md, "Corpus bugs fixed").
- First backends: TypeScript, Ruby, Python, sharing one Core IR. **TypeScript
  goes first, end to end** (2026-11-27); the Core IR still respects Python's
  constraints (statement-only `match`, single-expression lambdas) so the
  other two can follow without IR changes.
- Input is LCNF base phase, produced on demand by leanto (`toDecl` without
  `@[csimp]`, then early base passes with no inlining of definitions), not
  the stored `baseExt` decls (M0 spike, 2026-11-27; findings.md).
- Backends written in Lean; Core IR has a JSON form for debugging.
- Big integers everywhere; JSON encodes them as strings.
- Runtime packages (2026-12-04): a runtime's package version is leanto's
  own version, exactly, and generated code checks it (TypeScript:
  `rt.requireVersion`, a type error and a load-time error). The runtime's
  helpers are internal to leanto and change with any version, so no range
  of versions is promised. Copying the runtime next to the code stays the
  default in every language: it needs no registry and cannot drift; the
  package is for apps with several generated trees. First for TypeScript
  (`@leanto/runtime`); the plan for the others is in findings.md.
- Dev toolchain runs in Docker.
- License: MIT (2026-11-28). The vendored corpus keeps its own Apache-2.0
  license (corpus/README.md).
- Layout (2026-11-28): `Examples/` holds only showcase programs; every test
  input is in `Fixtures/`, generated from one root into `tests/<lang>/gen`;
  the explorer is part of the library and the `leanto` CLI.
- Explorer for users' models (2026-12-04): a model is a value
  (`Leanto.Explore.Spec`) tagged `@[leanto_explore]`, not a type class:
  one state type can have several models (a protocol and its mutants),
  and bounds are an ordinary configuration structure. `leanto explore`
  interprets the user's module rather than requiring a compiled
  executable, so it works with nothing but `lake build`; a compiled
  explorer is one `main` away for big models (findings.md, 2026-12-04).
- Workflows (2026-12-04): a pure state machine (`Step.await state request`
  / `Step.done`), not a continuation monad: the state is data the host can
  store, record and replay (§3.7). `leanto replay` evaluates the user's
  workflow in Lean through `Meta.evalExpr`, not through generated code: it
  checks production against the model, not one translation against another.
- Positioning (2026-11-27): build our own compiler. Its edge over leanfran is
  native host values (no per-call conversion, no emulated Lean heap), stable
  diffs, typed output and located diagnostics; readability is a side effect,
  not the pitch. Plus Ruby and the spec/proof workflow (see §1, "Positioning").
