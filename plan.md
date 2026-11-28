# leanto: plan and architecture

This is the working plan for leanto. It is written so an agent picking up the
project can start without the conversation that produced it. Read it fully
before changing anything; update it when a decision changes.

## 1. What leanto is

A code generator for the Lean programming language. Developers (mostly AI
agents) write an application's logic in Lean 4, state and prove properties
about it, and leanto generates **readable TypeScript, Ruby and Python** that
behaves exactly like the Lean code. The host app (Rails, a TS frontend, a
Python service) becomes a thin imperative shell around the generated code.

The name: it's a shed propped against your app, and it's Lean *to* TS, Lean
*to* Ruby, Lean *to* Python.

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
   leanto starts from LCNF base phase and emits code over **native host
   values**. Concretely:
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
   │   2. obtain LCNF for each (typed, after match/recursion compilation)
   │   3. check the export subset; reject with located errors
   │   4. lower LCNF → Core IR
   ▼
Core IR (language-neutral, typed, statement-oriented)
   │   - serialisable to JSON (`leanto dump-ir`) for debugging and snapshots
   │
   ├── TS backend      → printer + runtime.ts + JSON codec
   ├── Ruby backend    → printer + runtime.rb + JSON codec
   └── Python backend  → printer + runtime.py + JSON codec
   │
Conformance vectors (JSON, produced by evaluating the real Lean code)
   └── replayed by vitest / Minitest / pytest against each backend
```

All backends are written **in Lean** so there is one toolchain.

### 3.1 Why LCNF, not Expr or IR
- Raw `Expr` encodes `match` and recursion as auxiliary matchers and
  `brecOn`/`WellFounded` terms, which are painful to recover.
- Lean's `IR` (λRC) is untyped and full of RC/boxing instructions.
- LCNF (the new compiler's intermediate form) has already compiled `match`
  into `cases`, and still carries types. It is the right input.
- **Decided by the M0 spike (§8): we do not read the LCNF that Lean stores.**
  `baseExt` is saved after `implemented_by` replacement and `specialize`, so
  it contains `List.foldl._at_…spec_0`, `Array.foldlMUnsafe`, `USize`. leanto
  runs `toDecl` itself, with `@[csimp]` switched off, followed by the first
  base passes (`pullInstances`, `cse`, `simp {inlineDefs := false}`,
  `findJoinPoints`, `pullFunDecls`, `reduceJpArity`): `Leanto/Lcnf.lean`,
  `leanto dump-lcnf`. The result keeps `List.foldl f 0 items` with `f` a local
  lambda, calls user functions by name, and resolves `+` to `Nat.add`.

### 3.2 Core IR (sketch; refine in M0)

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
- Lowering from LCNF (shapes in §8): `x # i` → `field` (name from the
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
| `UInt64` etc. | `bigint` + masking | `int` + masking | `Integer` + masking | `long` + masking (`UInt64`: bit pattern, unsigned ops) | `uint8`…`uint64` (native wrap; shifts `% N`; `rt.UDiv`/`UMod` for ÷0) | `u64` etc., `wrapping_*`, shifts modulo width |
| `Bool` / `String` | `boolean` / `string` | `bool` / `str` | `true/false` / `String` | `boolean` / `String` (length in code points) | `bool` / `string` (`rt.StrLength` counts runes) | `bool` / `String` |
| `Option α` | `α \| null` (boxed if nested) | `α \| None` (nested rejected, as in TS) | `nil` (boxed if nested) | `Optional<A>` (nests without boxing) | `rt.Option[T]` (a struct: nesting never collapses) | `Option<A>` (nesting is fine) |
| `Prod α β` | `readonly [A, B]` | `tuple[A, B]` | 2-element `Array` | `leanto.rt.Pair<A, B>` | `rt.Pair[A, B]` | `(A, B)` |
| `Except ε α` | `rt.Result` | `rt.Except[E, A]` = `rt.Ok \| rt.Err` dataclasses | `Rt::Ok \| Rt::Err` | `leanto.rt.Result<E, A>` (sealed: `Ok`/`Err`) | `rt.Except[E, A]` | `Result<A, E>` |
| `List` / `Array` | `readonly T[]` | `tuple[T, ...]` | frozen `Array` | immutable `java.util.List` | `[]T`, never written through (`rt.Push` clips first) | `rt::List<T>` (`Arc<VecDeque>`, copy-on-write) |
| `Std.HashMap` | `rt.HashMap` | `Mapping` over a fresh `dict` per update | frozen `Hash` | immutable `java.util.Map` | `rt.HashMap[K, V]` (copy on update) | `rt::Map<K, V>` (`Arc<BTreeMap>`) |
| `match` | `switch` on tag | `match` / `case Circle(r=r)` (`if xs`/`is None` for List/Option) | `case/when` on the `Data` class | exhaustive pattern `switch` (record patterns) | `switch x := x.(type)` / `if x.IsNone()` | `match` |
| function values | arrow functions | `Callable` | lambdas | `java.util.function.Function` / `leanto.rt.Fn3`… | `func` values | `Arc<dyn Fn>`; plain closures for `map`/`fold`/… |

### 3.4 Semantics that must be preserved (runtime primitives)

These are where naive translations silently diverge. Each runtime implements
them, and conformance vectors must include cases that exercise them.

- **`Nat` subtraction truncates at 0**: `3 - 5 = 0`.
- **Division by zero returns 0** (`Nat` and `Int`, `/` and `%`). JS, Python and
  Ruby all throw.
- **`Int` `/` and `%` are Euclidean** (`Int.ediv`/`Int.emod`; remainder never
  negative). JS truncates; Python and Ruby floor. All three differ on some
  negative inputs.
- **`UIntN` wraps** modulo 2^N.
- **`String.length` counts Unicode code points.** JS `.length` counts UTF-16
  units; use a helper. Python/Ruby match. Avoid exporting `String.Pos`-based
  operations (UTF-8 byte offsets) until there's a plan.
- **Nested `Option`** must not collapse: `some none ≠ none`.
- **Structural equality**: Python dataclasses and Ruby `Data` have it; TS needs
  generated `equals`/`hash`.
- **Recursion depth**: Python's default limit is 1000. Lower recursion to loops
  or native `map`/`filter`/`reduce`; never rely on deep recursion.

### 3.5 JSON encoding (shared by all codecs and vectors)
- `Nat`/`Int`/`UIntN` → JSON **strings** of decimal digits (no float loss).
- Structures → objects keyed by Lean field names (camelCase as written).
- Enums → strings. Unions → `{"tag": "<ctor>", ...fields}`.
- `Option` → `null` for `none`; nested options box the inner value as
  `{"some": ...}`.
- `Except` → `{"ok": value}` / `{"error": value}`.

### 3.6 Export subset and rejected constructs

Allowed (grows by milestone): structures, inductives (non-indexed, no
dependent fields), `Nat`/`Int`/`Bool`/`String`/`UIntN`, `List`/`Array`/
`Option`/`Except`, `let`, `match`, `if`, closures, a fixed set of type
classes (`BEq`, `Ord`, `Hashable`, arithmetic), total recursion, `Id`/`Except`
do-blocks with `let mut`/`for`/`return`/`break`.

Always rejected in exported code and its dependencies, with a located error:
`partial`, `unsafe`, `@[extern]`, `@[implemented_by]`, `panic!`, `dbg_trace`,
`IO`, `ST`, `Float` (money must be `Int` cents or fixed-point), `sorry`.
Proofs and `Prop`-typed arguments are erased.

### 3.7 Effects (M4): workflows as data

Most app behaviour is workflows that interleave logic and IO. Lean code never
performs effects; it returns a `Step` value describing the next request and a
continuation. Each host app writes one small interpreter per effect set.

```lean
inductive Step (α : Type) where
  | done        : α → Step α
  | fail        : AppError → Step α
  | loadPayment : PaymentId → (Option Payment → Step α) → Step α
  | charge      : PaymentId → Nat → (ChargeResult → Step α) → Step α
```

`Step` is a monad so `do` notation works. Specs can quantify over every
possible response sequence ("charges at most once"). Generated continuations
are named inner functions (Python can't do multi-statement lambdas). The
interpreter loops, so stack depth stays flat. Concurrency (races between two
workflows) is outside the model; interpreters must lock/transaction.

## 4. Repository layout (this repo)

```
lakefile.toml, lean-toolchain     Lake project, Lean v4.36.0
Leanto.lean, Leanto/              the library
  Attr.lean                       @[leanto] tag attribute + exportedDecls
  Lcnf.lean                       LCNF input (toDecl + early passes), dump-lcnf
  IR.lean                         Core IR, JSON, single-use temp inlining
  Lower.lean                      LCNF → Core IR: collects dependencies,
                                  checks the subset, located errors
  Backend/TS.lean                 Core IR → TypeScript
  Backend/Ruby.lean               Core IR → Ruby (mirrors TS.lean)
  Backend/Go.lean                 Core IR → Go (type-directed; gofmt's spacing)
  Backend/Java.lean               Core IR → Java 25 (mirrors TS.lean)
  Backend/Python.lean             Core IR → typed Python 3.12 (a package)
  Backend/Rust.lean               Core IR → a Cargo crate; ownership analysis
                                  (moves at last use, clones before)
Main.lean                         `leanto` CLI: list, dump-lcnf, dump-ir, gen
Examples/                         sample code: Billing, Spike (supported),
                                  Unsupported (expected errors)
runtime/ts/runtime.ts, runtime/rb/runtime.rb, runtime/java/leanto/rt/*.java,
runtime/go/rt/rt.go, runtime/rs/rt.rs
                                  runtimes (embedded in the binary)
tests/ir, tests/errors            snapshots: Core IR, located errors
tests/vectors/*.lean → *.json     conformance vectors computed by Lean, shared
                                  by every language's tests
tests/ts/gen, tests/ts/*.test.ts  snapshot of generated TS; node:test tests
tests/rb/gen, tests/rb/*_test.rb  snapshot of generated Ruby; Minitest tests
tests/py/gen, tests/py/*_test.py  snapshot of the generated Python package; pytest
tests/py/edge_gen                 Examples.EdgeClosures (Python-only edge cases), snapshot
                                  (ports of the TS tests, same expected values)
tests/rs/gen, tests/rs/tests/*.rs snapshot of the generated crate; cargo tests
                                  (tests/rs is a workspace holding both;
                                  serde_json only there, for the vectors)
tests/go/gen, tests/go/*_test.go  snapshot of the generated Go module; `go test`
                                  module `leanto.test` (replace → ./gen); ports
                                  of the TS tests, numberedges.json, and edge.json
                                  (Examples.Edge as module leanto.edge, edge/gen)
tests/java/gen, tests/java/*Test.java
                                  snapshot of generated Java; JUnit 5 tests
                                  (ports of the TS tests; Json.java reads vectors)
Examples/Edge.lean, tests/java/edge/
                                  edge cases (unsigned UInt64, shifts, division
                                  by zero, code points, Java shapes), not in
                                  `Examples`; Lean's results in tests/vectors/edge.json;
                                  its Java snapshot in tests/java/edge/gen
docker/Dockerfile, bin/dev        dev environment (elan, Node 24, tsc, Ruby 3.4,
                                  Temurin JDK 25, JUnit 5 console launcher,
                                  Go 1.27.4 + staticcheck 2026.2.2,
                                  CPython 3.12.16 + pytest + pyright,
                                  Rust 1.99 + clippy)
corpus/, bin/corpus               VERINA corpus (vendored, Lean lib `Corpus`) and
                                  the measurement: results.json, REPORT.md
Explore/                          bounded exhaustive explorer (§5): Core.lean
                                  (generic BFS + queries), Paxos.lean,
                                  PaxosMutant.lean, Raft.lean, Main.lean
                                  (`lake exe explore`); tests/explore/run.sh
                                  and its snapshot tests/explore/explore.txt
bin/test [--update]               build, snapshots, tsc (strict), node tests,
                                  ruby -wc (no warnings), Minitest, Java
                                  snapshots, javac -Xlint:all -Werror, JUnit,
                                  gofmt/go vet/staticcheck, go test, pyright
                                  --strict, python -W error imports, pytest,
                                  cargo clippy -D warnings, cargo test
```

## 5. Development workflow

- Everything runs through Docker; nothing is installed on the host:
  `bin/dev lake build`, `bin/dev lake exe leanto list Examples.Billing`.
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
  image (pinned, checksummed). bin/test runs `javac --release 25 -Xlint:all
  -Werror` over the generated code and the tests, then JUnit. Each `gen`
  root writes only the library code it reaches, so a second root (Edge)
  needs its own output tree and compilation, never the same directory.
- Python: `leanto gen <Module> --to py --out <dir>` writes a package; import
  it as e.g. `gen.examples.billing`.
- Rust: `leanto gen <Module> --to rs --out <dir>` writes a Cargo crate
  (`Cargo.toml`, `src/lib.rs` with one module per Lean module, `src/rt.rs`).
  Rust builds go to `.lake/rs-target`; the crates.io registry is cached in the
  `leanto-cargo-registry` volume, and `tests/rs/Cargo.lock` pins the
  dependencies.
- `leanto gen <Module> --to ts|rb|py|java|go|rs --out <dir>`. A new backend ports every
  `tests/ts/*.test.ts` with the same expected values and replays the shared
  vectors in `tests/vectors/`; `bin/test` runs all of them.
- **Exploring models** (`Explore/`, not imported by `Examples`): a bounded
  exhaustive explorer, Alloy's small-scope idea for Lean state machines. It
  enumerates every reachable state of a model (BFS, compiled, 64-bit
  fingerprints as in TLC, or `--exact`) and answers with the SHORTEST run.
  It finds bugs and distinguishing scenarios; it never proves anything.
  ```
  bin/dev lake exe explore list                       # models, properties
  bin/dev lake exe explore paxos --nodes 2 violates agreement
  bin/dev lake exe explore paxos witness someDecided
  bin/dev lake exe explore paxos differ agreement stableAgreement
  bin/dev lake exe explore paxos-own-value --nodes 2 violates agreement
  bin/dev lake exe explore paxos --nodes 2 scenario "n0 proposes v0" "deliver n0→n1 prepare 1.0"
  bin/dev lake exe explore raft --requests 1 --heartbeats 1 violates stateMachineSafety
  ```
  Bounds: `--nodes --proposers --timeouts` (Paxos), `--nodes --timeouts
  --heartbeats --requests --restarts` (Raft); search limits `--depth`,
  `--max-states`; `--json` for tools. The last line says whether every
  reachable state was explored or a limit cut the search; time and
  states/s go to stderr. A model is `Explore.Model` (initial states, enabled
  events, step, printers, optional `canon` for symmetry); properties are
  `Property.ofState`/`ofStep` run invariants. Models are built on the
  protocol's own `step`. Speed: 100-170k states/s for Paxos and ~35k for
  Raft, at ~200 bytes per state; 3 GB holds about 10M Paxos states.
  Reach: Paxos 2 nodes × 2 proposers: 49,696 states, complete in 0.6 s.
  3 nodes × 1 proposer × 1 timeout: 11.3M states, complete. 3 × 2, no
  timeouts: depth 18 (8.7M states, 86 s) is the practical limit. Raft 3
  nodes: 3 timeouts complete (206k), or 2 timeouts + 1 heartbeat + 1
  request complete (75k); 3 + 1 + 1 doesn't finish in 5 minutes.
- Keep commits small and buildable. `lake build` must pass on every commit.
- Lean compiler internals (LCNF APIs) change between releases. Pin the
  toolchain; when bumping it, re-run snapshots and fix breakage in one commit.

## 6. Milestones

### M0: frontend spike + Core IR (done 2026-11-27)
Done when `leanto dump-ir Examples.Billing` prints stable JSON IR for every
`@[leanto]` decl in `Examples/Billing.lean`, checked by snapshot tests.

Status: done for `Examples/Billing.lean` and `Examples/Spike.lean`, and
further than planned: a TypeScript backend (`leanto gen <Module> --to ts
--out <dir>`) whose output passes `tsc` with the strictest settings and
node:test behaviour tests. Supported today: structures (generic too),
enums, tagged unions, `Nat`/`String`/`Bool`/`List`/`Array`/`Prod`, `match`,
`if`, join points (variables assigned in each branch, then fall-through),
closures, self tail calls (loops), calls between user functions, proofs and
`Prop` arguments erased. Gaps found on the way are in §8 ("After M0").

Tasks:
1. **Spike: obtain LCNF for a tagged decl.** Find the v4.36.0 API for getting a
   base-phase LCNF `Decl` for a definition, including ones from imported
   modules. Look in `src/Lean/Compiler/LCNF/` (e.g. `toDecl`, the base/mono
   decl environment extensions, `CompilerM`, `PassManager`). Stored LCNF may
   only exist for some decls; if so, run `toDecl` plus the needed early passes
   on demand inside `CoreM` (`Lean.Core.CoreM.toIO`). Write findings into this
   file (§8) before building on them.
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

### M5: the agent loop
`Specs/` ↔ `Proofs/` check, `#print axioms` check, generated adapters + schema
check against `db/schema.rb`, `leanto replay <incident.json>`, PR spec summary,
a `CLAUDE.md` snippet for host repos.

## 7. Decisions log
- Name: **leanto** (Lean *to* X). Packages planned: `leanto`, `leanto-ts`,
  `leanto-rb`, `leanto-py`. Lean FRO's trademark policy allows "Lean" in
  package names for compatible tools; don't imply official status or adapt the
  Lean logo.
- First backends: TypeScript, Ruby, Python, sharing one Core IR. **TypeScript
  goes first, end to end** (2026-11-27); the Core IR still respects Python's
  constraints (statement-only `match`, single-expression lambdas) so the
  other two can follow without IR changes.
- Input is LCNF base phase, produced on demand by leanto (`toDecl` without
  `@[csimp]`, then early base passes with no inlining of definitions), not
  the stored `baseExt` decls (M0 spike, 2026-11-27; §8).
- Backends written in Lean; Core IR has a JSON form for debugging.
- Big integers everywhere; JSON encodes them as strings.
- Dev toolchain runs in Docker.
- Repo is private for now; no license chosen yet.
- Positioning (2026-11-27): build our own compiler. Its edge over leanfran is
  native host values (no per-call conversion, no emulated Lean heap), stable
  diffs, typed output and located diagnostics; readability is a side effect,
  not the pitch. Plus Ruby and the spec/proof workflow (see §1, "Positioning").

## 8. Findings and open questions
- **Corpus measurement (2026-11-28): VERINA.** `bin/corpus` (not in
  bin/test; ~28 min on 2 cores with the checkers and Python) runs leanto on 170 of VERINA's 189 Lean 4 tasks
  (Apache-2.0, vendored in corpus/; 19 excluded for v4.18→v4.36 API drift,
  none for Mathlib: only specs and proofs used it, and those are stripped).
  Each implementation is tagged `@[leanto]` mechanically; Lean's own results
  on VERINA's test inputs (761 cases) are replayed against the generated
  code. Headline: **132/170 lower (77.6%)**; behaviour-correct on every input:
  **TS 123 (72.4%), Ruby 119 (70.0%), Java 120 (70.6%), Go 120 (70.6%),
  Rust 122 (71.8%)** of 170 (93-96% of the 128 that lower and the harness can call). Details:
  corpus/REPORT.md. **Correctness bugs found (12 functions, 5 causes):**
  `Decidable.isTrue`/`instDecidableNot` translated as a structure while typed
  `Bool` (TS/Ruby: every `≠` is truthy, silently wrong; Java/Go: compile
  errors; 6 functions); `instDecidableEqList` lowers `=` on non-empty lists to
  `unreachable`; Ruby snake_case collisions (`CountLessThan`/`countLessThan`
  recurse forever; param `N` clobbered by local `n`: wrong result); Ruby
  `Data.define` resolving to `Init::Data` (load-order dependent); Java/Go
  `xs[i]!` on nested arrays (untyped `Inhabited` default). **Top 5 lowering
  gaps** (functions blocked): String/Char functions (`String.toList`,
  `String.mk`, `Char.ofNat`, positions) 13; `panic!`/`get!`/`head!`/`xs[i]!`
  (`panicCore`) 7; `Std.HashMap`/`HashSet` beyond the mapped ops (`toList`,
  `HashSet`) 6, whose error says "types as values (`Prop`)" without naming
  the operation; library code with `Type u` arguments (`Array.mapIdx`,
  `Array.foldr`) 6; `Nat.pow` 3. `Char` itself lowers as a structure over
  `UInt32`, so even functions that lower cannot take or return chars natively.
- **Corpus bugs fixed (2026-11-28).** All five, each with a minimal shape in
  Examples/Regress.lean and tests in tests/{ts,rb,java,go,py}/regress*
  (**Rust: add tests/rs for Examples.Regress too**). (1) `Decidable` is a
  `Bool` in Lower: `isTrue`/`isFalse` are literals, `Decidable.intro b _` is
  `b`, `instDecidableNot/And/Or` are bool prims. (2) Root cause of the
  `instDecidableEqList` `unreachable`: in v4.36 `Decidable` is a structure
  (`Decidable.intro decide proof`), so `cases` on it has one `intro` alt,
  while lowerCases looked for `isTrue`/`isFalse`. (3) Backends that rename
  (Ruby, Python) disambiguate with `IR.disambiguate` (module functions,
  exported ones keep their names; Go now prefers exported too) and
  `FnDecl.uniqueLocals` (params keep theirs); a new backend that renames
  should call both. (4) Ruby always writes `::Data`. (5) A generic call with
  no value arguments (`Array.instInhabited`) keeps its typed `let`, and
  TS/Python annotate it. bin/corpus now runs bin/test's checkers on every
  task (a checker failure is a failure, kind `check`) and covers Python;
  the checkers found 3 more (pyright: `(x, *xs)` widened through loops;
  now `rt.list_cons`). Rerun: **TS, Ruby, Java, Go, Python: 128/170 each**,
  i.e. every function that lowers and that the harness can call (~28 min).
- **Go backend (2026-11-28).** `Backend/Go.lean` prints the same Core IR
  with no IR or `Lower` changes; the output is gofmt-clean and passes
  `go vet` and `staticcheck -checks all`, and reproduces every test,
  including the 240 Paxos and 180 Raft runs (0.3 s and 0.5 s under
  `go test`), `tests/vectors/edge.json`, and `tests/vectors/numberedges.json` (Lean's own results for
  `Nat`/`Int`/`UIntN`/`String.length` on edge values, including values past
  2^64). What did not map one to one:
  - **Go needs types the IR leaves implicit.** `nil`, `[]T{}`, `rt.None[T]()`,
    number literals (`rt.NatOf(3)`, `rt.IntOf(-1)`, `uint8(3)`), generic struct
    literals (`Pair[A]{…}`) and union values passed to a generic function
    (`Phase(PhaseDone{})`, or Go infers `PhaseDone`) all depend on the type.
    The printer infers expression types (`synth`, from locals, signatures and
    field types) and prints every expression against an expected type. A
    generic call whose type parameter occurs only in the result gets explicit
    type arguments.
  - **`rt.Nat`/`rt.Int` keep big values as bytes in a string**, not a
    `*big.Int`. Values are then immutable by construction (math/big never
    shares a mutable value), and since every number has one representation, `==`
    is value equality: `Nat` works as a map key, in `slices.Contains`, and in
    structs compared with `==`. Arithmetic beyond 64 bits converts to math/big and
    back.
  - **gofmt spacing is not cosmetic for `gofmt -l`**: `i+1` inside an index or
    a multi-argument call, `a + b` at the top. Expressions are a small Go AST
    printed with go/printer's own `binaryExpr`/`cutoff` rules; struct fields
    and `const` blocks are aligned the way tabwriter aligns them.
  - `List.appendTR` (what `++` on lists becomes) conses onto a reversed copy
    one element at a time, which is quadratic on slices: Paxos took 4 s in Go.
    The printer emits `slices.Concat` for it instead (0.3 s), so this one
    library function is mapped by the backend, not by `Lower.prims`. The
    general fix is still the linearity pass in "Accumulators are O(n²)".
  - Record updates (`{ n with promised := b }`) print as a copy and field
    assignments before the statement (`node := n; node.Promised = …`), not
    as a literal that lists all twelve fields.
  - Go statements: an `if` whose `then` returns is followed by its `else`
    unnested; a type switch binds the scrutinee only when an arm reads a
    field; `default: panic(rt.ErrUnreachable)` makes switches terminating.
  - **Closures in loops need nothing special**: locals declared in a Go loop
    body are fresh each iteration (like JS `const`), and loops whose
    parameters a lambda captures stay recursive (`Lower`). Go ≥ 1.22 also
    makes `for` clause variables per iteration; the generated loops have none.
    `Examples.Edge` (`closures`, `selfRefs`, `captureLoop`) checks it: all 71
    of its vectors pass in Go.
  - `Nat` matching on `Int` (`| .ofNat n =>`) binds the `Int` value under a
    `Nat` type in the IR; Go converts with `.ToNat()` there.
  - Names: exported MixedCaps from `TS.declIdent` (`Cluster_init_forInLoop`
    → `ClusterInitForInLoop`, `id` → `ID`), deduplicated per package;
    constructors are `TypeCtor` (`ShapeCircle`, `TierGold`); locals that hit
    keywords, builtins or import aliases get a `_` (`range_`). Packages
    whose names clash in one file are aliased by their path
    (`rangebasic "leanto.gen/init/data/range/basic"`).
  - Not done: a JSON codec, `IntN`/`USize`, mutual recursion; the generated
    record-update temporaries could reuse a single-use local instead of
    copying it.
- **Java backend (2026-11-28).** `Backend/Java.lean` prints the same Core IR
  (no IR or `Lower` changes) and passes every ported test: Paxos 240 runs +
  500 seeds and Raft 180 runs + 200 seeds, ~3.5 s under JUnit. Shape: one
  `final` class per Lean module (`examples.Billing`, `init.data.list.Basic`)
  with static methods and *nested* types. Nested, not top-level, because
  top-level public types need a file each, and two modules of one package
  (`Examples.Spike.Pair`, `Examples.Classes.Pair`) would collide; nested
  names also read like Lean's namespaces (`Spike.Shape.Circle`). Names come from
  `TS.declIdent`, with Java keywords and `Object` method names
  (`hashCode`, …) suffixed `_` (`double_`, `default_()`). Things that did not
  map one to one:
  - **Expressions are typed.** A literal is `BigInteger.valueOf(3)`, `3L` or
    `3` depending on context, so the printer passes an expected type down
    (from `let` types, parameter and field types, the primitive's operand
    types). Every local gets its declared type (no `var`): `var` infers
    `List<Object>` from `List.of()`.
  - **Inference through method chains.** `xs.stream().map(f).toList()` infers
    the element type from the lambda alone, so a lambda returning a union
    constructor gives `List<Circle>`, not `List<Shape>`. Collection functions
    are runtime helpers (`Rt.map(xs, f)`), which take the target type.
  - **Boxing.** Generic code holds `Long`/`Boolean`; `==` on two `Long`s compares
    references (wrong outside -128..127), so `UIntN` equality casts an
    operand that may be boxed: `(long) a == (long) b`.
  - **Enum `switch` statements are not checked for exhaustiveness**, and a
    variable assigned in each arm is not definitely assigned after it. A match
    whose arms are all `return e` becomes `return switch (x) { … }`
    (checked); otherwise the statement ends with
    `default -> throw Rt.unreachable()`. Unions use sealed interfaces, and
    those switches are exhaustive with no `default`.
  - **Effectively final captures.** The printer copies a reassigned local
    into a fresh one before a statement whose lambdas capture it. Today's
    lowering never produces such code (loops whose parameters a lambda
    captures stay recursive, and each loop iteration's locals are fresh in
    Java), so this path is a safeguard and no test reaches it.
  - Simultaneous assignment uses a temporary only for a value that reads a
    target assigned before it.
  - `UInt64` is a `long` bit pattern: `Long.compareUnsigned`,
    `Long.divideUnsigned`, `>>>`; `toNat` adds 2^64 when negative. Narrower
    widths mask (`& 0xFFFF_FFFFL`), and shift by the amount `% bits`.
  - Not done yet: a JSON codec, records' `with`-style updates (record
    updates print the full constructor), checking that two Lean names never
    escape to the same Java name.
- **Python backend (2026-11-28).** `Backend/Python.lean` prints the same Core
  IR with no IR or `Lower` changes. `pyright --strict` (1.1.414) reports zero
  errors on the generated package and the tests; every module imports under
  `python -W error`; pytest passes every port, including all 240 Paxos and 180
  Raft runs (~10 s for the whole suite). Shape: the output directory is one
  package (`__init__.py` everywhere, `py.typed`, `leanto_rt.py` at its root),
  a module per Lean module (`init/data/list/basic.py`), relative imports
  (`from ..init.prelude import BEq`; a name that would clash is imported
  through its module instead), `from __future__ import annotations`, PEP 695
  generics (`def first_or[A](xs: tuple[A, ...], d: A) -> A`), `dataclasses.
  replace` for record updates of non-generic structures, a docstring per
  function pointing at the Lean source. Things that did not map one to one:
  - **Lambdas are one expression.** A multi-statement one becomes a local
    `def _f(…)` printed before the statement that uses it (and `let f := fun
    …` is always a `def`). A lambda that would need such a def is never
    inlined into a comprehension or another lambda, since the def could not
    see their parameters. `fun x y => f x y` prints as `f` (also because
    pyright widens `Literal` arguments to `str` when it infers a lambda's
    parameters from a generic dictionary like `BEq[Role]`).
  - One-element lambdas passed to `map`/`filter`/`any`/`all`/`find` become
    comprehensions (`tuple(twice(n) for n in xs)`, `next((o for o in os if
    o.id == id_), None)`); folds are `functools.reduce`.
  - **Closures capture variables**, and a `while` body is no scope: a function
    created in a loop that captures the loop's per-iteration state is a `def`
    binding it as a default argument (`def _f(y: int, x: int = x) -> int`).
    Covered by `Examples/EdgeClosures.lean` (`addersOf`, `pickersOf`).
  - **Python scoping:** assigning a name anywhere in a function makes it local
    in all of it, so a local named like a module-level function, class or
    import (or a builtin the code uses: `len`, `max`, `id`) gets a `_`. Union
    constructor classes are module level; one that clashes with another type
    or constructor is prefixed with its type (`ShapeEmpty`).
  - Lists are `tuple`s: no list pattern in `match` (a `[h, *t]` pattern
    binds a `list`), so List/Option matches are `if`s. `x :: xs` is
    `(x, *xs)` (O(n), as in Ruby and TS).
  - Precedence: comparisons chain in Python, so their operands are always
    parenthesised unless tighter; `not` is looser than `==` (`not a == b`
    prints `a != b`).
  - **Recursion depth:** everything the examples exercise is a loop or a
    native operation. What still recurses: functions kept recursive because a
    lambda captures a parameter (`Spike.adders`) and non-tail recursion,
    both at one Python frame per element (limit ~1000), and
    `rt.merge_sort` (log2 n). An explicit-stack lowering (M3) would fix the
    first two for every backend.
  - Not done yet: a JSON codec, checking that two Lean names never
    snake_case to the same Python name, and `Option` boxing.
- **Rust backend (2026-11-28).** `Backend/Rust.lean` prints the same Core IR
  as a Cargo crate (edition 2024; deps num-bigint/-traits/-integer only) with
  no IR or `Lower` changes. The crate builds warning-free and passes `cargo
  clippy -D warnings` with no `allow`s; tests/rs replays every TS test,
  the 240 Paxos and 180 Raft runs (~0.7 s and ~0.9 s) and
  `tests/vectors/semantics.json`, a new Lean-computed table of §3.4 edge cases
  (Nat/Int operators across the 64-bit boundary, UIntN wrapping and shifts,
  `String.length`), which the other backends can replay too.
  - **Ownership: everything by value**, Lean's own convention. Functions
    and closures take owned arguments; per statement, a liveness pass
    (`liveBlock`) moves a variable or field path (`n.peers`, `p.0`) at its last
    use and clones it at earlier ones (`&keep`); comparisons, `len`, lookups
    borrow. Reads in value positions (call arguments, tuples) may move after
    earlier clones of the same variable; reads inside struct literals may not
    (`..base` is evaluated last). Borrowing parameters instead was rejected:
    every update of a borrowed list would copy it, which defeats `rt::List`'s
    in-place updates. Locals are dropped at the end of their scope, not at
    last use, so a list also held by a dead local is still copied on update
    (Lean frees it earlier); `drop` insertion would fix that.
  - `rt::List` is `Arc<VecDeque<T>>`, not `Arc<Vec<T>>`: Lean's
    tail-recursive library code builds lists with `x :: acc`, which is O(1)
    at the front of a deque. With copy-on-write, §8's accumulator problem is
    gone for this backend: a 10^6 push loop and `List.appendTR` over 10^6
    elements run in linear time (tests/rs/tests/linear.rs).
  - `rt::Map` is `Arc<BTreeMap>`: leanto exports no map iteration, and an
    ordered map has `Eq`/`Hash`, so structures holding maps can derive them.
  - Literals are bare where an operator impl takes them (`n - 1`, `x == 0`,
    `3 * &r`; `Nat` implements the operators against `u64` both ways) and
    `Nat::from(15)` elsewhere; big ones are `Nat::lit("…")`.
  - Shapes printed specially to stay clippy-clean: join points become `let y =
    if … { v } else { return …; };` (`needless_late_init`), `match`es
    answering true/false become `matches!`, `match o { None => d, Some(x) => x
    }` becomes `o.unwrap_or(d)`, `fun x => f x` is `f`, and the last statement
    of a function or closure is its value (`needless_return`).
  - Function values are `Arc<dyn Fn(A) -> B>` (`move` closures; captured
    variables still needed are cloned into a block first). Closures passed
    to `map`/`fold`/`filter`/… are plain closures that borrow; join points
    turned into local functions are plain closures too.
  - Types holding a function derive only `Clone`; enums derive `Copy`. Every
    function type parameter is `Clone` (plus `'static` when closures are
    involved).
  - Not done: recursion through `Option`/`List` fields is rejected by the
    frontend anyway (only direct self fields are boxed, tested by hand, no
    example in the repo); mutual recursion; a JSON codec; `drop` at last use;
    line breaking beyond struct literals and tuples (no rustfmt pass).
  - **Corpus (merged with main, 2026-11-28):** Rust is in bin/corpus (a harness
    crate per function depending on the generated crate, one cargo target
    dir per worker; the run grows from ~11 to ~14 min). 122/170
    behaviour-correct; the 6 failures are the `Decidable`-as-structure bug
    (build errors, like Java/Go). The run found two Rust naming collisions,
    the same as Ruby's: param `N` shadowed by a local `n`, and
    `CountLessThan`/`countLessThan` defined twice. Fixed in Rust.lean: each
    function's locals get distinct identifiers (`localNames`: snake_case
    names keep theirs, `N` becomes `n_`), and function identifiers are
    deduplicated per module.
- **Raft merged (2026-11-28).** Examples/Raft.lean (383 lines: election,
  replication, commit; crashes, partitions, duplicated packets) and its
  vectors (tests/vectors/raft.json, 180 runs, four safety checkers). Generated
  TS and Ruby both reproduce every run. The Raft agent's own report was lost
  (its agent process ended mid-turn, `terminal_exited`; its pushed commits
  were intact). Its unpushed work on an in-place linearity pass for the
  accumulator problem is not in the tree: that problem is still open (§8).
  **Election safety proved (2026-11-28):** `Examples.Raft.electionSafety :
  Spec.electionSafety`, no `sorry`, standard axioms (checked in
  Proofs/Axioms.lean). Specs/Raft.lean (~80 lines): a cluster of `size`
  nodes `Node.init i (others size i)`; steps are election timeout,
  heartbeat, client request and crash-restart (`Node.restart`: persistent
  state survives, an assumption about the host's storage) at any member,
  and delivery of any packet ever sent. `elected` is history: a step that
  makes a node leader, or leader of a new term (`Cluster.observe`'s
  condition), appends `(term, id)`; the property is that two entries of one
  term name the same node. Proofs/Raft.lean (~600 lines, core tactics only):
  a node's vote in term `t` (`CommitTo`: a granted `vote t` packet, or
  itself when it won `t` or is a candidate/leader of `t`) is at most `t`
  and, at its current term, its `votedFor`; so a node commits to one node
  per term, ever. A candidate's `votes` all committed to it in its term, and
  every election is backed by a quorum of commitments; quorums intersect.
  Per-event node facts (`Good`) are proved once per handler and lifted to
  the system by one `preserve` lemma; a 3-node run that elects a leader is
  checked reachable, so the spec is not vacuous. No model bug found. Not
  proved: log matching, leader completeness, state machine safety (still
  runtime checks and explorer properties).
- **`include_str` is not tracked by Lake's hashes:** editing runtime/*/*
  left the embedded copy stale. bin/test now deletes the backend build
  outputs when a runtime file changes.
- **Maps** (`Std.HashMap`, from the Raft work) are native: TS `ReadonlyMap`,
  Ruby frozen `Hash`. Operations whose result depends on iteration order are
  not mapped, since Lean's order is its hash order.
- **Ruby backend (2026-11-28).** `Backend/Ruby.lean` prints the same Core IR
  as TS with no IR or `Lower` changes, and passes the same tests, including
  the 240 Paxos runs (~3.5 s under Minitest, vs ~0.3 s in node). Shape: one
  file per module (`examples/paxos.rb`, `require_relative` between them),
  nested `module Examples; module Paxos` with `module_function` defs, names
  snake_cased from `TS.declIdent` (`Cluster_init_forInLoop` →
  `cluster_init_for_in_loop`, `instBEqMoney` → `inst_b_eq_money`);
  `Data.define` structures with keyword construction and `n.with(f: v)` for
  record updates (only when the base local has the same type: `.with` keeps
  the receiver's class, unlike TS's structural `{ ...x }`); unions as a
  module of `Data` classes; enums as symbols plus a `%i[...]` constant.
  Things that did not map one to one:
  - **`while` bodies are not scopes.** A lambda created in a loop that
    captures a local of the body sees later iterations' values (JS `const`
    is per iteration). Such loops print as `loop do … end`, whose block gives
    each iteration fresh locals (`return`/`next` keep their meaning). The rest
    stay `while true`.
  - Only a single-expression lambda literal becomes a block
    (`items.reduce(0) { |acc, i| … }`); a multi-statement one is passed as
    `&->(…) { … }` so its `return` leaves the lambda, not the method.
  - Inside `module Init; module Data`, `Data` is that module, so files whose
    module path (or a type or constructor) is named `Data` use `::Data.define`.
  - Members that clash with `Object`/`Data` methods (`hash`, `with`,
    `members`, `to_h`, …) and module functions that clash with `Module`/
    `Kernel` methods (`name`, `loop`, `p`, …) get a trailing `_`.
  - Precedence: Ruby's own table; bitwise and shift operands are always
    parenthesised, `==`/`<` are non-associative. UIntN masks with
    `& 0xFFFF_FFFF_FFFF_FFFF`; shifts are taken modulo the width.
  - Join point variables need no declaration: a local assigned in a branch
    stays visible after the `if`.
  - Not done yet: type information in the output (comments or RBS), a JSON
    codec, and checking that two Lean names never snake_case to the same
    Ruby name (`fooBar` and `foo_bar`).
- **Spec review note (Paxos):** `Spec.agreement` compares choices within one
  state. It does not by itself say that a node never replaces a chosen value
  with a different one later; the proof's invariant implies that (a chosen
  value was voted by a quorum, and the vote history only grows), so a
  stronger `Spec.stableAgreement` over whole executions should be cheap.
  This is the kind of gap spec review is for; worth turning into a checklist
  item for M5's PR spec summaries. **Explored (2026-11-28):** `explore
  paxos --nodes 2 differ agreement stableAgreement` (every reachable state)
  finds no run that satisfies one and not the other. On the mutants, runs
  violate agreement without breaking stability, and never the reverse. The
  reason: a node's `chosen` changes only through `decided w` from a node
  holding `w`, so the first change of any node's value happens in a state
  that already disagrees. For this `step`, `Spec.agreement` implies
  stability. The gap is in the spec, not in this protocol.
- **North star: distributed protocols (2026-11-28).** `Examples/Paxos.lean`
  is single-decree Paxos written as idiomatic Lean (not shaped to leanto),
  plus a seeded cluster simulator, also in Lean. leanto generates both; the
  generated cluster reproduces 240 Lean runs exactly (decided values, message
  counts, final RNG state, ballots) and agreement holds on 500 more seeds.
  **Agreement is proved** (`Examples.Paxos.agreement : Spec.agreement`, no
  `sorry`, axioms propext/Classical.choice/Quot.sound only, checked at build
  time by `Proofs/Axioms.lean`). `Specs/Paxos.lean` (~50 lines) models a
  cluster whose every transition is `Examples.Paxos.step`; the network is the
  list of every packet ever sent, any of which may be delivered again at any
  time, and any node may time out or be asked to propose. The only
  assumption is that all nodes start as `Node.init i peers` with one shared
  `peers` list (duplicates allowed). `Proofs/Paxos.lean` (~970 lines) uses
  Ivy's inductive invariant: for each proposal `(b', v')` and lower `b`,
  every quorum has a member that promised past `b` without voting `v ≠ v'`
  at `b`. Lesson: `omega` does not see through `abbrev NodeId := Nat`;
  `dsimp only [NodeId]` first. Next: Raft as the coverage stress test.
- **Do-blocks (M3, first cut):** when the `early` LCNF of a declaration fails
  to lower (monad dictionaries over `Type → Type`), `Lower.lowerFn` falls
  back to the LCNF Lean stored after its own inlining and specialisation.
  There `bind`/`pure`/`forIn` are gone and loops are specialisations
  `f._at_.g.spec_N` (stored LCNF only); TS names them `g_fLoop`
  (`Cluster_init_forInLoop`). The stored stage has `implemented_by`
  replacements applied, so it can hit Lean's unsafe fast paths; it is a
  fallback, not the default.
- **Join points jumped to from inside another join point** become local
  functions (`const jp = (…) => …; return jp(…)`); the rest fall through.
- **After M0 (2026-11-27): known gaps in the TS path**, roughly in the order
  they will bite:
  - ~~Self-recursion over a list is O(n²)~~ fixed: `IR.cursorize` turns a
    loop over a list parameter into an index loop and copies a tail only where
    it escapes. Loops whose parameters are captured by a lambda stay
    recursive (a loop would rebind them under the closure). Non-tail
    recursion over lists (`x :: f xs`) still copies; it also needs a stack-safe
    lowering (M3).
  - Nested `Option` is rejected (`Option (Option _)`, `Option Unit`, and
    instantiating a user generic function with an `Option` type), so nothing
    collapses silently. Boxing (§3.3) would lift the restriction. `Unit` is
    `undefined` in TS.
  - **Type classes (2026-11-27): dictionary passing.** A class is a
    structure and an instance a definition returning one, so both translate
    like any other code: `countEq [BEq α]` takes a `BEq<A>` dictionary,
    derived `BEq` becomes an ordinary function. On concrete builtin types
    Lean's own `simp` already resolves most instances (`max`, `compare`,
    `==` on `Nat`), and `Lower.typedPrims` maps the rest natively
    (`List.sum` on `Nat`, `List.contains` on `String`); the instance `let`s
    feeding them are dropped by a pre-scan, since some (`OfNat Nat n`) have
    no runtime type. Open: classes over type constructors (`Monad m`) need
    higher-kinded types (TS can't express them: handle do-blocks in M3
    instead); `OfNat α n` in generic code; exported generic functions make
    TS callers pass dictionaries (fine, but document it).
  - ~~Library functions are mapped one by one~~ (2026-11-27) library
    definitions without a native mapping are translated like user code, into
    files that mirror their Lean module (`Init/Data/Option/Basic.ts`). Errors
    inside library code point at the user declaration that needed it
    (`in Nat.reprFast, needed by Examples.Lib.label`). Common `List`/`Option`
    functions map to native operations (`Lower.prims`); `@[extern]` functions
    without a primitive are located errors.
  - **Correction to the spike: do not switch off all `@[csimp]`.** In v4.36,
    `&&`, `||` and `!` are `noncomputable` (`Bool.and := Bool.rec …`) and only
    executable through `@[csimp]` replacements. `Lcnf.getDecl?` now removes
    only the replacements of functions leanto maps natively (and never those
    of noncomputable ones). The other replacements stay, so library fallback
    translates the tail-recursive (`…TR`) implementations, which are
    stack-safe.
  - **Accumulators are O(n²) on immutable arrays.** Lean's tail-recursive
    library code builds results with `acc.push x` or `x :: acc` then
    `reverse`; Lean does both in place when the array is unshared. On
    immutable JS arrays each step copies. Native mappings avoid it for the
    common functions (`partition`, `zipWith`, …); translated library code and
    user loops still hit it. Fix with a linearity pass: when a loop variable
    is only ever replaced by `push`/`cons` of itself, copy it once on loop
    entry and mutate it in place (the generated code stays immutable at its
    boundary).
  - `Int` (Euclidean `/`, `%`) and `UInt8`–`UInt64` (wrapping via
    `BigInt.asUintN`, shifts modulo the width) are done (2026-11-27), checked
    against `#eval`. In TS every integer type is `bigint`, so the width is not
    visible in signatures. Partial application is done. Still missing:
    `IntN`, `USize`, structural equality on TS values for the host (§3.4),
    mutual recursion.
  - A union field named `tag` would clash with the discriminant.
  - Param names of equation-compiled defs are `x`, `x2` (LCNF and kernel
    both say `x.N`); recovering pattern variable names would read better.
- Benchmark harness against leanfran (per-call cost, LOC, toolchain-bump
  diff size): set it up once M2 can run `Examples.Billing` end to end.
- Build vs contribute: leanfran's emitters walk the IR after RC insertion, so
  readable output would mean a new frontend there too. For now we build our
  own; revisit if leanfran grows an LCNF-based path.
- **M0 spike: LCNF input (2026-11-27, Lean v4.36.0).** Evidence:
  `bin/dev lake exe leanto dump-lcnf Examples [--stage stored|fresh|early] [Decl…]`
  over `Examples/Billing.lean` and `Examples/Spike.lean`.
  - **Load the environment with extensions.** `importModules … (loadExts := true)`
    after `enableInitializersExecution` (so `main` is `unsafe`). Without it,
    matcher info, instances and `@[csimp]` are missing and every pass silently
    does less (`match_1` stays a call, `instHAdd # 0` stays unresolved).
    Default `level := .private` loads every body, including from `module` files.
  - **Three stages compared** (`Leanto/Lcnf.lean`):
    - `stored`: `getBaseDecl? n` (= `getDeclCore? env baseExt n`). Saved after
      `implemented_by` replacement and `specialize`:
      `subtotal` calls `List.foldl._at_.Examples.Billing.subtotal.spec_0`, and
      `Array.foldl` becomes `Array.foldlMUnsafe.fold.0` over `USize`. Some
      decls have none (`Nat.repr`, `String.toList`: `implemented_by` targets
      are not compiled). **Not usable.**
    - `fresh`: `toDecl n` in `CompilerM.run (phase := .base)`. Matchers are
      already inlined as `cases` (that happens in `toLCNF`), but `+` is still
      `instHAdd # 0` applied, and literals are `instOfNatNat 3 # 0`.
    - `early` (**chosen**): `modifyEnv (CSimp.ext.modifyState · fun _ => {})`,
      then `markRecDecls #[← toDecl n]`, then the passes `pullInstances`,
      `cse (shouldElimFunDecls := false)`, `simp { inlineDefs := false }`,
      `findJoinPoints`, `pullFunDecls`, `reduceJpArity`, each run by
      pattern-matching `{ phase := .base, phaseOut := .base, run, .. } : Pass`
      inside `withPhase .base`. Do not run `init` (it writes to `baseExt`).
      With the default `simp` (`inlineDefs := true`), small user functions are
      inlined (`quad` loses its calls to `double`), so we turn it off; instance
      projections are still resolved (`inlineProjInst?` does not depend on it).
      Without disabling `@[csimp]`, `toLCNF` rewrites `List.length` to
      `List.lengthTR` and `List.mergeSort` to `mergeSortTR₂`.
  - **Samples (`early`, `pp.funBinderTypes`/`letVarTypes`/`explicit`):**
    ```
    def Examples.Billing.subtotal (items : List Examples.Billing.LineItem) : Nat :=
      fun _f.34 (acc : Nat) (i : Examples.Billing.LineItem) : Nat :=
        let _x.35 : Nat := i # 1;
        let _x.36 : Nat := i # 2;
        let _x.37 : Nat := Nat.mul _x.35 _x.36;
        let _x.38 : Nat := Nat.add acc _x.37;
        return _x.38;
      let _x.39 : Nat := 0;
      let _x.40 : Nat := @List.foldl Nat Examples.Billing.LineItem _f.34 _x.39 items;
      return _x.40

    def Examples.Spike.firstOr (α : Type) (xs : List α) (d : α) : α :=
      cases xs : α
      | List.nil =>
        return d
      | List.cons (head.13 : α) (tail.14 : List α) =>
        return head.13
    ```
  - **Types survive well.** Every param, let and `cases` result is typed with
    real Lean types (`List Examples.Billing.LineItem`, `Except String Nat`,
    `Prod Nat (Array Nat)`), type params are explicit params (`(α : Type)`),
    and type args are explicit `.type` args (`@List.foldl Nat LineItem …`).
    What is erased: **proofs and `Prop`** (`(h : lcErased)`, args `◾`; a proof field stays in its ctor slot as `◾`:
    `PosNat.mk _x.6 ◾`),
    **dependent indices** (`Fin n` → `Fin lcAny`, `Decidable p` →
    `Decidable lcErased`, `Subtype p` → `Subtype lcErased`), and `OfNat Nat
    lcAny`. Lambdas' params are typed. Extern decls have params from type
    binders with loose bvars (`Array.push (a : Array #0)`), so use
    `ConstantInfo.type` for them.
    **Kernel types are needed for:** structure field names
    (`getStructureInfo`; LCNF projections are `x # i`), ctor field names and
    types for type decls (`InductiveVal`/`ConstructorVal`; `cases` alts carry
    binder names like `head.13`, and these are field names), the source names
    of params (equation-compiled defs get `x.28`; kernel binders are no better,
    so generate `x1…`), dependent indices like `Fin n`, and
    deciding which `lcErased` fields to drop from type decls.
  - **Representation:**
    - `cases x : T | Ctor (f : τ) … => code | _ => code`: one alt per ctor with
      typed field binders; works the same for enums (`Tier`), unions
      (`Shape.rect w h`), `Bool` (`if` becomes `cases` on `Nat.decLt a b # 0`),
      `Option`, `List`, and single-ctor structures (`cases val : … | Prod.mk fst snd`).
    - Ctors: `let x : Pair α := @Pair.mk α a b` (type params as `.type` args).
      Literals: `let x : Nat := 3`, `"small"` (`LitValue.nat`/`.str`).
      Projections: `let x : Nat := p # 0` (`LetValue.proj` with struct name + index).
    - Join points: `jp _jp.97 (_y.98 : Nat) : Nat := …` and `goto _jp.97 x`
      (`joinPt`); `simp` inlines small ones into the branches (`classify`).
      `⊥` (`Code.unreach`) for impossible branches (`safeHead`).
    - Self tail recursion is a plain call followed by `return` (`sumAcc`); the
      decl is not marked as a loop. Core IR lowering must find it.
    - Type classes are passed as dictionaries: `countEq (inst : BEq α)` uses
      `inst # 0` applied. Concrete instances at call sites appear as values
      (`List.sum Nat instAddNat (Zero.ofOfNat0 Nat (instOfNatNat 0))`).
      `if x == y` with `inlineDefs := false` yields
      `Bool.decEq (x == y) true # 0`, a pattern to simplify when lowering.
    - Do-blocks (`checkAll`) are `Except.bind`/`List.forIn'.loop` calls with
      `Monad`/`MonadExceptOf` dictionaries and `ForInStep`; M3 must recognise them.
  - **Imported decls (`Init`):** bodies are available through both `toDecl`
    and `baseExt` for ordinary defs (`List.foldl`, `List.find?`,
    `Option.map`, `List.reverse`). `@[extern]` decls (`String.length`,
    `Nat.add/sub/mul`, `Nat.decLt`, `String.append`, `Array.push`,
    `String.decEq`) have `value := .extern`, and those are exactly the runtime
    primitives. Nothing came back opaque with `level := .private`. With
    `--stage stored`, `implemented_by` decls have no entry. leanto should map
    library functions (`List.foldl`, `List.map`, `List.length`, …) to native
    ops by name, and translate bodies only for user code and the fallback.
  - Open: `simp {inlineDefs := false}` also keeps `@[inline]` library helpers
    (`Except.bind`, `bne`) as calls. If that gets in the way in M3, add a
    leanto pass that inlines a chosen set of library decls.
- Lists: plain arrays (simple interop, O(n) `x :: xs` matching) vs a persistent
  linked list in the runtime. Current plan: arrays, lower common shapes to
  native ops, revisit if needed.
- `Except` in Ruby/Python: result objects (current plan) vs idiomatic exceptions.
- Type class support beyond the fixed set: dictionary passing vs specialisation.
- How generated code reports Lean source locations in host-language stack traces.
