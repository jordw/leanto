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
  into `cases`, lambda-lifted where needed, and still carries types. It is the
  right input. Use the **base** phase (before monomorphisation/specialisation
  makes names unreadable) unless a spike shows otherwise.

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

### 3.3 Type mapping

| Lean | TypeScript | Python | Ruby |
|---|---|---|---|
| `structure` | `interface` (readonly) + constructor fn | `@dataclass(frozen=True, slots=True)` | `Data.define` |
| enum-like `inductive` | `"a" \| "b"` | `Literal["a","b"]` | symbols |
| tagged union | `{ tag: "x", ... }` | frozen dataclass per ctor + `Union` alias | `Data` class per ctor in a module |
| `Nat` / `Int` | `bigint` | `int` | `Integer` |
| `UInt64` etc. | `bigint` + masking | `int` + masking | `Integer` + masking |
| `Bool` / `String` | `boolean` / `string` | `bool` / `str` | `true/false` / `String` |
| `Option α` | `α \| null` (boxed if nested) | `α \| None` (boxed if nested) | `nil` (boxed if nested) |
| `Except ε α` | `rt.Result` | `rt.Ok \| rt.Err` | `Rt::Ok \| Rt::Err` |
| `List` / `Array` | `readonly T[]` | `tuple[T, ...]` | frozen `Array` |
| `HashMap` (later) | `rt.HashMap` | frozen `dict` view | frozen `Hash` |
| `match` | `switch` on tag | `match` | `case/in` |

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
  (planned) Collect.lean          decl + dependency collection
  (planned) Check.lean            subset checks → located errors
  (planned) IR.lean, IR/Json.lean Core IR + JSON serialisation
  (planned) Lower.lean            LCNF → Core IR
  (planned) Backend/{TS,Ruby,Python}.lean
Main.lean                         `leanto` CLI
Examples/                         sample domain code used by tests
runtime/{ts,rb,py}/ (planned)     runtime helpers per language
tests/ (planned)                  IR snapshots, conformance runners
docker/Dockerfile, bin/dev        dev environment (elan in Docker)
```

## 5. Development workflow

- Everything runs through Docker; nothing is installed on the host:
  `bin/dev lake build`, `bin/dev lake exe leanto list Examples.Billing`.
  The toolchain is cached in the `leanto-elan-toolchains` volume.
- When adding Node/Ruby/Python test runners, add them to the dev image (or a
  sibling image) rather than requiring host installs.
- Keep commits small and buildable. `lake build` must pass on every commit.
- Lean compiler internals (LCNF APIs) change between releases. Pin the
  toolchain; when bumping it, re-run snapshots and fix breakage in one commit.

## 6. Milestones

### M0: frontend spike + Core IR (current)
Done when `leanto dump-ir Examples.Billing` prints stable JSON IR for every
`@[leanto]` decl in `Examples/Billing.lean`, checked by snapshot tests.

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
- First backends: TypeScript, Ruby, Python, together, sharing one Core IR.
- Input is LCNF base phase (pending the M0 spike).
- Backends written in Lean; Core IR has a JSON form for debugging.
- Big integers everywhere; JSON encodes them as strings.
- Dev toolchain runs in Docker.
- Repo is private for now; no license chosen yet.

## 8. Findings and open questions
- (M0 spike) How to get LCNF for imported decls in v4.36.0. *Record answer here.*
- Lists: plain arrays (simple interop, O(n) `x :: xs` matching) vs a persistent
  linked list in the runtime. Current plan: arrays, lower common shapes to
  native ops, revisit if needed.
- `Except` in Ruby/Python: result objects (current plan) vs idiomatic exceptions.
- Type class support beyond the fixed set: dictionary passing vs specialisation.
- How generated code reports Lean source locations in host-language stack traces.
