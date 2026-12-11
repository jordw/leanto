# A small rule language with solver-checked specs, beside Lean

Status: proposal, not decided (2026-12-11). Nothing here is implemented.
It answers one question: could leanto have its own small language for
business rules, whose specs a solver (Z3) proves automatically, so that
people and agents who don't write Lean proofs still get "proved for every
input"? Working name: **the rule language** (`.rule` files).

Short answer: yes, for business rules, in about 4–6 months, because
roughly half of it already exists (the IR, the six backends, the
conformance machinery, the IR evaluator). Distributed protocols (Paxos,
Raft) stay in Lean. The one serious risk is the soundness of our own
encoding into the solver; most of this note is about that.

## Why

leanto's promise has two halves: the generated code behaves like the
source, and the source is proved. The first half is leanto's own work. The
second rests on Lean, and Lean proofs are the main cost for a team
adopting leanto:

- A refund rule's spec is one line; its Lean proof is a tactic script, and
  when the rule changes, the script often breaks.
- Most business-rule specs are arithmetic over records and lists ("never
  refund more than was paid", "the total is the sum of the lines", "a
  state never goes back to `pending`"). An SMT solver proves most such
  statements with no proof script at all: this is how Dafny, which AWS
  uses for its authorization engine, works.

The rule language keeps leanto's output side unchanged and replaces only
the input side, for the code that fits it.

## Non-goals

- Replacing Lean. The Lean front end stays, with everything it supports.
  A project may use both; protocols and anything needing real
  mathematics stay in Lean.
- A general-purpose language: no I/O, no mutation visible to callers, no
  classes, no heap, no exceptions, no type classes, no dependent types.
- Proof terms. The trusted checker is Z3 plus our encoding, not a kernel.
  The contract says so (below).

## What exists already, and what is new

```
.rule source ──▶ parse, type-check ──▶ rule AST ──┬──▶ lowering ──▶ leanto IR ──▶ six backends (exists)
                                                  │                    └──▶ IR evaluator (exists)
                                                  ├──▶ verification conditions ──▶ SMT-LIB ──▶ Z3
                                                  └──▶ Lean export (a subset, mechanical)
```

| Piece | Status |
|---|---|
| Typed IR, about twenty constructs (`Leanto/IR.lean`) | exists |
| Six backends, readable output, the strictest checkers | exist |
| IR evaluator (`Leanto/IR/Eval.lean`, lane `ir`) | exists |
| Contracts (`leanto contract`, the doc block) | exist; get one new status |
| Conformance vectors, fuzzing, `bin/test` lanes | exist |
| Parser, type checker, rule AST | new |
| Lowering rule AST → IR | new, small (the IR is already the target of a harder lowering) |
| VC generation, SMT encoding, Z3 driver | new: the real work |
| Lean export | new, mechanical |
| Soundness suite | new: the other real work |

## The language subset

Small enough to encode faithfully; large enough for apps/billing and
apps/refund.

**Types.** `Bool`, `Nat`, `Int`, `String`, `UInt8`–`UInt64`, `Nat53`,
records, enums, algebraic data types (non-recursive and recursive),
`Option`, `List`, `Map K V`, `Set K`. Type parameters on data types and
functions (monomorphised before encoding). No floats in verified code (Z3's
floating-point theory is slow and not needed for money); a `Float` function
may exist but its specs are "tested only".

**Code.** Pure, total functions. `let`, `if`, `match`, recursion with a
`decreases` measure (checked), and the list/map combinators `map`,
`filter`, `foldl`, `all`, `any`, `sum`, `get`, `insert`, `remove` with
lambdas. No general higher-order values: a lambda may appear only as an
argument to a combinator (defunctionalised before encoding, below).

**Specs.**

```
record Payment { id: String, cents: Nat }
record Refund  { paymentId: String, cents: Nat }

fn refundable(p: Payment, done: List<Refund>) -> Nat
  ensures result <= p.cents
{
  let already = done.filter(r => r.paymentId == p.id).map(r => r.cents).sum()
  p.cents - already          // Nat subtraction: 0 below zero, as in Lean
}

fn applyRefund(p: Payment, done: List<Refund>, want: Nat) -> Option<Refund>
  ensures match result { Some(r) => r.cents <= refundable(p, done), None => true }
{ if want > 0 && want <= refundable(p, done) { Some(Refund { paymentId: p.id, cents: want }) } else { None } }
```

- `requires` / `ensures` on functions; `result` names the return value.
- `invariant` on records (`record Pos { n: Nat } invariant n > 0`): checked
  where a value is built, assumed where it is read. This is the rule
  language's version of Lean's proof fields, and the decoders already
  check such invariants (`Leanto.IR.Invariant`).
- `lemma` functions: ghost code with `requires`/`ensures` and a body of
  calls and `assert`s, erased before lowering. A recursive call in a
  lemma is the induction hypothesis (Dafny's approach).
- `forall x in xs: P(x)` and `exists x in xs: P(x)` over lists, sets and map
  keys; an unbounded `forall` is allowed only in lemmas.
- `machine` blocks for state machines: a state record, `init`, actions
  with guards, and `invariant`s (below).

Every spec is also executable (bounded quantifiers only, outside lemmas),
which the soundness plan relies on.

## The solver encoding

The rule: **the encoding of every construct is the IR primitive's meaning,
and the IR evaluator is the oracle that pins it** (soundness plan, item 4).
The evaluator already defines each primitive by its Lean function, so
Lean's semantics reach the solver through it.

- **Numbers.** `Nat` and `Int` are SMT `Int`, with `n >= 0` asserted for
  each `Nat`. Lean's operations exactly: `a - b` on `Nat` is
  `ite(a >= b, a - b, 0)`; `a / 0 = 0`; `a % 0 = a`; `Int` division and
  modulo use whatever rounding the IR primitive has, written once in the
  prelude and pinned by the oracle tests. `UIntN` is `Int` modulo `2^N`
  (bit-vectors only if a spec needs bit operations). `Nat53` is `Int` with
  the range asserted.
- **Records, enums, data types** are SMT algebraic datatypes. Record
  invariants become assumptions on reads and proof obligations on
  construction.
- **Lists** are an SMT datatype `nil | cons`, so they support induction.
  The combinators are recursive functions over it (below), not Z3's
  sequence theory, whose decision procedures are weaker for this use.
- **Maps** are `(Array K (Option V))`, with `Set K` as `(Array K Bool)`.
  A map's size and its key list in sorted order are separate functions with
  axioms, because SMT arrays have no size (the ordered-map rules match
  `Std.TreeMap`'s, which the backends already use).
- **Strings** support only equality, concatenation, length and comparison,
  through Z3's string theory. Anything else on strings is uninterpreted:
  specs about it are "tested only", never proved.
- **User functions** become declared SMT functions with a definitional
  axiom per function, used with **fuel**: each axiom unfolds a call at most
  `k` times (default 2) per query, so recursive definitions cannot send
  the solver into an infinite loop of instantiations. More unfolding
  comes from lemmas, not from raising the fuel.
- **Lambdas** are defunctionalised: `xs.map(r => r.cents)` becomes a
  monomorphic recursive helper `map_1(xs)` with its own axiom, so no
  higher-order logic reaches the solver.
- **Termination**: one verification condition per recursive call, that the
  `decreases` measure goes down in a well-founded order (`Nat`, or a
  lexicographic tuple).
- **Quantifiers** get triggers (patterns) inferred from their bodies.
  A quantifier with no usable trigger is an error at the spec, not a
  silent timeout.

**Outcomes.** Each verification condition is `proved` (Z3 says unsat),
`refuted` (sat, with a model), or `unknown` (timeout or `unknown`). Only
`proved` counts. A timeout is never treated as proved, and the default
timeout is fixed and recorded.

## State machines

`machine` blocks state invariants of reachable states. The proof is
inductive: `init ⇒ I` and, for each action, `I(s) ∧ guard(s, a) ⇒
I(step(s, a))`, one query each. If the invariant is not inductive, the
counterexample is a state satisfying `I` whose step breaks it; the user
strengthens the invariant. `leanto explore` keeps working on the lowered
IR (bounded exploration, for sanity and counterexamples).

This covers the workflows in apps/refund and the consent example. It does
**not** cover Paxos and Raft in practice. Their invariants quantify over
all nodes, ballots and messages, and the queries leave the fragments where
Z3 is reliable. Getting them through means either the restrictions of the
Ivy tool (a decidable logic, and a protocol rewritten to fit it) or a long
fight with triggers, as IronFleet's Dafny proofs did.

**Decision proposed: protocols stay in Lean.** The examples and their
proofs keep their Lean sources. The rule language targets business rules
and single-service workflows; the docs say which to use for which.

## What a contract says

A new status: **proved by solver** (`Z3 <version>, leanto <version>`). It
ranks with "proved" for `--require-spec`, but the label differs, because the
trusted base differs: our encoding plus Z3, not Lean's kernel. The doc
block lists the solver and the fuel used. A record of the run (VC hashes,
Z3 version, outcome) is written like an explore record, and is stale when
the source, leanto or the pinned Z3 version changes.

## Soundness test plan

A bug in the encoding prints "proved" for something false, which is worse
than no proof. So the encoding is tested as hard as the backends are, and
mostly by machine:

1. **Known-false specs must fail.** A corpus of false specs (off by one,
   wrong direction, missing case, `Nat` subtraction mistaken for `Int`,
   division by zero) must each come out `refuted`, never `proved`. It
   grows with every encoding bug found.
2. **Mutation.** For every proved spec in the fixtures and apps, mutate
   the function body (swap an operator, drop a branch, change a constant);
   a mutant that still proves is reported, and each such report is either a
   genuinely equivalent mutant (recorded) or an encoding bug.
3. **Counterexample replay.** Every `refuted` result's model is decoded
   into concrete inputs and run through the IR evaluator. The spec must
   actually fail on them. If it holds, the solver and the evaluator
   disagree about the code's meaning: an encoding bug, reported as one.
4. **Primitive oracle tests.** For each primitive and edge values (0, 1,
   2^53 ± 1, 2^64, negative numbers, division by zero, empty lists and
   maps), the evaluator computes `prim(a, b) = v`, and the solver must
   prove exactly that equation and refute `v + 1`. That pins every axiom
   in the prelude to the IR's semantics, and through the evaluator to
   Lean's.
5. **Proved specs are run.** Every spec is executable, so every proved
   spec is also checked on random vectors in the IR evaluator and in all
   six generated languages. A proved spec that fails a test is an encoding
   bug or a lowering bug, and the run says which (the evaluator places it,
   as it does today).
6. **Vacuity.** For each function, the solver must find inputs satisfying
   its `requires` (and each record invariant): an unsatisfiable
   precondition makes every `ensures` provable. A vacuous spec is an
   error.
7. **Two solvers.** In CI (not on every edit), every `proved` result is
   re-checked with cvc5. Disagreement fails the build.
8. **Lean export as a second oracle.** The rule AST also exports to Lean
   (the subset maps one to one onto Lean definitions). Lean's `#eval` then
   computes the conformance vectors, so "every expected value comes from
   Lean" still holds for rule-language code. Optionally, a spec can be
   exported as a Lean theorem statement for someone to prove by hand,
   which turns "proved by solver" into "proved" where it matters most.

Items 1–6 are required before the first release that has the status.

## Milestones

Estimates for one engineer working with agents; each ends with the lanes
green and a fixture in all six languages.

| | Scope | Estimate |
|---|---|---|
| R0 | Parser, type checker, lowering to IR, Lean export; apps/refund's rules compile, run in six languages, and pass vectors from the exported Lean. No proofs yet. | 3–5 weeks |
| R1 | VC generation for non-recursive code: arithmetic, records, enums, `Option`, `requires`/`ensures`, record invariants. Soundness items 1, 3, 4, 6. | 3–4 weeks |
| R2 | Recursion, data types, fuel, termination, lemmas. Mutation testing (item 2). | 4–6 weeks |
| R3 | Lists, maps and sets with the combinators, bounded quantifiers, defunctionalisation; executable specs (item 5). | 3–5 weeks |
| R4 | `machine` blocks and inductive invariants; the contract status, records and `--require-spec`; cvc5 (item 7). | 2–4 weeks |

Total: about 4–6 months to apps/billing and apps/refund written in the rule
language, with their specs proved by solver and the soundness suite
running in `bin/test`.

**A first step before committing to it: a two-week spike.** Write
apps/refund's rules and their current Lean specs in a throwaway subset,
encode them by hand-written generator to SMT-LIB, and see how many Z3
proves with no lemmas, how fast, and how readable a failed proof's
counterexample is. If most specs need hand lemmas, the case for the
language is much weaker, and better automation in Lean (below) wins.

## Risks

- **Encoding soundness** (above). The suite is the mitigation; it cannot
  prove the encoding correct, only make a wrong one unlikely to survive.
- **Solver brittleness.** A proof can flip to `unknown` after an unrelated
  edit or a Z3 upgrade. Mitigations: Z3 pinned per leanto release, fuel
  limits, small queries (one per obligation), and the record of each run
  so CI notices a flip rather than hiding it.
- **Two front ends to maintain.** Every IR change must keep both
  lowerings working. The rule lowering is small, but it is a second
  consumer of the IR's invariants.
- **Error messages.** A failed proof must say which `ensures`, for which
  inputs (the decoded counterexample), at which line. Without that,
  nobody will use it. Budgeted inside R1–R3, not as an afterthought.
- **Expectations.** "Proved by solver" must not be read as "proved like
  Lean". The label, the docs and the contract keep them apart.

## The alternative to weigh it against

Keep Lean as the only front end and close the usability gap there:
solver-backed tactics (`omega`, `decide`, `simp`, and SMT integrations such
as lean-auto or `grind`), proof templates for the common rule shapes, and
`leanto` commands that propose a proof skeleton per spec. It costs weeks,
not months, and keeps one trusted checker. The spike above should be run
against this alternative too: if Lean's automation proves the same refund
specs with one-line tactics, the rule language is not worth its cost.

## Not decided

- Whether to build it at all (after the spike).
- Surface syntax (shown Rust-like above; Dafny-like is the other
  candidate, since models already write Dafny well).
- Whether "proved by solver" satisfies `--require-spec` by default, or only
  with `--require-spec=solver`.
- Whether the Lean export is required (the second oracle) or optional.
