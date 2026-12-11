# Contracted exports: what a generated function guarantees, stated where it is called

Status: implemented for 0.7 (M0 to M3; "What changed in the implementation" at the end). Not a Spec: nothing here changes `Specs/` or the
promise. This replaces the first draft of this file, a typed local-RPC
interface. Calling generated code out of process is now a **non-goal**
(decided 2026-12-10; the reasons are below). What survives from that draft
is its third property, the contract. It is the part only leanto can supply.

## Non-goal: calling generated code out of process

The first draft proposed generated interfaces with an in-process and a
stub implementation, a JSON-RPC `serve` loop, a shell and an MCP adapter.
They are dropped, for these reasons:

- **leanto's value is the absence of a boundary.** A host written in one
  of the target languages generates the code in its own language and calls
  it directly, with its own types. A process boundary brings back the
  marshalling and deployment cost that generated source avoids.
- **The remaining callers don't need typed stubs.** A shell, an agent or a
  host in another language would be served by `leanto eval` (which needs
  Lean) or by the host's own small server over the API codecs. Both exist
  today.
- **Limits would need a supervisor process.** A per-call timeout cannot
  stop a CPU-bound call inside the same process in Python, Node, Go or
  Ruby, and Java removed `Thread.stop`. `serve` would need a supervised
  worker process, with memory limits, restarts and request queueing. That
  is a product of its own.
- **It would multiply backend code.** It adds five generated artifacts per
  language (interface, local implementation, stub, `serve`, shell) to six
  backends that already duplicate one another.

A wrapper a host writes over the API codecs is supported as it is today. An
out-of-process adapter, if ever wanted, needs its own proposal.

## The problem

Host code calls a generated function and sees its signature and one line:
`Lean: Billing.renew (Billing.lean:42)`. Nothing at the call site says:

- which specs constrain `renew`;
- whether each is **proved**, **tested only** (`@[leanto_unproved]`), or
  merely explored by a model checker;
- what a proof assumes (an assumption kit's network and storage model);
- which conditions the generated code checks on its arguments (`Fin`
  bounds, `Vector` sizes, structures' proof fields, `Nat53` range);
- that every proof is about the Lean definition, and that the generated
  code is tested against it, not proved.

`leanto summary` reports specs per module, for a PR description. It does
not report them per function, and they never reach the host code where
the function is called and reviewed. A reviewer reading a host diff, or an
agent writing host code, cannot tell a proved function from an untested
one.

## A function's contract

For each public (`@[leanto]`) function `f`, the contract is **computed**;
nothing in it is written by hand and nothing claims it. It has four parts.

1. **Checked at the call.** These are the refinements of `f`'s parameters,
   taken from the same list the generated entry checks are printed from,
   so the contract cannot name a check the code does not run.
2. **Specs.** Every `Spec.*` whose statement mentions `f`, directly or
   through a definition in a spec module (a helper predicate), with its
   status from `leanto check`: proved (and its axioms) or tested only. A
   spec is listed where it mentions a function. A spec about `step` is not
   listed for the `apply` that `step` calls.
3. **Explored** (M2). These are `@[leanto_explore]` models whose step is,
   or mentions, `f`, with their properties and the bounds a recorded run
   reached. A model is listed as explored only from such a record, never
   from the model's existence.
4. **Translation.** Always "tested against Lean (conformance vectors)". It
   says "proved" only for a function whose lowering has a translation proof
   (proposals/proofs-0.8.md, Stage 1).

The status vocabulary is fixed, and no other word is used: **proved**,
**proved under assumptions** (an assumption kit; M3), **explored within
bounds**, **tested only**, **none**. Never "verified".

## Where it appears

**The generated doc comment**, in every language, with the same text in
each (rendered once in `Backend/Common.lean`; a backend only supplies the
comment syntax):

```
Lean: `Billing.renew` (Billing.lean:42)
Contract:
  checked at the call: `acts` has at most 100 elements (Vector)
  proved: Billing.Spec.neverOvercharges (Specs/Billing.lean:12)
  tested only: Billing.Spec.idempotent (Specs/Billing.lean:20)
  The proofs are about the Lean definition; this code is tested against it.
```

Hosts commit generated code, so a weakened or removed spec shows up in the
host's own diff, next to the code that relies on it.

**`leanto contract <Module> --proofs <Module|Dir>...`** prints the same data
as JSON, or as Markdown with `--md`, for review and CI. It extends
`leanto summary` from specs per module to contracts per function.

**`--require-spec`** on `gen` and `contract` makes it an error for a public
function to have no proved spec. It is opt-in and off by default.
`--require-spec=any` also accepts tested-only specs.

## Rules

- **Opt-in, and byte-identical by default.** A contract is printed only
  when `gen` is given the proof modules (`--proofs`), because pairing
  specs with proofs needs them loaded. Without the flag, output is
  unchanged (`bin/gen-diff` byte-identical).
- **No label without a check.** Under `--proofs`, a listed spec whose proof
  is missing, `sorry`, or uses non-standard axioms fails `gen` with its
  location, as `leanto check` does. The contract never prints "missing".
- **Mentioning is not constraining.** `Spec.trivial : f = f` mentions `f`.
  The contract shows the spec and its location; judging it is the review of
  `Specs/`, which stays human-owned. A model may not add or weaken a spec
  to obtain a label.
- **The contract is not runtime checking.** Postconditions are not checked
  at run time: the proofs cover them, and the runtime only rechecks what
  the types carry.

## Tests

- **Fixture** (`Fixtures/Contract.lean` with its specs and proofs): a
  function with a proved spec, one with a tested-only spec, one with none,
  a spec mentioning two functions, a spec through a helper predicate, and
  refined parameters. The expected `leanto contract` JSON is snapshotted
  (tests/abi style), and so is the doc block in each of the six languages.
- **Refusals:** a `sorry` proof, a missing proof, and a non-standard axiom
  each fail `gen --proofs` with the location, in the errors lane.
- **No drift:** a fixture whose refinement is removed changes both the
  "checked at the call" line and the entry check.
- **Default unchanged:** `bin/gen-diff` is byte-identical without
  `--proofs`.
- **`--require-spec`:** a function without a spec fails; tested-only
  passes only with `=any`.

## Plan

1. **M0:** `leanto contract`: specs per function by mention, statuses from
   `Leanto/Specs.lean`, refinements from the entry-check list. JSON and
   Markdown.
2. **M1:** `gen --proofs`: the doc block in all six languages, from one
   renderer, and `--require-spec`.
3. **M2:** explored models. `leanto explore --record` writes a results file
   (model, properties, bounds reached, states, leanto version, source hash).
   The contract reads only a record whose hash matches. `--check` reports a
   stale record, as `leanto vectors --check` does.
4. **M3:** assumption kits: "proved under assumptions", naming the kit and
   the faults it excludes (docs/assumptions.md).
5. The translation line moves to "proved" as proofs-0.8's Stage 1 lands.
   Swift and C# (0.8 backends) get the block through `Common.lean` from
   their first milestone.

## Open questions

- **Long lists.** A function with many specs: cap the doc block at about
  five and end with "and N more (`leanto contract`)"?
- **Assumption detection.** Recognise a kit by its `Faults` hypothesis in
  the spec's statement, or have the kit declare which specs use it?
- **Helper reach.** How deep "through a definition in a spec module" goes:
  one level, or the whole spec module?

## What changed in the implementation (0.7)

M0 to M3 are implemented (Leanto/Contract.lean, Leanto/ContractData.lean,
Leanto/ExploreRecord.lean, the renderer in Leanto/Backend/Common.lean;
docs/guide.md, "Contracts"). Where the proposal said one thing and the code
does another, and why:

- **"Checked at the call" is not the list the backends print from.** The
  proposal assumed one list of entry checks (`Fin` bounds, `Vector` sizes,
  proof fields, `Nat53` range) that the contract and the generated code both
  read. There is none: the six backends generate their checks per type,
  differently, and most of those refinements are not checked at the call at
  all. A `Fin` or `Vector` *parameter* is checked by no language (the IR's
  parameters carry no refinement; only the type check runs, and the
  signature's requirement is erased into `FnDecl.requires`); a proof field of a
  structure is checked when a host builds or decodes the value (Python, Ruby,
  Java, Go, Rust), by TypeScript's entry check only for `Fin` fields, and not
  at the call in the others; a `Nat53`/`Int53` argument is range-checked by
  every language but Rust, and by TypeScript and Ruby only if the body uses
  it. Refactoring six recursive generators onto one list would change
  generated code (the default output must stay byte-identical). So:
  `Leanto.Contract.entryChecks` is the one list the contract, the doc block
  and `leanto contract` read; it lists only what a language runs, each with
  its languages (the text is the same in every language and names them); what
  is required and not checked is listed as such (`not checked at the call`);
  and `tests/contract/drift.py` generates the fixture in all six languages and
  fails if the code's checks and the list disagree, in either direction. The
  refactor that would make the backends read the list itself is open.
- **"Same text in each language" holds,** with one qualification: the
  checked line names the languages, so a reader of the Rust block learns that
  Rust does not range-check.
- **`contract` needs `--proofs`.** Without the proof modules no spec can be
  paired with its proof, so a contract without them would print `none`
  for a proved function. The command refuses instead (exit 2).
- **Helper reach (open question):** the whole spec modules' definitions and
  inductive predicates, transitively; never a `@[leanto]` function's body or a
  definition outside those modules. A function the module being generated
  itself states specs about is still not unfolded.
- **Position (new).** A spec's mention of a function is `result` (in the
  conclusion) or `assumes` (only in a hypothesis, `f x = y → …`, or a binder's
  type). Only `result` gives the function a status; `assumes` is printed as
  `assumes `f``.
- **Assumption detection (open question, M3):** computed, not declared
  (Leanto/ContractKits.lean). A *kit* is a structure named `Faults` that has a
  `Faults.spec` of its type; the kit's name is the namespace. A spec uses a kit
  if a constant of that namespace (the structure, `Faults.spec`, `Faults.le`, a
  projection) occurs in a **hypothesis position**: a `∀`/`→` domain (a hypothesis
  or a bound variable's type) in the statement or in a helper of the spec
  modules it reaches (an inductive predicate's constructors only when it is
  itself assumed; a constant only in the conclusion is a claim, not an
  assumption). The faults excluded are the `Bool` fields `whnf` reduces to
  `false` in `Faults.spec` (a field that does not reduce to a literal is listed
  as `not determined`, never as excluded). Decision changed from the earlier
  sentence of this section: the statement must *take* the kit, not merely
  mention `Faults` anywhere. Second, conservative tier: a hypothesis position
  that has a type/structure whose name or fields contain an environment word
  (`Kits.environmentWords`), a bound variable named with one, or a hypothesis
  headed by a quantified predicate, with no kit, gives `proved under
  assumptions (unresolved: ...)`. Ordinary preconditions (`0 < n`, `f x = y`,
  `Reachable s`, a hypothesis about a bound data function) do not. Known
  false negative: an environment inside the spec's own model (`Specs/Paxos.lean`,
  `Specs/Raft.lean`'s `Reachable`), or a hypothesis with no kit and no word
  (`Fixtures.ContractKits.link`); the spec is shown as it states itself. A
  function's own status is still the strongest of its constraining specs, so a
  function with a plain proved spec and a kit spec is `proved` (both listed).
  Known gap, M0's: Raft's and Paxos's `step` appear only in hypotheses
  (`Reachable`), so their specs `assume` it and the function is `none`; the kit
  shows only in the JSON of those `assumes` entries.
- **`--require-spec`:** `proved` and `proved under assumptions` satisfy it (a
  proof either way); `=any` also accepts `explored within bounds` and `tested
  only`. A spec that only assumes the function never does.
- **Long lists (open question):** five lines (specs and explorations
  together, strongest first, constraining ones before `assumes`), then `and N
  more (`leanto contract`)`.
- **Records (M2), implemented (Leanto/ExploreRecord.lean,
  tests/contract/records.sh).** `leanto explore <Module> <model> ... --record
  <file>` writes the record; `--records <file|dir>...` on `contract` and `gen
  --proofs` reads it (`--explored` is accepted as an alias). A record is read
  only if leanto's version and the hash of every source file it names (the
  model's module and the project modules it imports, transitively) match the
  current source; else it is reported (`stale: ...`) and ignored, `gen --check`
  and `contract --check` fail on it, and so does `leanto explore --check
  <file|dir>...`. Decisions: only a property that **held** is listed (a
  violated invariant, or a `reachable` property, never makes a function
  explored); the hash is FNV-1a over file bytes (a changed file, comment or
  not, makes the record stale: the safe direction; it is not a security
  hash); the attach rule is every mention in the model's declaration through
  definitions of its own module (the proposal said "step is, or mentions";
  the step field alone cannot be isolated through a helper such as `spec
  stepFn`), so a property predicate calling `f` attaches too; the test
  snapshots records generated by the lane itself, with the hash and scratch
  path removed, so the lane never compares a stored hash.
- **Review before 0.7 (decisions changed).** Three ways the contract could
  say more than the proofs, closed: (1) a kit is listed with `Faults.spec`'s
  exclusions only when the statement bounds the environment by `K.Faults`,
  `K.Faults.spec` and `K.Faults.le` alone; anything else of the namespace
  in a hypothesis (`Faults.none`, a constructor, `{ spec with … }`, a field
  condition) makes it `unresolved: kit K beyond its Faults.spec`, except
  inside an inductive predicate's constructors, where fields are read to
  define the environment (Raft's `EnvStep`); (2) position: a spec-module
  helper is read with its arguments in place (`Implies (f x = y) Q` assumes
  `f` as `f x = y → Q` does) and `¬ p` makes `p` a hypothesis; (3) `explore
  --record` refuses when Lake's trace of the build does not name the
  sources' current contents (the record would describe an older model).
  Records stay unsigned: the guide says a record is a claim to review, and
  that editing its verdicts is not detected.
- **Translation line:** "tested against Lean (conformance vectors); the proofs
  are about the Lean definition".
