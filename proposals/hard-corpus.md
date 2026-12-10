# The hard corpus: larger programs that look like business logic

Status: design, built with the 0.7 work (agent brief "hard corpus").
Not a Spec: nothing here changes `Specs/` or the promise. It adds a second
measurement next to VERINA (corpus/README.md), chosen to find gaps rather
than to score.

## Why

VERINA (164 runnable tasks) is saturated: every runnable program is correct
in all six languages and in the IR evaluator. Its functions are 5-40 lines
over lists, integers and strings. The programs a host actually ships are
larger: several records and enums, maps, folds over records, rounding
rules, state machines, parsers, and workflows with effects. This corpus
writes such programs, in the same way VERINA's are measured, so that a
failure is a gap in leanto and not a judgement about the programs.

## Layout

```
corpus/hard/
  CorpusHard/<Domain>/<Program>.lean   one module per program (200-1000 lines), authored
  vectors/<Program>.lean               Lean program: one JSON object, entry name -> cases
  vectors/<id>.json                    per task: Lean's results (the evaluator's input)
  manifest.json                        per task (see below)
  results.json, REPORT.md             the runner's and report's outputs (own files)
```

- The Lean library is `CorpusHard` in the dev package (dev/lakefile.toml,
  `srcDir = "../corpus/hard"`, `globs = ["CorpusHard.+"]`). Like `Corpus`,
  it is not a default target and not imported by anything else, so
  `lake build`, `bin/test` and the snapshots do not see it. `bin/dev --dev
  lake build CorpusHard` builds it.
- A **program** is a group of modules (`modules` in `programs.json`). A
  module is the unit leanto refuses: one construct it cannot lower fails
  the whole module, so a program whose modules all lower measures every
  entry, and a refused construct is isolated in a module of its own
  (`refused`), where it blocks only its own entries. Helper types that an
  entry uses are reached as dependencies, as they would be in a host.
  Only entry points are tagged `@[leanto]`.
- A **task** is one entry point: `{id, name, module, ...}`. Several tasks
  share one program module. The corpus measures tasks, because that is the
  unit the harnesses and the IR evaluator replay.
- Names: a program's entries and helpers live in a namespace named after
  the program (`Prorate.run`), so two programs never clash in one
  environment (the evaluator imports each task's module alone, but the
  dump-ir and gen names must stay unique in a host).

## How it reuses the VERINA pipeline

The same steps, the same cache, the same checkers, the same harnesses, the
same evaluator; the runner takes `--set hard` and reads the hard paths:

| step | VERINA (default) | `--set hard` |
|---|---|---|
| manifest | `corpus/manifest.json` | `corpus/hard/manifest.json` |
| Lean's results | `corpus/vectors/<id>.lean` (an array) | `corpus/hard/vectors/<Program>.lean` (an object per program; split per task into `corpus/hard/vectors/<id>.json`) |
| module | `Corpus.Verina.<id>` | the task's `module`, `CorpusHard.<Domain>.<Program>` |
| results, report | `corpus/results.json`, `corpus/REPORT.md` | `corpus/hard/results.json`, `corpus/hard/REPORT.md` |
| shards | `.lake/corpus-shards/` | `.lake/corpus-hard-shards/` |
| cache | `.lake/corpus-cache/` (shared; keys include the module file) | the same directory: keys are content-addressed, so the two sets never collide |

`bin/corpus --set hard` builds `CorpusHard`, runs `corpus/run.mjs --set
hard` and `corpus/report.mjs --set hard`. `bin/corpus` without the flag is
unchanged. `--shard I/N`, `--merge`, `--no-cache`, `--only` and `--jobs`
mean the same as for VERINA. The numbers are kept apart by their paths: the
VERINA results and REPORT are never written by a hard run.

Changing `run.mjs`, `cache.mjs` or a lakefile changes every cache key, so
the first VERINA rerun after this change measures everything again. The
results of that rerun are the same (the VERINA paths and logic are
unchanged); only the time differs.

### What changes for a task whose harness cannot replay it

The harnesses decode what the VERINA corpus uses: `Nat`, `Int`, `UIntN`,
`Bool`, `String`, `Char`, `Float`, `List`, `Array`, `Option`, pairs. A task
with a structure, an enum, a `Std.HashMap`, an `Except` or a `TreeMap` in
its signature is not replayed. For VERINA, such a task was skipped before
any language was generated. For the hard set that would hide the checkers
on exactly the code this corpus exists to test, so:

- every program is generated and type-checked in every language (the
  checkers run on the whole module's tree, once per task: the tree is the
  same for every task of one program, and the check's verdict is cached by
  the tree's hash);
- a task whose entry the harness cannot decode gets
  `{status: "skip", reason: "harness: <type>", check: "clean" | "fail"}`:
  a checker failure is still `fail (check)`;
- the IR evaluator refuses such a task the same way it refuses a user type
  (`not run`, with the reason), as it does for VERINA.

So a task's behaviour is measured when its signature uses only the
harness's types, and its checkers always are. The report counts both.

## Provenance and licences

Each manifest entry has `provenance`: `"authored"` (written for this
corpus, by the agent, from the domain descriptions in the brief, not copied
from any project) or `"ported"` (adapted from another project's code, with
`source` (URL and commit) and `license`, and only Apache-2.0, MIT or BSD;
nothing else is ported). The first set is all `authored`. A ported program
would add its `source`, `license` and the upstream's notice file next to it.

## Domains

At least one program per domain, and the set's size is 20 programs:

1. billing and proration (day counts, rounding rules, credits);
2. invoices (tax tables, discount stacking, per-line vs per-total rounding);
3. dunning schedule (dates, overdue states);
4. inventory ledger (receipts, issues, adjustments, negative-balance checks);
5. reservations (lots, FIFO allocation, expiry);
6. order state machine with an audit trail (illegal transitions as `Except`);
7. ticket SLA state machine (clock, escalation);
8. role-based permission evaluation (inheritance, deny overrides);
9. attribute policy evaluation (an expression tree, recursive evaluation);
10. recurring events (day-of-week, monthly and weekly rules);
11. shift assignment (constraints, greedy with a fold);
12. business days (holidays in a `HashSet`, a calendar fold);
13. CSV-like line parser (quoting, error positions);
14. config validator (sections, ranges, collected errors);
15. expression tokenizer and parser (Pratt, `Except`);
16. onboarding workflow (`Leanto.Step`, retries, a timer);
17. dispatch workflow (`Leanto.Step`, an approval response);
18. tariff table (`HashMap` zones, weight brackets in a `TreeMap`);
19. currency conversion (minor units per currency, cross rates);
20. allocation of an amount across parties (largest remainder, invariants).

## Decisions and alternatives

- **One task per entry point, programs as modules.** Alternative: one task
  per program with several functions. Rejected: the runner, the cache keys
  and the evaluator all take one function per task; one task per entry keeps
  them unchanged.
- **Check the whole module, per task.** Alternative: check once per
  program. Rejected for now: the runner is per task, and the check's cache
  key (the tree's hash) makes repeats free once one task has run.
- **Hand-picked inputs, Lean's results.** Alternative: `leanto vectors`.
  Its slice 1 draws structures and enums, but refuses pairs, `Except`,
  `Char`, `Float`, `HashMap` and `TreeMap` (proposals/vectors.md), and the
  entries here use those; its draws would also miss the boundaries the
  domains need. The expected values come from Lean either way (`Corpus.enc`
  of the call, as VERINA's vectors do). The inputs are chosen by the author
  for the cases a domain must get right (boundaries, rounding ties, empty
  lists, rejected transitions); each vector file says which.
- **No new encoding for user types.** Alternative: a JSON codec for
  structures in the harnesses and in `Corpus/Enc.lean`. That is the next
  measurement gap (below), not part of this change, because it is six
  harnesses' worth of codec work.

## Expected outcomes and what the report must say

The report gives, per language, the outcome counts (pass, fail by kind,
skip by reason), the IR evaluator's counts, and the gaps ranked by how many
programs they block, each with a minimal repro and a guessed root cause (in
the style of corpus/rootcauses.json). A refusal with a located reason is an
acceptable outcome and is reported as one. A wrong result or a checker
failure is a bug to report, not to fix here.

## Not in scope

- Fixing lowering or a backend (the brief's rule: report, with a repro).
- Adding the hard set to `bin/test` or to a nightly job before its failures
  are triaged. `slow.yml` may run it later.
- Timing: the full set is several times the VERINA's per-task cost (each
  task type-checks its module in six languages); see the report's `seconds`.

## As built (groups and sizes)

The set has 18 programs and 221 tasks (`programs.json`, regenerated by
`manifest.mjs`). A task names its own module, so refused modules have
their own tasks and vector program is absent for them (`vectors: null`).

- All 20 domains are covered, by 18 programs: domains 1-3 share the
  billing programs (Prorate, Invoice with Dunning, DunningLog), domains 4-5
  share the Ledger program, and domains 7-8 are separate programs
  (Ticket, Rbac). Of the 18, 16 have at least one lowering module; 2 are
  refusal probes (DunningLog, Valuation), counted because they are measured.
- Group sizes (lines of Lean, all modules of the program):
  Prorate 222; Invoice 313 (Invoice, Dunning); Ledger 276 (Ledger,
  ValuationKeys, Reserve); Order 223; Ticket 290 (Ticket, TicketWire);
  Rbac 168 (Rbac, RbacMatch); Abac 220; Calendar 336 (Recur, RecurWeekly,
  Business); Shifts 156; Csv 152; Config 262 (Config, ConfigRanges); Expr
  165; Onboarding 191; Dispatch 253 (Dispatch, DispatchRules); Rates 316
  (Tariff, TariffMax, Currency); Allocate 142; DunningLog 66 and Valuation
  32 (refusal probes).
- The 200-line rule is not met by 6 programs: Rbac 168, Shifts 156, Csv
  152, Expr 165, Onboarding 191, Allocate 142. They are below the lower
  bound and are reported as such; no content was padded to reach it.
- The vector program of a group imports only its lowering modules.
  Entries of a refused module have no Lean results and are measured as
  refused (`not lowered`), so their checkers are not run.
