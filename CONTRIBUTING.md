# Contributing to leanto

Thanks for helping. leanto's promise is that generated code behaves exactly
like the Lean it came from, so most of this file is about keeping that
checkable. Design and the reasoning behind it are in
[docs/design.md](docs/design.md); what was learned along the way is in
[docs/findings.md](docs/findings.md).

## Setting up

You need Docker. Everything else (Lean, Node, Ruby, Python, the JDK, Go, Rust
and their checkers) is in the dev image, which `bin/dev` builds on first use
and rebuilds when `docker/` changes:

```sh
bin/dev lake build          # leanto itself (what a host project gets)
bin/dev --dev lake build    # the examples, fixtures, specs and proofs (dev/)
bin/test                    # every check, in every language, lanes in parallel (a few minutes warm)
bin/test --stamp            # the same, then commit .verified, the stamp CI checks
bin/test --lang ts          # build, then one lane: after a change to one backend
bin/gen                     # only generate what the tests run on (bin/test does this)
bin/gen-diff main           # how generated code differs from main's
bin/fuzz --time 600         # differential fuzzing against Lean, every language (tests/fuzz/)
```

## Repository layout

| Path | Contents |
|---|---|
| `Leanto/` | the compiler: `Lower.lean` and `Lower/` (public `Meta`/`Expr` in, Core IR out), `IR.lean`, `Backend/` (one file per language, plus `Common.lean`), `Explore/` (the explorer) |
| `Main.lean`, `Leanto/Cli.lean` | the `leanto` command line (`Leanto/Cli.lean`; `Main.lean` is the `leanto` executable, `Leanto/Exe/` the one-language ones, `leanto-ts` ...) |
| `dev/` | the Lake package for everything below that is not leanto itself (examples, fixtures, specs, proofs, corpus, explorer); the root package is only `Leanto` and `leanto` |
| `runtime/` | the small runtime each language's generated code uses (`runtime/ts/pack.sh` builds TypeScript's as the npm package `@leanto/runtime`) |
| `Examples/` | Cart, Paxos, Raft, FeatureFlags, Money and Validators, plus explorer models (`Examples/Explore/`) |
| `Specs/`, `Proofs/` | specifications and their proofs |
| `apps/billing/` | a realistic app built on leanto, laid out as a host repository would be |
| `apps/refund/` | a workflow with effects (`Leanto.Step`) run by TypeScript, Ruby and Python hosts, and `leanto replay` of their traces |
| `Fixtures/` | test inputs, including the semantics edge cases and expected errors; `Fixtures/Replay/` the cases every language replays |
| `tests/` | each language's test suite, run on generated code (`tests/<lang>/gen`, written by `bin/gen`, not committed); `tests/vectors/` computes the expected values with Lean |
| `corpus/` | the VERINA measurement and the authored hard corpus (`corpus/hard/`; `bin/corpus`, about 30 minutes and about 80 respectively) |
| `demo/` | the demo site: one page per example (`demo/build`) |
| `bin/` | `dev` (run anything in the dev container), `test`, `gen` (generate the test trees), `gen-diff` (compare generated code with another revision's), `stamp` (the verification stamp, `.verified`), `fuzz` (differential fuzzing, tests/fuzz/), `corpus`, `release` (a standalone binary and the npm runtime tarball) |
| `docs/` | design, findings, and what every primitive costs (`costs.md`) |
| `audit/` | read-only reviews and their smallest reproducers ([audit/README.md](audit/README.md)); reports are outside the stamp hash, no untracked notes live there |

## The bar: `bin/test`

Every change must pass `bin/test` on a clean tree, and every pushed commit
carries the stamp that says so (`.verified`; "The verification stamp",
below): CI checks the stamp, it does not rerun the suite. `bin/test`:

- builds everything, which also runs `@[leanto]`'s elaboration-time checks and
  the `#guard_msgs` expectations in `Fixtures/Unsupported.lean`;
- runs `leanto check Specs proposals Proofs` (every spec proved, no
  `sorry`, standard axioms only; `proposals/` holds proposed specs not yet
  moved into the human-owned `Specs/`, see proposals/README.md);
- generates Fixtures in every language, the Core IR and the conformance
  vectors (`bin/gen`; none of it is committed, see below), and compares
  located errors with the committed snapshots (`tests/errors`,
  `tests/explore/*.txt`), and the public API of generated code with
  `tests/abi/*.txt` (below, "The public API snapshot");
- runs each language's strictest checker over the generated code and its
  tests, and the tests themselves;
- replays the conformance vectors (`tests/vectors/*.json`, computed by Lean
  at test time), whose checksums must match `tests/vectors/SHA256SUMS`;
- runs the Lean-side tests in `tests/lean/` (the JSON decoder, workflow
  replay);
- builds the demo site and runs [`apps/billing/run.sh`](apps/billing/run.sh)
  and [`apps/refund/run.sh`](apps/refund/run.sh).

### The verification stamp

When `bin/test` runs every lane (no `--lang`) and passes on a clean tree
(no tracked file modified, and no untracked file inside a tracked directory;
`.verified` aside), it writes `.verified`. An untracked file at a top-level
name git does not track (a personal notes file, a tool's cache dir) is allowed:
no lane reads it, because lanes read tracked files only (`git ls-files`) and
the directories the lakefiles name. A stray file under `tests/`, `docs/` or any
other tracked directory is refused, since a lane could pick it up. Ignored
files are not checked: the generated trees are regenerated, and `sync_tree`
removes what they no longer hold (`bin/stamp clean`, `tests/stamp/run.sh`):

```
tree     the input hash: the git tree of HEAD, without .verified and the prose (below)
lanes    the lanes that ran and passed
full     yes for bin/test --full
image    the dev image's ID; lean: lean-toolchain; tools: node, ruby, python, java, go, rustc
date, machine, wall    when, where (arch, cores), how long
```

Commit it: `bin/test --stamp` refuses a dirty tree up front and commits
`.verified` itself when the run passes; a plain `bin/test` writes it and
prints the `git commit` command. Committing the stamp does not change the
hash, since it is left out; nor does editing prose that no lane reads: every `*.md` and `*.svg`
file (the top-level documents, `docs/`, `proposals/*.md`, `changes/`, the
READMEs) and the `audit/` reports (`bin/stamp excluded` lists them;
`tests/stamp/run.sh`, run on every push, checks the rule). Only code is
hashed: `docs/costs.md` stays in (the checks in `tests/perf/` parse it), and
so do `templates/` (`leanto init` embeds them), `runtime/` (its READMEs ship
in the packages) and everything under `tests/`. The prose that machines
read is checked on every push without a build: `bin/changelog` and
`bin/bump-version --check`. Any other change moves the hash, including a
merge or a rebase onto a moved `main`. So whoever lands a merge
runs `bin/test --stamp` on the result, then pushes. `bin/stamp tree`
prints the hash and `bin/stamp check` does what CI does. Two branches'
stamps merge without a conflict (`merge=union` in `.gitattributes`) into a
file that `bin/stamp check` rejects, so a merge is never left with a stamp
that looks valid.

**The trust model.** A stamp is a claim by whoever ran the tests, checked
by hash, not a proof. CI checks that the claim names exactly the tree it
was pushed with and every required lane. It cannot check that the tests
really ran, or ran on an honest machine. The backstop is
[`slow.yml`](.github/workflows/slow.yml): it runs the full suite on `main`
every night and reports any stamped commit it finds failing. A stamp
produced any other way (editing `.verified`, `bin/stamp write` by hand) is
a false claim. Don't make one.

### CI

**Per-push jobs stay short.** [`test.yml`](.github/workflows/test.yml), on
every push and pull request, takes about a minute: no Lean build, no dev
image, no language lanes. It checks the stamp (`bin/stamp check`) and runs
checks that need no build: shellcheck, that the workflows parse,
`bin/changelog`, `bin/bump-version --check`. A red `test` almost always
means "run `bin/test --stamp` and push again".

**Long checks go in [`slow.yml`](.github/workflows/slow.yml)**, scheduled
and by hand (`gh workflow run slow.yml -f what=suite`), never on the push
path. Nightly: the full suite as CI jobs (a build job, then one job per
lane, `--full` but perf), the generated tree as the `gen` artifact (the
demo site, `pages.yml`, deploys from it) with its diff against the previous
night's, about 40 minutes of fuzzing from a random seed, and the Kani proofs
of the Rust runtime's arithmetic islands (job `kani`, `tests/kani/README.md`:
what is proved, what is still open, and what stays tested only). Weekly: perf,
the corpus and the hard corpus (jobs `corpus` and `corpus-hard`,
`what=corpus` and `what=corpus-hard`), the release rehearsal (job `release`,
`what=release`: the `bin/release` of [docs/releasing.md](docs/releasing.md),
step 4, on a fresh runner with no tag, checking what it packs; it publishes
nothing), and the latest published release installed from its real tag (job
`release-tags`, `what=release-tags`, or with `version`: `bin/verify-release`
in every language, skipping registry versions whose trusted publishing is not
enabled yet and failing once it is). Every job
and every step that waits on the network has a
timeout, and `bin/test` stops a lane that runs past `LEANTO_LANE_TIMEOUT`
(default 30 minutes), so a hang fails with its lane and step named. A new
check that takes more than a few seconds belongs in a lane, which runs
locally and in `slow.yml`, not in `test.yml`.

**The release install, after the tag.**
[`verify-release.yml`](.github/workflows/verify-release.yml) runs
`bin/verify-release <version> --strict` on a fresh runner, by hand only
(`gh workflow run verify-release.yml -f version=X.Y.Z`): the binary, and every
language's install from the published tag, each printing the version. It is
not a required check and nothing runs it on a schedule. Run it after a
release, with the steps in [docs/releasing.md](docs/releasing.md), step 8.

### Lanes

`bin/test` is a dispatcher over `tests/lanes/<lane>.sh` (each file's
header says what it checks). Lane `build` runs first: lake build, specs,
`tests/lean`, then what `bin/gen core` writes, in place (through the same
`tests/lanes/gen.sh`: one `leanto batch` process per module, and the vectors
only when their inputs changed), and the snapshots. Then the other lanes
run in parallel in one dev container and use those trees: `ts rb py java go
rs` (one language each), `host`, `init`, `apps` (with the demo site),
`fuzz`, `ir` (the replayed cases through the Core IR evaluator: `tests/ir/Eval.lean`,
proposals/ir-eval.md), and `runtimes` (in a second container, with no network). Each lane
logs to `.lake/lanes/<lane>.log`; a failed lane prints its name, the step it
was in, the end of its log and the log's path.

- `bin/test --lang rb,py` runs build (generating only those languages) and
  those lanes.
- `bin/test --full` adds the slow extras: lane `rbs` (the Ruby tests under
  RBS's runtime type checks), lane `perf`, billing in all six languages, and
  `go vet` and `staticcheck`. `slow.yml` runs `--full` nightly (one job
  per lane, after a build job), except perf, which it runs weekly; a `gen`
  job beside the lanes uploads the generated tree and its diff.
- Scratch files go to a directory outside the repository (`mktemp -d -t
  leanto-test.XXXXXX`), removed when bin/test exits.

### Generated code and snapshots

Generated code is never committed: `bin/gen` writes it where each
language's tests expect it (`bin/gen --list` names every path; all are in
`.gitignore`), and `bin/test` runs it first. After `bin/gen`, one language's
tests run on their own, e.g. `bin/dev node --test "tests/ts/*.test.ts"`.

**The change in generated code** is what `bin/gen-diff <rev>` prints: it
generates at `<rev>` in a git worktree and diffs that against the working
tree (`--full` for the whole diff). A change to `Leanto/` that leaves it
byte-identical (`bin/gen-diff main` exits 0) is a refactor; one that changes
it should say why in the commit message. The nightly `slow.yml` uploads
the generated tree as the `gen` artifact and writes its diffstat against
the previous night's into the job summary.

What is still committed is small and deliberate: located errors
(`tests/errors/*.txt`), the explorer's output (`tests/explore/*.txt`), the
public API of generated code (`tests/abi/*.txt`, below), apps/refund's
replay report, and the checksums of Lean's vectors
(`tests/vectors/SHA256SUMS`, `apps/*/vectors/SHA256SUMS`: a toolchain bump
that changes a result fails `bin/test`). `bin/test --update` rewrites these
instead of comparing them; review that diff before committing it. The
corpus vectors follow the `tests/vectors/` rule for their JSON: the
committed inputs are the Lean programs (`corpus/vectors/*.lean`,
`corpus/hard/vectors/*.lean`) and `bin/corpus` computes the `.json`
results from them at run time, so the JSON is not committed (it is in
`.gitignore`). There is no corpus `SHA256SUMS`: the checksums above
guard `bin/test`, which regenerates `tests/vectors/*.json` on every run,
whereas corpus vectors are regenerated only by the long corpus run
itself, whose committed `results.json`/`REPORT.md` are the record
`slow.yml` diffs.

### The public API snapshot

`tests/abi/<Module>.<lang>.txt` records what generated code shows host code,
for the modules hosts use (`Examples.Money`, `Examples.Validators`,
`Examples.Cart`, `Examples.FeatureFlags`) in every language: each module's
own declarations, with names, parameter names and types, return types, and
the fields and variants of its types, codec entry points included. Rust has
two snapshots, `<Module>.rs.txt` (parameters by value, the default) and
`<Module>.rs-borrow.txt` (`--borrow-params`).

The snapshot is read from the generated code, not from the Core IR: the Rust
ABI is chosen by the backend, so only the text it emits shows it. Each
language's tool prints its declarations where one does so exactly: `tsc
--declaration` (TypeScript), `javac -Xprint` (Java), the RBS signatures the
generator writes with Ruby's `Method#parameters` for the parameter names
(Ruby, since RBS has none). `tests/abi-print/` has the printers for the rest:
Python (its syntax tree), Go (`go/parser`, the exported declarations) and
Rust (`rs.awk`, the `pub` items). `tests/abi.sh` runs them over the trees the
build lane generates (`leanto gen <Module> --to <lang>`, one per module and
language, and `--borrow-params` for `rs-borrow`). Comments are left out (the
docstrings cite Lean's line numbers), and so are the runtimes and the `Lean`
helper modules: they are not the module's API. Nothing in a snapshot is
typed by hand.

A diff in a snapshot is a **breaking-change review item**: a host that calls
the old name or signature stops compiling or running, as the two Rust
parameter-borrowing changes in CHANGELOG.md did. Review it as that change, and give it a changelog
fragment in the **Breaking** section (Changelog, below) that tells hosts what
to do. A change that the diff shows but is not breaking (a new function, a
new field with a default) gets an `Added` fragment instead. To add a module,
queue its trees in the `build` lane (`tests/lanes/build.sh`) and run
`bin/test --update`.

### Never hand-write an expected value

Expected results come from Lean, never from a person. For a function's
result on given arguments, add a replayed case (below): one line of Lean,
checked in all six languages. For anything bigger (a simulation, a codec), write a
`tests/vectors/<Name>.lean` that runs the Lean and prints JSON, and have each
language's tests replay it (see `tests/vectors/Paxos.lean` and its users).
The same holds in `apps/billing/vectors/`. If you are unsure what Lean does,
`#eval` it.

### Add a regression case

A case is one line in a suite under `Fixtures/Replay/`:

```lean
case% isOdd (-3),
```

That is a call of a `@[leanto]` function with literal arguments. leanto
translates the suite into every language, so each language runs the same
call and encodes its result as text with `Enc` (`Fixtures/Replay.lean`).
`tests/vectors/Replay.lean` runs the suites in Lean and writes Lean's
strings to `tests/vectors/replay.json`. One runner per language
(`tests/<lang>/replay*`) checks every case against them. No per-language
code is needed, and the case's name is its source text, so a failure reads
`isOdd (-3): got false; Lean: isOdd (-3) = true`.

1. Write the function in a fixture (`Fixtures/Regress.lean`, or a module of
   its own: "A regression test or a new fixture", below).
2. Add `case% f a b,` lines to the suite that tests that fixture
   (`Fixtures/Replay/Regress.lean`, `Numbers`, `Collections`, `Semantics`).
   For a new fixture module, add a suite `Fixtures/Replay/<Name>.lean`
   (copy `Numbers.lean`) and list it in `Fixtures/Replay/All.lean` (an
   import and a `⟨"<name>", <Name>.cases⟩ ::` line; the file merges with
   `merge=union`), and map its name to the fixture module in
   `suiteModule` (tests/ir/Eval.lean), or the ir lane stops with `no module
   for suite <name>`.
3. A result of your own structure type needs an `Enc` instance next to the
   suite (see `Regress.lean`). Results whose order comes from a hash map,
   such as `HashMap.toList`, are rejected by leanto; encode `size` or
   lookups instead.
4. `bin/gen core` (or `bin/test`), then e.g. `bin/dev node --test
   tests/ts/replay.test.ts`.

Keep each list of cases to a few dozen lines: split a long suite into
sections, as `Regress.lean` does, so each module stays fast to build and lower.

What a replayed case cannot check stays in the hand-written tests of each
language: what host code sees and does, such as error types and messages,
what goes to stderr, host-side lookups and aliasing, threads, and the API's
shape (`api_shape.rs`, the codec tests).

## Common changes

- **A regression test or a new fixture.** Give it files of its own, so
  that it merges with every other branch's untouched: a module
  `Fixtures/<Name>.lean`, imported in `Fixtures.lean` (append the line; it
  merges with `merge=union`, see `.gitattributes`); if it needs Lean's
  expected values, a `tests/vectors/<Name>.lean` (every one is run); and a
  test file per language, which each runner finds by its name:
  `tests/ts/<name>.test.ts`, `tests/rb/<name>_test.rb`,
  `tests/py/<name>_test.py`, `tests/go/<name>_test.go`,
  `tests/java/<Name>Test.java`, `tests/rs/tests/<name>.rs`. Most fixtures
  need no test files at all: a replayed suite `Fixtures/Replay/<Name>.lean`
  checks results in every language ("Add a regression case", above). Then a
  changelog fragment (Changelog, below). Appending to the shared
  `Fixtures/Regress.lean` and `Fixtures/Replay/Regress.lean`,
  `Fixtures/Cases.lean` or `tests/vectors/Cases.lean` works too, but two
  branches that append next to each other conflict (an easy merge).
- **Closing a gap.** Pick one from [`corpus/REPORT.md`](corpus/REPORT.md) or
  the "Open" items in [docs/findings.md](docs/findings.md). Add a minimal case
  to `Fixtures/`, fix it in `Leanto/Lower/` so every backend benefits, and
  rerun `bin/corpus --only <task>` (the full corpus, `bin/corpus`, takes about
  30 minutes).
- **An unsupported construct.** If leanto cannot translate something
  faithfully, it must reject it with a location and a reason, never produce
  approximately-right code. Add the case to `Fixtures/Unsupported.lean` under
  `#guard_msgs` with the error `@[leanto]` reports.
- **Adding a language.** A backend is one file in `Leanto/Backend/` plus a
  runtime in `runtime/<lang>/`; it imports the shared names and codec helpers
  from `Leanto/Backend/Common.lean`, never another backend. Port the tests in `tests/ts/`, replay
  `tests/vectors/`, add a harness to `apps/billing/check/`, and add the
  language to `bin/test` and `bin/corpus`. The Ruby backend
  (`Leanto/Backend/Ruby.lean`) is the shortest to read.
- **Runtime semantics.** The runtimes in `runtime/*/` restore Lean's
  behaviour where host languages differ (docs/design.md §3.4). Any change
  needs a case in `Fixtures/Replay/Semantics.lean` that exercises it in all
  six languages. The backends embed the runtimes with `include_str`; `bin/test`
  rebuilds them when a runtime file changes.

## Specs and proofs

A spec is a `def … : Prop` in a `Spec` namespace in `Specs/`; its proof is a
theorem in `Proofs/` whose type is exactly that spec. Import a new proof file
in `Proofs/Axioms.lean`. (The Examples, Fixtures, Specs and Proofs libraries
belong to the `dev/` package, not to leanto itself, so a host project's own
`Specs/` never clashes with them.)

`leanto check Specs proposals Proofs` must pass (`bin/dev --dev lake exe
leanto --root .. check Specs proposals Proofs`, or `bin/test`). `Specs/` is
human-owned: propose a new spec in `proposals/` (proposals/README.md) and
let a person move it. A spec checked only by tests is marked
`@[leanto_unproved]`, with a docstring saying how it is tested. A proved spec
whose statement says nothing (`True`, `x = x`, `P → P`: Leanto/Vacuous.lean)
is a warning in `leanto check`, not a failure: read the warning, and fix the
statement in `proposals/` rather than leave it. When specs
change, paste `leanto summary Specs proposals Proofs` into the pull request.

Use core Lean only (no Mathlib): `omega`, `simp`, `decide`, `grind`.

## Lean versions

Lean `.olean` files and standard-library definitions vary between releases,
so **each leanto release supports one Lean version**: the one in
`lean-toolchain`. `Leanto/Host.lean` refuses any other, with a message naming
the version to pin. (leanto's frontend uses only public `Lean.Meta` / kernel
`Expr` APIs — no LCNF compiler internals — which makes porting to new Lean
releases much smaller.)

We aim to support each new stable Lean release within about four weeks of
its release. The [`lean-latest`](.github/workflows/lean-latest.yml) workflow
tries the newest stable Lean every week and reports whether leanto still
builds; a failure there is a porting task, not a broken `main`. A port
updates `lean-toolchain`, `leanVersion` in `Leanto/Host.lean` and the
README, passes `bin/test` and `bin/corpus`, and ships as a new minor
version.

## Releases

Versions are `0.MINOR.PATCH` (see [CHANGELOG.md](CHANGELOG.md#versioning)).
[docs/releasing.md](docs/releasing.md) is the procedure, step by step with
the commands: from a green `main`, through the version bump, the changelog
(`bin/changelog`), the tags and the release workflow, to installing every
runtime from the real tag. [`bin/bump-version`](bin/bump-version)
`<version>` sets the version in every place that names it (leanto, each
runtime and its manifest, `init.sh`, the docs' install snippets), and `bin/bump-version --check <version>` lists what it
would change and fails when a place is missed. leanto does not build while
the versions disagree (`Leanto/Backend/TSPackage.lean`,
`Leanto/Backend/Runtime.lean`).

## Changelog

Every change a user could notice gets an entry, but not in `CHANGELOG.md`:
add a file `changes/<slug>.md` (one per change, named after it) with its
section in front matter, in the style of CHANGELOG.md's entries:

```md
---
section: Fixed
---
- Ruby: `String.splitOn` with an empty separator looped forever; now it
  returns the whole string, as Lean does (Fixtures/SplitOn.lean).
```

`section` is `Breaking`, `Added`, `Changed`, `Fixed` or `Security`.
`bin/changelog` checks every fragment and prints the section they make. At
release, `bin/changelog <version>` writes them into `CHANGELOG.md` and
deletes them ([docs/releasing.md](docs/releasing.md), step 3). Two branches
that each add a fragment never conflict; two that each appended to
`CHANGELOG.md` always did.

## Pull requests

Keep a pull request to one change, with its snapshot updates and its
changelog fragment. Say in the description what changes in generated code
and why. Bug reports that show
generated code giving a different answer from Lean are the most valuable
kind: please use the "Wrong output" issue template.

## Reporting a security issue

See [SECURITY.md](SECURITY.md); please do not open a public issue.
