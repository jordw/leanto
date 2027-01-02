# Contributing to leanto

Thanks for helping. leanto's promise is that generated code behaves exactly
like the Lean it came from, so most of this file is about keeping that
checkable.

## Setting up

You need Docker. Everything else (Lean, Node, Ruby, Python, the JDK, Go, Rust
and their checkers) is in the dev image, which `bin/dev` builds on first use
and rebuilds when `docker/` changes:

```sh
bin/dev lake build              # leanto itself (what a host project gets)
bin/dev --dev lake build        # the examples, specs, proofs and tests/fixtures/small/ (dev/)
bin/test                        # every check, lanes in parallel, the kernel's proof checks skipped
bin/test --lang ts              # build, then one lane
bin/test --verify               # every proof checked by the kernel (what CI runs)
tests/fixtures/small/check.sh go               # from the host: one language's checks (ts go rb py java rust fixtures)
```

## Repository layout

| Path | Contents |
|---|---|
| `Leanto/` | the compiler and the `leanto` command line (`Main.lean`, `Leanto/Cli/Main.lean`); `Leanto/Machine/` and `Leanto/Cli/MachinesCmd.lean` are the model checker behind `leanto check` and `leanto machines check` |
| `Leanto/Frontend/` | translation from Lean, what `leanto gen` runs through: `View.lean` says what a Lean term is to the core, `Generate.lean` writes a function's core code from that, `Functions.lean` has the steps around that (what is refused, names, bodies) and `State.lean` what the translator keeps, `Prove.lean` proves it, `Loops.lean` makes recursion a loop, `HostTwin.lean` the host twins; `Translate.lean` has the overview |
| `Leanto/Core/` | the core language: `Core.lean` (syntax, semantics, operations), `Kernel.lean`, `Lib.lean` (`Leanto.Map`, `Leanto.Set` and `Leanto.Key`), and `Strings.lean` |
| `Leanto/Verification/` | the JS model (`JS.lean`, semantics of the printed JavaScript) and the `ToJS*.lean` proofs: the `*OK` theorems prove the generated code against the core, checked by the kernel |
| `Leanto/Schema/` | `Schema.lean`: `--emit-schema`'s public interface as JSON |
| `Leanto/Backend/` | what the languages' printers and proofs share, among it `Module.lean` (what the module writers begin with), `Types.lean` (which types a file mentions), `Boundary.lean` (which functions and types have a form of their own for the host), `Docs.lean` (doc comments) and `Theorems.lean` (stating and proving a language's theorems) |
| `Leanto/Backend/<Language>/` | one folder per language (`TypeScript`, `Python`, `Ruby`, `Go`, `Java`, `Rust`): its `<Lang>Ops.lean` and `<Lang>Print.lean` (operations and printer), `<Lang>Model.lean` (what the language does), `<Lang>Tree.lean` (the plain tree, and its proof beside it), `<Lang>Syntax.lean` or `<Lang>Ast.lean` (a file's tree and how it is written), `<Lang>File.lean` and `<Lang>Text.lean` (what the names in a file's tree stand for, and proving that it is the plain tree; Python, Ruby and Java share `Backend/Dyn/`; what a value is, Go and Rust share in `Backend/Values.lean`), its shipped runtime sources, `<L>Rt*.lean` and `<L>Real.lean` (that runtime as a tree, which its files are printed from, and the proof of what it returns; TypeScript's is `RuntimeProof.lean`), and Lean models of its functions that quote them verbatim |
| `LeantoFiles/` | the runtimes and templates as text in Lean, the only place with an `include_str`: Lake doesn't see what one reads, so `lakefile.toml` names the files |
| `Leanto/Cli/` | the `leanto` commands: `Main.lean` (dispatch), `Gen.lean` (`leanto gen`; its stages are in `Gen/`: `Program.lean` translates, `Page.lean` prints and proves what it printed, `Build.lean` joins them, and `Job.lean` is what `gen` and `lint` both do; what differs between languages is in `Gen/<Language>.lean`), `ModelsCmd.lean`, `MachinesCmd.lean`, `SchemaCmd.lean`, `Scaffold.lean` (the `leanto init` scaffolding) |
| `dev/` | the Lake package for everything that is not leanto itself (examples, specs, proofs, `tests/fixtures/small/`); the root package is only `Leanto`, `LeantoFiles` and `leanto` |
| `tests/fixtures/small/` | the compiler's tests: `Samples/`, `Fixtures/`, `Ops.lean`, `Vectors.lean` and `SampleVectors.lean` (Lean's own answers), `Axioms.lean`, `Reject.lean`, and `<lang>/check.sh` for each language |
| `Examples/` | Cart, Paxos, Raft, FeatureFlags, Money, Validators and others, plus the bounded models their machines use (`Examples/Model/`) |
| `Specs/`, `Proofs/` | specifications and their proofs |
| `apps/billing/` | a realistic app built on leanto, laid out as a host repository would be, in all six languages |
| `apps/refund/`, `apps/consent/` | workflows with effects (`Leanto.Step`), and hosts for them |
| `tests/` | the lanes (`tests/lanes/`), `keys/` (the lane keys), `printer/` (a language's printer against that language's own parser), and the smaller suites the lanes run: `lean/`, `host/`, `init/`, `genout/`, `machine/` (the machine checks, their fixtures' projects and the trust and hardening suites), `links/`, `runtime-models/`, `workflows/` |
| `bin/` | `dev` (run anything in the dev container), `test`, `keys` (the lane keys that reuse earlier passes), `bump-version`, and the release scripts |
| `docs/` | the guide, and how to release |

## The bar: `bin/test`

Every change must pass `bin/test` before it is pushed. CI runs every proof
checked by the kernel (`slow.yml`) on each push to main. The `build` lane
runs first and checks:

- `lake build` of leanto and of `dev/`, including `tests/fixtures/small/` (building
  `tests.fixtures.small.Show*` writes the generated samples the language lanes check);
- `leanto check Specs proposals Proofs` (every spec proved, no `sorry`,
  standard axioms only; `proposals/` holds proposed specs not yet moved into
  the human-owned `Specs/`, see proposals/README.md) and `leanto summary` of
  the same;
- `tests/runtime-models/run.sh` (the runtime models have no `sorry` or axiom);
- the Lean-side tests in `tests/lean/*.lean`;
- relative links in tracked markdown (`tests/links/check.py`) and the release
  workflow's gates (`tests/workflows/check_release_gates.py`);
- that `leanto gen` never overwrites a file it did not write
  (`tests/genout/run.sh`) and `bin/bump-version --check`.

Then the other lanes run in parallel, each logging to `.lake/lanes/<lane>.log`:

- `ts rs java go py rb`: one language each. The operations and samples are
  generated, compiled with the language's strictest checks and run against
  Lean's own answers (`tests/fixtures/small/<lang>/check.sh`);
- `fixtures`: `tests/fixtures/small/Fixtures` generated in all six languages and compiled
  (`tests/fixtures/small/fixtures.sh`);
- `apps`: `apps/billing` in all six languages (`apps/billing/run.sh`,
  which generates the six side by side);
- `workflows`: `apps/refund` and `apps/consent`, each with its own `run.sh`;
- `host`: a host Lean project that requires leanto by path (`tests/host`) and `tests/machine/hardening`;
- `init`: `leanto init` and `init.sh` in fresh host projects (`tests/init`);
- `upgrade`: a host of the previous release upgraded by this tree's init
  (`tests/init/upgrade.sh`), under `--verify` only;
- `genout` and `models`: what `leanto gen` writes and caches (`tests/genout`), and
  the models convention (`tests/models`);
- `machines raft paxos`: the machine tests (`tests/machine`), split by measured time so they run in parallel.

`tests/fixtures/small/Axioms.lean` fails the build if a theorem the generated code rests on
uses an axiom other than Lean's standard three, and `tests/fixtures/small/Reject.lean` checks
that the kernel refuses a proof for wrong code.

### CI

**Per-push jobs stay short.** [`test.yml`](.github/workflows/test.yml), on
every push and pull request, takes about a minute: no Lean build, no dev
image, no language lanes. It runs checks that need no build: shellcheck,
that the workflows parse, and `bin/bump-version --check`.

**Long checks go in [`slow.yml`](.github/workflows/slow.yml)**, which runs on
every push to main and release-* branches and by hand
(`gh workflow run slow.yml -f what=suite`), never on the push path. Each run
is the full suite from nothing, with every proof checked, on one 16-core
machine started for that run; there is no schedule. A red run on main is fixed
with a new commit. By hand, around a release: the release rehearsal (job `release`, `what=release`: the
`bin/release` step of [docs/releasing.md](docs/releasing.md) on a fresh
runner, checking what it packs; it publishes nothing), the random-input tests and
random projects of three models (jobs `fuzz` and `projects`, `what=fuzz`) and the latest
published release installed from its real tag (job `release-tags`,
`what=release-tags`, or with `version`: `bin/verify-release`). Every job and
every step that waits on the network has a timeout, and `bin/test` stops a
lane that runs past `LEANTO_LANE_TIMEOUT` (default 30 minutes), so a hang
fails with its lane and step named. A new check that takes more than a few
seconds belongs in a lane, which runs locally and in `slow.yml`, not in
`test.yml`.

**Releases** are tag-driven: `release.yml` builds the standalone
binaries (`bin/release`), publishes them with `SHA256SUMS` only after
the preflight checks, and `bin/verify-release` installs the
published tag to check it. [docs/releasing.md](docs/releasing.md) is
the procedure.

### Lanes

`bin/test` is a dispatcher over `tests/lanes/<lane>.sh` (each file's header
says what it checks). The lanes are `build apps workflows rs java ts go py rb
fixtures host init upgrade paxos checks genout models raft machines site`. `build` runs first, alone; the others run in
parallel in one dev container and use what it generated. A lane whose inputs
passed before on this machine is reused, not run: a language lane's inputs are
the code build generated for it, so a compiler change that leaves a
language's output alone leaves its lane alone; by default the init lane's
inputs are the scaffolding only (`--verify` keys it on everything). Each logs to
`.lake/lanes/<lane>.log`; a failed lane prints its name, the step it was in,
the end of its log and the log's path.

- The `site` lane builds the demo site (`demo/`, GitHub Pages): it generates
  TypeScript from `Examples/*.lean` and `apps/billing` into `.lake/pagesgen`,
  builds the pages and runs `demo/check` (each page's script type-checks with
  `tsc` against the generated code; every built page's scripts parse and run
  against a stub DOM; README.md's bill example is what leanto writes). In
  `slow.yml` it uploads the generated tree as the `gen` artifact that
  `pages.yml` builds the site from, on a `slow.yml` run on `main`. A push
  that changes only the site reuses the last passing run's TypeScript and
  deploys at once.
- `bin/test --lang rb,py` runs build and those lanes; `--lang build` runs
  build alone.
- `bin/test --update` rewrites the committed expectations (the apps'
  `vectors/SHA256SUMS`) instead of comparing; review that diff
  before committing it.
- From the host, `tests/fixtures/small/check.sh [ts go rb py java rust fixtures]` runs one
  language's checks in the dev container, one after another.
- Scratch files go to a directory outside the repository (`mktemp -d -t
  leanto-test.XXXXXX`), removed when bin/test exits.

### Generated code

Generated code is never committed. `leanto gen` writes it; the lanes
generate into scratch directories or `.lake/`, and `apps/*/gen` and
`tests/host/gen` are git-ignored. Never edit it by hand:
change the generator (`Leanto/Frontend/`, `Leanto/Core/`, `Leanto/Backend/<Language>/`) and regenerate. The checksums of
Lean's own answers for the apps (`apps/*/vectors/SHA256SUMS`) are committed:
a toolchain bump that changes a result fails `bin/test`.

### Never hand-write an expected value

Expected values come from Lean, never from a person or a model. For the
operations and the samples, they are computed by `tests/fixtures/small/Vectors.lean` and
`tests/fixtures/small/SampleVectors.lean`, which run the Lean functions and print JSON that
each language's check compares with the generated code's results. In
`apps/*/vectors/` the same holds. If you are unsure what Lean does, `#eval`
it.

### Add a regression case

A new case goes in files of its own, so parallel branches don't conflict.

1. Write the Lean in a new `tests/fixtures/small/Fixtures/<Name>.lean` (see
   `tests/fixtures/small/Fixtures/Pricing.lean`). `tests/fixtures/small/` is a library with the glob
   `tests.fixtures.small.+` (`dev/lakefile.toml`, library `SmallFixtures`), so `lake build SmallFixtures` builds it without an
   import list.
2. To have it generated and compiled in all six languages, add it to
   `tests/fixtures/small/fixtures.sh`: its module in the `lake build` line and a `gen` call
   in the loop.
3. If the result of a function matters, not only that the code compiles, add
   the call to `tests/fixtures/small/Vectors.lean` or `tests/fixtures/small/SampleVectors.lean` so Lean
   computes the expected value and each language's check compares it. Never
   type the number yourself.
   A case of models that use each other is three folders in `tests/projects/cases/`,
   each with a `report : Nat → String`, whose answers are compared with Lean's.
4. Run `bin/test --lang fixtures` (or `tests/fixtures/small/check.sh fixtures`), and the
   language lane you touched.

### A construct leanto cannot translate

If leanto cannot translate something faithfully, it must reject it with a
location and a reason, never produce approximately-right code. A fix in
`Leanto/Frontend/` or the core beats a fix in one language's
printer or operations. `tests/fixtures/small/Reject.lean` holds the rejection case that
exists today: the kernel refuses the proof for code with two arms swapped.
Don't weaken a check, mark a spec `@[leanto_unproved]` or delete a failing
test to make things pass.

### Closing a gap

Pick an open issue. Add a minimal fixture, fix it in `Leanto/Frontend/`, `Leanto/Core/` or `Leanto/Backend/<Language>/` so
every language benefits, and say what you learned in the commit message.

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
README, passes `bin/test`, and ships as a new minor version.

## Releases

Versions are `0.MINOR.PATCH` (see [CHANGELOG.md](CHANGELOG.md#versioning)).
[docs/releasing.md](docs/releasing.md) is the procedure: a tag
`v<version>` builds and publishes the standalone binaries (no runtime
packages), and the npm launcher in `npm/leanto/` is published by hand
separately (its README lists the maintainer steps).
[`bin/bump-version`](bin/bump-version) `<version>` sets the version in every
place that names it, and `bin/bump-version --check <version>` lists what it
would change and fails when a place is missed; the `build` lane runs the
check.

## Pull requests

Keep a pull request to one change. Say in the
description what changes in generated code and why. Bug reports that show
generated code giving a different answer from Lean are the most valuable
kind: please use the "Wrong output" issue template.

## Reporting a security issue

See [SECURITY.md](SECURITY.md); please do not open a public issue.
