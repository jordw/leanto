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
bin/dev lake build              # leanto itself (what a host project gets)
bin/dev --dev lake build        # the examples, specs, proofs and Small/ (dev/)
bin/test                        # every check, lanes in parallel
bin/test --stamp                # the same, then commit .verified, the stamp CI checks
bin/test --lang ts              # build, then one lane
Small/check.sh go               # from the host: one language's checks (ts go rb py java rust fixtures)
```

## Repository layout

| Path | Contents |
|---|---|
| `Leanto/` | the compiler and the `leanto` command line (`Main.lean`, `Leanto/Cli.lean`) |
| `Leanto/Small/` | what `leanto gen` runs. `Translate.lean` turns each Lean function into a core (`Core.lean`); `<Lang>Ops.lean` and `<Lang>Print.lean` give each language's operations and printer; `ToJS*.lean` and the `*OK` theorems prove the generated code against the core, checked by the kernel; `Json.lean` and `JsonText.lean` are the codecs, `Workflow.lean` the workflows, `Lib.lean` `Leanto.Map`, `Leanto.Set` and `Leanto.Key` |
| `Leanto/Runtime/` | Lean models of each language's runtime; they quote `runtime/` verbatim |
| `runtime/` | the reference runtimes the models quote; `tests/runtime-quotes/run.sh` checks the quotes are current |
| `dev/` | the Lake package for everything that is not leanto itself (examples, specs, proofs, `Small/`, the explorer); the root package is only `Leanto` and `leanto` |
| `Small/` | the compiler's tests: `Samples/`, `Fixtures/`, `Ops.lean`, `Vectors.lean` and `SampleVectors.lean` (Lean's own answers), `Axioms.lean`, `Reject.lean`, and `<lang>/check.sh` for each language |
| `Examples/` | Cart, Paxos, Raft, FeatureFlags, Money, Validators and others, plus explorer models (`Examples/Explore/`) |
| `Specs/`, `Proofs/` | specifications and their proofs |
| `apps/billing/` | a realistic app built on leanto, laid out as a host repository would be, in all six languages |
| `apps/refund/`, `apps/consent/` | workflows with effects (`Leanto.Step`) and `leanto replay` of their hosts' traces |
| `tests/` | the lanes (`tests/lanes/`), the stamp check, and the smaller suites the lanes run: `lean/`, `host/`, `init/`, `explore/`, `genout/`, `hardening/`, `links/`, `runtime-quotes/`, `workflows/` |
| `bin/` | `dev` (run anything in the dev container), `test`, `stamp` (the verification stamp, `.verified`), `changelog`, `bump-version`, and the release scripts |
| `docs/` | design, findings, limitations and the guides |
| `audit/` | read-only reviews and their smallest reproducers ([audit/README.md](audit/README.md)); reports are outside the stamp hash, no untracked notes live there |

## The bar: `bin/test`

Every change must pass `bin/test` on a clean tree, and every pushed commit
carries the stamp that says so (`.verified`; "The verification stamp",
below): CI checks the stamp, it does not rerun the suite. The `build` lane
runs first and checks:

- `lake build` of leanto and of `dev/`, including `Small/` (building
  `Small.Show*` writes the generated samples the language lanes check);
- `leanto check Specs proposals Proofs` (every spec proved, no `sorry`,
  standard axioms only; `proposals/` holds proposed specs not yet moved into
  the human-owned `Specs/`, see proposals/README.md) and `leanto summary` of
  the same;
- `tests/runtime-quotes/run.sh` (the runtime models have no `sorry` or axiom,
  and every quote of `runtime/` is current);
- the Lean-side tests in `tests/lean/*.lean`;
- relative links in tracked markdown (`tests/links/check.py`) and the release
  workflow's gates (`tests/workflows/check_release_gates.py`);
- that `leanto gen` never overwrites a file it did not write
  (`tests/genout/run.sh`) and `bin/bump-version --check`.

Then the other lanes run in parallel, each logging to `.lake/lanes/<lane>.log`:

- `ts rs java go py rb`: one language each. The operations and samples are
  generated, compiled with the language's strictest checks and run against
  Lean's own answers (`Small/<lang>/check.sh`);
- `fixtures`: `Small/Fixtures` generated in all six languages and compiled
  (`Small/fixtures.sh`);
- `apps`: `apps/billing` in all six languages (`apps/billing/run.sh`,
  which generates the six side by side);
- `workflows`: `apps/refund` and `apps/consent`, each with its own `run.sh`;
- `host`: bounded exploration (`tests/explore`), a host Lean project that
  requires leanto by path (`tests/host`) and `tests/hardening`;
- `init`: `leanto init` and `init.sh` in fresh host projects (`tests/init`).

`Small/Axioms.lean` fails the build if a theorem the generated code rests on
uses an axiom other than Lean's standard three, and `Small/Reject.lean` checks
that the kernel refuses a proof for wrong code.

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
full     yes for bin/test --full (it adds no lanes now)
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
hashed: `docs/costs.md` stays in, and so do `templates/` (`leanto init`
embeds them), `runtime/` (its READMEs ship in the packages) and everything
under `tests/`. The prose that machines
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
lane). Weekly: the release rehearsal (job `release`, `what=release`: the
`bin/release` step of [docs/releasing.md](docs/releasing.md) on a fresh
runner, checking what it packs; it publishes nothing) and the latest
published release installed from its real tag (job `release-tags`,
`what=release-tags`, or with `version`: `bin/verify-release`). Every job and
every step that waits on the network has a timeout, and `bin/test` stops a
lane that runs past `LEANTO_LANE_TIMEOUT` (default 30 minutes), so a hang
fails with its lane and step named. A new check that takes more than a few
seconds belongs in a lane, which runs locally and in `slow.yml`, not in
`test.yml`.

**The release pipeline is being rewritten for 0.8.** `bin/release`,
`release.yml`, `verify-release.yml` and `bin/verify-release` still refer to
the `bin/gen` of the old compiler, which is gone, so they do not work as
they stand. [docs/releasing.md](docs/releasing.md) describes the old
procedure.

### Lanes

`bin/test` is a dispatcher over `tests/lanes/<lane>.sh` (each file's header
says what it checks). The lanes are `build apps workflows rs java ts go py rb
fixtures host init` (`bin/stamp lanes`). `build` runs first, alone; the others run in
parallel in one dev container and use what it generated. Each logs to
`.lake/lanes/<lane>.log`; a failed lane prints its name, the step it was in,
the end of its log and the log's path.

- `bin/test --lang rb,py` runs build and those lanes; `--lang build` runs
  build alone.
- `bin/test --update` rewrites the committed expectations (`tests/explore/*.txt`
  and the apps' `vectors/SHA256SUMS`) instead of comparing; review that diff
  before committing it.
- From the host, `Small/check.sh [ts go rb py java rust fixtures]` runs one
  language's checks in the dev container, one after another.
- Scratch files go to a directory outside the repository (`mktemp -d -t
  leanto-test.XXXXXX`), removed when bin/test exits.

### Generated code

Generated code is never committed. `leanto gen` writes it; the lanes
generate into scratch directories or `.lake/`, and `apps/*/gen` and
`tests/host/gen` are git-ignored. Never edit it by hand:
change the generator (`Leanto/Small/`) and regenerate. The checksums of
Lean's own answers for the apps (`apps/*/vectors/SHA256SUMS`) are committed:
a toolchain bump that changes a result fails `bin/test`.

### Never hand-write an expected value

Expected values come from Lean, never from a person or a model. For the
operations and the samples, they are computed by `Small/Vectors.lean` and
`Small/SampleVectors.lean`, which run the Lean functions and print JSON that
each language's check compares with the generated code's results. In
`apps/*/vectors/` the same holds. If you are unsure what Lean does, `#eval`
it.

### Add a regression case

A new case goes in files of its own, so parallel branches don't conflict.

1. Write the Lean in a new `Small/Fixtures/<Name>.lean` (see
   `Small/Fixtures/Pricing.lean`). `Small/` is a library with the glob
   `Small.+` (`dev/lakefile.toml`), so `lake build Small` builds it without an
   import list.
2. To have it generated and compiled in all six languages, add it to
   `Small/fixtures.sh`: its module in the `lake build` line and a `gen` call
   in the loop. A module that should be generated without codecs follows
   `Names`.
3. If the result of a function matters, not only that the code compiles, add
   the call to `Small/Vectors.lean` or `Small/SampleVectors.lean` so Lean
   computes the expected value and each language's check compares it. Never
   type the number yourself.
4. Run `bin/test --lang fixtures` (or `Small/check.sh fixtures`), and the
   language lane you touched.
5. Add a changelog fragment (Changelog, below).

### A construct leanto cannot translate

If leanto cannot translate something faithfully, it must reject it with a
location and a reason, never produce approximately-right code. A fix in
`Leanto/Small/Translate.lean` or the core beats a fix in one language's
printer or operations. `Small/Reject.lean` holds the rejection case that
exists today: the kernel refuses the proof for code with two arms swapped.
Don't weaken a check, mark a spec `@[leanto_unproved]` or delete a failing
test to make things pass.

### Closing a gap

Pick one from the "Open" items in [docs/findings.md](docs/findings.md) or
[docs/limitations.md](docs/limitations.md). Add a minimal fixture, fix it in
`Leanto/Small/` so every language benefits, and record what you learned as a
dated entry in `docs/findings.md`.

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
[docs/releasing.md](docs/releasing.md) is the procedure for the old
pipeline. **The release pipeline (`bin/release`, `release.yml`,
`verify-release.yml`, `bin/verify-release`) still refers to the deleted
`bin/gen` and will be rewritten for 0.8**; until then do not rely on it.
[`bin/bump-version`](bin/bump-version) `<version>` sets the version in every
place that names it, and `bin/bump-version --check <version>` lists what it
would change and fails when a place is missed; the `build` lane runs the
check.

## Changelog

Every change a user could notice gets an entry, but not in `CHANGELOG.md`:
add a file `changes/<slug>.md` (one per change, named after it) with its
section in front matter, in the style of CHANGELOG.md's entries:

```md
---
section: Fixed
---
- Ruby: `String.splitOn` with an empty separator looped forever; now it
  returns the whole string, as Lean does (Small/Fixtures/SplitOn.lean).
```

`section` is `Breaking`, `Added`, `Changed`, `Fixed` or `Security`.
`bin/changelog` checks every fragment and prints the section they make. At
release, `bin/changelog <version>` writes them into `CHANGELOG.md` and
deletes them ([docs/releasing.md](docs/releasing.md), step 3). Two branches
that each add a fragment never conflict; two that each appended to
`CHANGELOG.md` always did.

## Pull requests

Keep a pull request to one change, with its changelog fragment. Say in the
description what changes in generated code and why. Bug reports that show
generated code giving a different answer from Lean are the most valuable
kind: please use the "Wrong output" issue template.

## Reporting a security issue

See [SECURITY.md](SECURITY.md); please do not open a public issue.
