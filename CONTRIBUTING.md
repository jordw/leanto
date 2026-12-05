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
bin/test                    # every check, in every language (a few minutes warm)
bin/fuzz --time 600         # differential fuzzing against Lean, every language (tests/fuzz/)
```

## Repository layout

| Path | Contents |
|---|---|
| `Leanto/` | the compiler: `Lcnf.lean` (input), `IR.lean`, `Lower.lean`, `Backend/` (one file per language), `Explore/` (the explorer) |
| `Main.lean` | the `leanto` command line |
| `dev/` | the Lake package for everything below that is not leanto itself (examples, fixtures, specs, proofs, corpus, explorer); the root package is only `Leanto` and `leanto` |
| `runtime/` | the small runtime each language's generated code uses (`runtime/ts/pack.sh` builds TypeScript's as the npm package `@leanto/runtime`) |
| `Examples/` | Cart, Paxos, Raft, FeatureFlags, Money and Validators, plus explorer models (`Examples/Explore/`) |
| `Specs/`, `Proofs/` | specifications and their proofs |
| `apps/billing/` | a realistic app built on leanto, laid out as a host repository would be |
| `apps/refund/` | a workflow with effects (`Leanto.Step`) run by TypeScript, Ruby and Python hosts, and `leanto replay` of their traces |
| `Fixtures/` | test inputs, including the semantics edge cases and expected errors |
| `tests/` | generated-code snapshots and each language's test suite; `tests/vectors/` computes the expected values with Lean |
| `corpus/` | the VERINA measurement (`bin/corpus`, about 30 minutes) |
| `demo/` | the demo site: one page per example (`demo/build`) |
| `bin/` | `dev` (run anything in the dev container), `test`, `fuzz` (differential fuzzing, tests/fuzz/), `corpus`, `release` (a standalone binary and the npm runtime tarball) |
| `docs/` | design, findings, and what every primitive costs (`costs.md`) |

## The bar: `bin/test`, twice

Every change must pass `bin/test`, twice in a row (the second run catches
anything the first one wrote). It:

- builds everything, which also runs `@[leanto]`'s elaboration-time checks and
  the `#guard_msgs` expectations in `Fixtures/Unsupported.lean`;
- runs `leanto check Specs proposals Proofs` (every spec proved, no
  `sorry`, standard axioms only; `proposals/` holds proposed specs not yet
  moved into the human-owned `Specs/`, see proposals/README.md);
- compares generated code with the committed snapshots (`tests/ir`,
  `tests/errors`, `tests/<lang>/gen`, `tests/host/gen`, `apps/billing/gen`,
  `apps/refund/gen`);
- runs each language's strictest checker over the generated code and its
  tests, and the tests themselves;
- replays the conformance vectors (`tests/vectors/*.json`, computed by Lean);
- runs the Lean-side tests in `tests/lean/` (the JSON decoder, workflow
  replay);
- builds the demo site and runs [`apps/billing/run.sh`](apps/billing/run.sh)
  and [`apps/refund/run.sh`](apps/refund/run.sh).

CI runs the same `bin/test` on every push and pull request.

### Snapshots

`bin/test --update` rewrites the snapshots instead of comparing them. Review
the diff before committing it: **it is the change in generated code**, and a
reviewer reads it as such. A change to `Leanto/` that leaves every snapshot
unchanged is a refactor; one that changes them should say why in the commit
message.

### Never hand-write an expected value

Expected results come from Lean, never from a person: write a
`tests/vectors/<Name>.lean` that runs the Lean and prints JSON, and have each
language's tests replay it (see `tests/vectors/Paxos.lean` and its users).
The same holds in `apps/billing/vectors/`. If you are unsure what Lean does,
`#eval` it.

## Common changes

- **Closing a gap.** Pick one from [`corpus/REPORT.md`](corpus/REPORT.md) or
  the "Open" items in [docs/findings.md](docs/findings.md). Add a minimal case
  to `Fixtures/`, fix it in `Leanto/Lower.lean` so every backend benefits, and
  rerun `bin/corpus --only <task>` (the full corpus, `bin/corpus`, takes about
  30 minutes).
- **An unsupported construct.** If leanto cannot translate something
  faithfully, it must reject it with a location and a reason, never produce
  approximately-right code. Add the case to `Fixtures/Unsupported.lean` under
  `#guard_msgs` with the error `@[leanto]` reports.
- **Adding a language.** A backend is one file in `Leanto/Backend/` plus a
  runtime in `runtime/<lang>/`. Port the tests in `tests/ts/`, replay
  `tests/vectors/`, add a harness to `apps/billing/check/`, and add the
  language to `bin/test` and `bin/corpus`. The Ruby backend
  (`Leanto/Backend/Ruby.lean`) is the shortest to read.
- **Runtime semantics.** The runtimes in `runtime/*/` restore Lean's
  behaviour where host languages differ (docs/design.md §3.4). Any change
  needs a vector in `tests/vectors/Semantics.lean` that exercises it in all six
  languages. The backends embed the runtimes with `include_str`; `bin/test`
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
`@[leanto_unproved]`, with a docstring saying how it is tested. When specs
change, paste `leanto summary Specs proposals Proofs` into the pull request.

Use core Lean only (no Mathlib): `omega`, `simp`, `decide`, `grind`.

## Lean versions

leanto reads Lean compiler internals (LCNF), which change between Lean
releases, so **each leanto release supports exactly one Lean version**: the
one in `lean-toolchain`. `Leanto/Host.lean` refuses any other, with a message
naming the version to pin.

We aim to support each new stable Lean release within about four weeks of
its release. The [`lean-latest`](.github/workflows/lean-latest.yml) workflow
tries the newest stable Lean every week and reports whether leanto still
builds; a failure there is a porting task, not a broken `main`. A port
updates `lean-toolchain`, `leanVersion` in `Leanto/Host.lean` and the
README, passes `bin/test` and `bin/corpus`, and ships as a new minor
version.

## Releases

Versions are `0.MINOR.PATCH` (see [CHANGELOG.md](CHANGELOG.md#versioning)).
To release:

1. Set the version in `lakefile.toml`, `version` in `Leanto/Host.lean`, and
   every runtime's: `VERSION` in `runtime/ts/runtime.ts` and `"version"` in
   `runtime/ts/package.json`; `Version`/`Version_<v>` in
   `runtime/go/rt/rt.go`; `VERSION`/`VERSION_<v>` in `runtime/rs/rt.rs` and
   `runtime/java/leanto/rt/Rt.java`; `VERSION` and `require_version`'s
   `Literal` in `runtime/py/leanto_rt/__init__.py`; `VERSION` in
   `runtime/rb/lib/leanto/runtime.rb`; the version in `runtime/rs/Cargo.toml`,
   `runtime/py/pyproject.toml`, `runtime/rb/leanto-runtime.gemspec` and
   `runtime/java/pom.xml`. leanto does not build until they agree
   (`Leanto/Backend/TSPackage.lean`, `Leanto/Backend/Runtime.lean`, naming
   each line). Run `bin/test --update`: the version is in the generated
   runtimes, and `tests/runtimes` installs them at the new tag.
   Also `ref=` in `init.sh` (`tests/init/run.sh` checks it is `v<version>`),
   and point the README's quick start at `<tag>/init.sh` (no `--ref`).
2. Move the "Unreleased" entries in `CHANGELOG.md` under `## [<version>]`.
3. Merge, then push the tag `v<version>`. The
   [release workflow](.github/workflows/release.yml) builds the standalone
   binary for linux-x64, linux-arm64 and darwin-arm64 (each smoke-tested
   against `tests/host`) and publishes the release with the changelog section,
   then publishes `dist/leanto-runtime-<version>.tgz` to npm as
   `@leanto/runtime` if the repository has the secret `NPM_TOKEN` (an npm
   automation token that may publish to the `@leanto` scope; without it the
   job leaves a notice and publishes nothing). An npm version can be
   published only once: a failed npm step after a good GitHub release is
   redone with `npm publish dist/leanto-runtime-<version>.tgz --access
   public --provenance` from the release's attached tarball, not by
   retagging. The publish job also pushes the tag `runtime/go/v<version>`
   (the Go runtime module's); Cargo, pip, Bundler and JitPack use
   `v<version>` itself.

## Pull requests

Keep a pull request to one change, with its snapshot updates. Say in the
description what changes in generated code and why. Bug reports that show
generated code giving a different answer from Lean are the most valuable
kind: please use the "Wrong output" issue template.

## Reporting a security issue

See [SECURITY.md](SECURITY.md); please do not open a public issue.
