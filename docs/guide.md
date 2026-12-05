[← README](../README.md)

# Using leanto in your project

leanto is a Lake dependency of a Lean project inside your repo. Pin a
release tag (`rev = "v0.2.0"`) or a commit and bump it deliberately, since
generated code can change between versions
([CHANGELOG.md](../CHANGELOG.md#versioning) says what changed). [`apps/billing/`](../apps/billing/)
in this repo is a complete worked example (a subscription billing app with
specs, proofs, committed generated code and TypeScript and Ruby host code),
and `tests/host/` a minimal one; `bin/test` runs both.

## Quick start: `leanto init`

In your project's root:

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/main/init.sh | sh -s -- --ref main
```

(after a release: `…/leanto/<tag>/init.sh | sh`, which requires that
release). [`init.sh`](../init.sh) only bootstraps, and is short enough to
read first:

1. if `lake` is not on your `PATH` (or in `~/.elan/bin`), it offers to
   install [elan](https://github.com/leanprover/elan), Lean's version
   manager, into `~/.elan` (no sudo; `--yes` answers for you);
2. it writes `logic/lean-toolchain` (Lean v4.36.0) and a `logic/lakefile.toml`
   that requires leanto at the script's release (`--ref <tag|commit>`, or
   `--leanto-path <dir>` for a local checkout). It refuses to replace a
   toolchain naming another Lean, or a lakefile that does not require
   leanto, without `--force`;
3. it runs `lake exe leanto init` in `logic/` with all your options. The
   first time, Lake downloads Lean and builds leanto (a few minutes).

`leanto init` does the rest. It works without the script too, if you have
Lean: run the [release binary](#running-leanto)'s
`leanto init` in your project's root (it writes `lean-toolchain` and
`lakefile.toml` itself), or `lake exe leanto init` in a Lean project that
already requires leanto. It writes:

| File | What |
|---|---|
| `logic/lean-toolchain`, `logic/lakefile.toml` | the Lean project (a lakefile with only the `[[require]]` gets the libraries added) |
| `logic/Logic.lean` | the root module, with a small example: a `@[leanto]` structure and functions |
| `logic/Specs/Logic.lean`, `logic/Proofs/Logic.lean` | two promises about the example, and their proofs |
| `logic/.gitignore` | `.lake` |
| `package.json` (TypeScript) | scripts `logic:gen` (build, then generate) and `logic:check` (`leanto check Specs Proofs`); the rest of the file is left as it was |
| `bin/logic` (other languages) | `bin/logic gen`, `bin/logic check` |
| `.gitattributes` | the output directory marked `linguist-generated` |
| `.github/workflows/logic.yml` | CI: every promise proved, generated code current (the appendix's step 7) |
| `AGENTS.md`, `CLAUDE.md` | a block for coding agents, between `<!-- leanto:begin … -->` and `<!-- leanto:end -->` markers, appended to what is there |

Then it builds, generates and runs `leanto check`, and prints what to do
next. Run it again whenever you like: files that already hold what it
would write are left alone, files that differ are kept and listed (with
`--force` it replaces them, and the agents block between its markers), and
text it adds to your files is added once.

| Option | Default, or what it does |
|---|---|
| `--lang ts\|rb\|py\|go\|rs\|java` | from `package.json`, `Gemfile`, `pyproject.toml`/`setup.py`/`requirements.txt`, `go.mod`, `Cargo.toml`, `pom.xml`/`build.gradle`, in that order |
| `--out <dir>` | `src/logic` (ts), `lib/logic` (rb), `logic_gen` (py), `gen/logic` (go, rs), `src/main/java` (java) |
| `--dir <dir>` | `logic` |
| `--name <Module>` | `Logic` |
| `--ts-imports ts\|js\|bare` | from `tsconfig.json`: `js` for `nodenext`/`node16`, `bare` for `bundler` or none set, `ts` with `allowImportingTsExtensions` or no tsconfig ([typescript.md](typescript.md#import-style-and-tsconfig)) |
| `--no-build` | skip the build, generate and check at the end |
| `--force` | replace files that differ (by default they are kept) |

The template files are in [`templates/`](../templates/) (built into
leanto). The rest of this guide is what `init` set up, in detail; the
[appendix](#appendix-setting-up-by-hand) does the same by hand.

## Running leanto

`lake exe leanto <command>` in `logic/` (what the scripts `init` writes run), or

**Without Lake: the standalone binary.** Each
[release](https://github.com/jordw/leanto/releases) has it for linux-x64,
linux-arm64 and darwin-arm64. `bin/release` builds
`dist/leanto-<version>-<os>-<arch>.tar.gz` (`bin/leanto`, statically linked;
in the dev container this is `linux-<arch>`, and `bin/release --native` builds
for your own machine with your elan). It saves building the command in each
checkout; it still needs the Lean toolchain installed (it reads Init, Std
and Lean's `.olean` files from it) and the host project built with `lake
build` (the project still requires leanto's library for `@[leanto]`, at the
binary's version). Run it in `logic/` or with `--root`:

```sh
leanto --root logic gen Billing --to rb --out app/logic/generated
leanto --version        # leanto 0.2.0 (Lean 4.36.0)
```

It finds the project's build output (`.lake/build/lib/lean`, and that of each
package in `lake-manifest.json`) and the toolchain (`LEAN_SYSROOT`, or `lean
--print-prefix` run in the project, so elan honours its `lean-toolchain`),
and refuses a project whose `lean-toolchain` names another Lean version.

## Commands

`leanto gen <Module> --to ts|rb|py|java|go|rs --out <dir>` writes one file
(or package) per Lean module plus a small runtime. In every language it also
writes JSON codecs for your types (docs/design.md §3.5); `--no-codecs`
leaves them out. `--runtime package` imports the runtime installed from
this repository instead of writing it ([Install the runtime](#install-the-runtime)). The other commands:

| Command | What it does |
|---|---|
| `leanto list <Module>` | the declarations tagged `@[leanto]` |
| `leanto dump-ir <Module>` | the intermediate representation, as JSON |
| `leanto-explore <model> <query>` | bounded exploration of an example model (`leanto-explore list`; a separate executable) |
| `leanto check Specs Proofs` | every `Spec.*` has a proof, none uses `sorry` or a non-standard axiom (exit 1 otherwise) |
| `leanto summary Specs Proofs` | the specs as Markdown for a PR description: statement, docstring, assumptions, proof status, axioms |

## Install the runtime

By default the runtime is a file written next to the generated code
(`runtime.ts`, `runtime.rb`, `leanto_rt.py`, `leanto/rt/`, `rt/`,
`src/rt.rs`): nothing to install. With `leanto gen … --runtime package`
leanto writes no runtime and the code imports one installed as a package,
so several generated trees (two `gen` roots, or two projects in one app)
share one runtime: one `DecodeError`, one map type, one copy of the code.
Every runtime installs straight from this public repository at the release
tag `v<version>`, with no registry account (the forms for leanto 0.2.0;
the version is always leanto's own):

| `--to` | install the runtime | generated code imports |
|---|---|---|
| `ts` | `npm install --save-exact https://github.com/jordw/leanto/releases/download/v0.2.0/leanto-runtime-0.2.0.tgz` (the release's tarball of `@leanto/runtime`) | `@leanto/runtime` |
| `go` | `go get github.com/jordw/leanto/runtime/go@v0.2.0` (or `go mod tidy`: the generated `go.mod` already requires it; Go fetches the tag `runtime/go/v0.2.0`) | `github.com/jordw/leanto/runtime/go/rt` |
| `rs` | nothing: the generated `Cargo.toml` has `leanto-rt = { git = "https://github.com/jordw/leanto", tag = "v0.2.0", default-features = false }`, and its `bigint` feature turns on the runtime's | `pub use leanto_rt as rt;` (host code: `<crate>::rt`) |
| `py` | `pip install "leanto-runtime @ git+https://github.com/jordw/leanto@v0.2.0#subdirectory=runtime/py"` (the same line in `requirements.txt` or `pyproject.toml` dependencies) | `import leanto_rt as rt` (typed: `py.typed`) |
| `rb` | Gemfile: `gem "leanto-runtime", git: "https://github.com/jordw/leanto", tag: "v0.2.0", glob: "runtime/rb/*.gemspec"` | `require "leanto/runtime"` |
| `java` | JitPack: repository `https://jitpack.io`, dependency `com.github.jordw.leanto:leanto-runtime:v0.2.0` (Gradle: `implementation("com.github.jordw.leanto:leanto-runtime:v0.2.0")`) | `leanto.rt.*` from the jar (Java 21+) |

The runtime's helpers are leanto's internals and change between versions,
so generated code needs the runtime of exactly the leanto version that
generated it: pin the tag (never a branch), and regenerate and bump it in
one change. Each language checks it: code naming another version fails to
compile (`rt.Version_0_2_0` in Go, `rt::VERSION_0_2_0` in Rust,
`Rt.VERSION_0_2_0` in Java; `tsc` and pyright reject the
`requireVersion("0.2.0")`/`require_version("0.2.0")` call, whose parameter
is typed with the installed version) and, where nothing compiles it, to load
(TypeScript, Python, Ruby), naming both versions.

`--runtime file` stays the default: no install step, no network, and the
runtime cannot get out of step with the code. `--ts-runtime` is another name
for `--runtime` with `--to ts`.

**Availability.** The package layout is new after 0.2.0: the tag `v0.2.0`
predates it, so these installs work from the first release that includes
it (the forms above with that version). Until then, build from a checkout
(`bin/release` writes the npm tarball; the other forms take a local path or
`file://` URL in place of the GitHub one). Registries (npm, crates.io, PyPI,
RubyGems, Maven Central, a Go vanity path) are future work: the names are
`@leanto/runtime`, `leanto-rt`, `leanto-runtime` and
`com.github.jordw.leanto:leanto-runtime`. [`tests/runtimes/`](../tests/runtimes/)
installs every runtime this way from a local copy of the repository, offline,
and runs two generated trees on it; [`tests/npm/`](../tests/npm/) does the
same for TypeScript.

## What gets generated

Tag the types and functions your app calls with `@[leanto]`: they are the
generated API. leanto follows their dependencies (your own functions and
the parts of Lean's standard library they use) and generates those too, as
private code:

| You write | Checked in your editor | Generated | Host code can use it |
|---|---|---|---|
| `@[leanto] def f` | yes | yes | yes |
| `@[leanto private] def g` | yes | when something generated uses it | no |
| `def h` (untagged), used by a generated function | no | yes | no |
| `def k` (untagged), used by nothing generated | no | no | no |
| `private def` (Lean's own), tagged or used | as tagged | yes | no |

A type that appears in a public function's parameters or result, or in a
field of a public type, is public too, so your app can build and read the
values it passes and gets back. JSON codecs are generated for public types.

`@[leanto private]` is for a helper you want checked as you write it
without making it part of the API.

"Private" is as private as each language allows while other generated files
can still use it:

| Language | A private declaration used only in its own file | Used by another generated file |
|---|---|---|
| TypeScript | not `export`ed (types: `/** @internal */ export`) | `/** @internal */ export` |
| Rust | `pub(crate)` | `pub(crate)` |
| Go | unexported (lowercase) | exported (Go has no package-to-package privacy) |
| Java | `private` | package-private, or `public` across packages |
| Python | `_`-prefixed, left out of `__all__` | left out of `__all__` |
| Ruby | `private_constant` / `private_class_method` | public |

Everything leanto generates from Lean's own library goes into one file:
`Lean.ts`, `lean.rb`, `lean.py`, `lean/Lean.java`, package `lean` in Go,
module `lean` in Rust.

## Errors in your editor

`@[leanto]` also checks the declaration while Lean elaborates it, so an
unsupported construct shows up as an error in your editor (and fails
`lake build`) at the attribute, with the message `leanto gen` would give:

```
Fixtures/Unsupported.lean:39:2: error: `Option` of `Option Nat` is not supported yet: generated code represents `none` as `null`, so the nesting would collapse
  in `Fixtures.Unsupported.nested`
```

`set_option leanto.check.warn true` reports warnings instead;
`set_option leanto.check false` turns the check off.

## Proving things about your code

The code leanto translates is ordinary Lean, so proofs about it are ordinary
Lean proofs. One thing that trips people up: a definition with a `let` in it.

```lean
def clampHalf (n : Nat) : Nat :=
  let half := n / 2
  if half > 10 then half else n
```

After `unfold clampHalf` the goal still has the `let` (shown as `have half :=
…`), and `split` reports that it cannot find an `if` to split. Use
`simp only [clampHalf]`, which substitutes the `let` as it unfolds, and then
`split`; or case on the condition directly:

```lean
example (n : Nat) : clampHalf n ≥ n / 2 := by
  simp only [clampHalf]
  split <;> omega

example (n : Nat) : clampHalf n ≥ n / 2 := by
  unfold clampHalf
  by_cases h : n / 2 > 10 <;> simp [h] <;> omega
```

The generated code is the same either way: leanto translates the `let` as a
local variable.

## Appendix: setting up by hand

What `leanto init` does, step by step.

**1. A Lean project in your repo.** For example, as in
[design.md §2](design.md#2-how-it-is-used-target-experience):

```
my-app/
  logic/                    # the Lean project
    lean-toolchain          # leanprover/lean4:v4.36.0
    lakefile.toml
    lake-manifest.json      # written by Lake; commit it
    Billing.lean            # root module: imports the others
    Billing/Refund.lean
  app/logic/generated/      # generated Ruby, committed
  app/javascript/logic/     # generated TypeScript, committed
```

**2. Pin Lean v4.36.0.** `logic/lean-toolchain` must say
`leanprover/lean4:v4.36.0`. leanto reads Lean compiler internals that change
between releases, so it supports exactly the version it was written for; with
any other, building leanto fails with an error naming the version to pin.
Each leanto release supports one Lean version, and new stable Lean releases
are followed within about four weeks
([CONTRIBUTING.md](../CONTRIBUTING.md#lean-versions)).

**3. Require leanto.** In `logic/lakefile.toml`:

```toml
name = "logic"
defaultTargets = ["Billing"]

[[require]]
name = "leanto"
git = "https://github.com/jordw/leanto.git"
rev = "v0.2.0"   # a release tag, or a commit

[[lean_lib]]
name = "Billing"
```

or in `logic/lakefile.lean`:

```lean
import Lake
open Lake DSL

package logic

require leanto from git "https://github.com/jordw/leanto.git" @ "v0.2.0"

@[default_target]
lean_lib Billing
```

**4. Tag and build.** `import Leanto`, tag the types and functions to export
with `@[leanto]` (their dependencies follow), then run `lake build` in
`logic/`. This builds leanto's library (about half a minute the first time)
but none of leanto's examples, tests or corpus.

```lean
import Leanto

namespace Billing

@[leanto] structure LineItem where
  sku : String
  unitCents : Nat
  qty : Nat

@[leanto] def subtotal (items : List LineItem) : Nat :=
  items.foldl (fun acc i => acc + i.unitCents * i.qty) 0
```

**5. Generate**, from `logic/` (the first `lake exe leanto` builds the
command, about a minute):

```sh
lake exe leanto list Billing                                  # what is tagged
lake exe leanto gen Billing --to rb --out ../app/logic/generated
lake exe leanto gen Billing --to ts --out ../app/javascript/logic
```

| `--to` | writes into `--out` |
|---|---|
| `ts` | one `.ts` file per Lean module (`Billing/Refund.ts`) and `runtime.ts` |
| `rb` | one `.rb` file per module (`billing/refund.rb`, `module Billing::Refund`) and `runtime.rb` |
| `py` | a package (`billing/refund.py`, `__init__.py`, `py.typed`) and `leanto_rt.py` |
| `java` | `billing/Refund.java`-style sources and the runtime package `leanto/rt/` |
| `go` | a Go module (`go.mod`, one package per module, runtime package `rt`); `--module <path>` sets its path (default `leanto.gen`) |
| `rs` | a Cargo crate (`Cargo.toml`, `src/lib.rs`, `src/rt.rs`) |

With `--runtime package`, every language leaves the runtime out and imports the installed one ([Install the runtime](#install-the-runtime)).

Each run writes the code reachable from its root module, plus the runtime.
That can include one `Lean` module, with the functions from Lean's library
and leanto's helpers that the code uses and that are more than one expression
(smaller ones are written out where they are used). Use one root module (one that imports the others) per
output directory.

**6. Commit the generated code**, runtime included. The runtime is a small
file written next to the code, so there is no package to install (unless
you choose `--runtime package`: [Install the runtime](#install-the-runtime)). Files
start with `@generated`; mark the directories as generated (e.g.
`.gitattributes`: `app/logic/generated/** linguist-generated`) and never edit
them by hand. `gen` records what it wrote in `<out>/.leanto-files` (commit
it too) and on the next run removes the files it wrote before but no longer
generates; files it did not write are left alone. A `bin/logic` script:

```sh
#!/bin/sh
# bin/logic: regenerate the code generated from logic/
set -eu
cd "$(dirname "$0")/../logic"
lake build
lake exe leanto gen Billing --to rb --out ../app/logic/generated
lake exe leanto gen Billing --to ts --out ../app/javascript/logic
```

**7. Check it in CI**: regenerate and fail if anything changed.

```yaml
# .github/workflows/logic.yml
name: logic
on: [push, pull_request]
jobs:
  generated-code-is-current:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - name: Install elan (lean-toolchain picks the Lean version)
        run: |
          curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
            | sh -s -- -y --default-toolchain none
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
      - uses: actions/cache@v4
        with:
          path: logic/.lake
          key: lake-${{ hashFiles('logic/lean-toolchain', 'logic/lake-manifest.json') }}
      - run: bin/logic
      - name: Generated code matches logic/
        run: |
          git add -A -N app/logic/generated app/javascript/logic
          git diff --exit-code -- app/logic/generated app/javascript/logic
```
