[← README](../README.md)

# Using leanto in your project

leanto is a Lake dependency of a Lean project inside your repo. Pin a
release tag (`rev = "v0.6.0"`) or a commit and bump it deliberately, since
generated code can change between versions
([CHANGELOG.md](../CHANGELOG.md#versioning) says what changed). [`apps/billing/`](../apps/billing/)
in this repo is a complete worked example (a subscription billing app with
specs, proofs, committed generated code and TypeScript and Ruby host code),
and `tests/host/` a minimal one; `bin/test` runs both.

## Quick start: `leanto init`

In your project's root:

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.6.0/init.sh | sh
```

(`…/leanto/<tag>/init.sh | sh` requires that release; for the
development version use `…/main/init.sh | sh -s -- --ref main`). [`init.sh`](../init.sh) only bootstraps, and is short enough to
read first:

1. if `lake` is not on your `PATH` (or in `~/.elan/bin`), it offers to
   install [elan](https://github.com/leanprover/elan), Lean's version
   manager, into `~/.elan` (no sudo; `--yes` answers for you);
2. it writes `logic/lean-toolchain` (Lean v4.36.0) and a `logic/lakefile.toml`
   that requires leanto at the script's release (`--ref <tag|branch|commit>`,
   or `--leanto-path <dir>` for a local checkout, written as a path relative
   to `lakefile.toml`: it builds on any machine with the same layout (a
   checkout beside the project, say), and a lakefile with an absolute path
   draws a warning, since other machines and CI cannot build it). A branch
   is pinned to the commit it names now (`--ref main` writes `rev = "<that commit>"`, with a
   comment), so a later `lake update` never moves leanto by itself: to
   update, run `init.sh --ref main` again in a new checkout, or put a newer
   tag or commit in `rev` and run `lake update leanto` in `logic/`. It
   refuses to replace a toolchain naming another Lean, or a lakefile that
   does not require leanto, without `--force`;
3. it runs `lake exe leanto-init` in `logic/` with all your options: `leanto
   init` without any backend, so the first build is small. The scripts it
   writes run `leanto-<lang>` (`leanto-ts`, `leanto-rb`, ...): leanto with
   your language's backend only. The first time, Lake downloads Lean and
   builds leanto and that one backend (a few minutes).

`leanto init` does the rest. It works without the script too, if you have
Lean: run the [release binary](#running-leanto)'s
`leanto init` in your project's root (it writes `lean-toolchain` and
`lakefile.toml` itself), or `lake exe leanto-init` in a Lean project that
already requires leanto. It writes:

| File | What |
|---|---|
| `logic/lean-toolchain`, `logic/lakefile.toml` | the Lean project (a lakefile with only the `[[require]]` gets the libraries added) |
| `logic/Logic.lean` | the root module, with a small example: a `@[leanto]` structure and functions |
| `logic/Specs/Logic.lean`, `logic/Proofs/Logic.lean` | two promises about the example, and their proofs |
| `logic/.gitignore` | `.lake` |
| `logic/.leanto-init.json` | the options you gave, and what init wrote (below); commit it |
| `package.json` (TypeScript) | scripts `logic:gen` (build the rules, then generate), `logic:check` (build everything, then `leanto check Specs Proofs`) and `logic:eval` ([golden tests](#golden-tests-expected-values-from-lean)); the rest of the file is left as it was |
| `bin/logic` (other languages) | `bin/logic gen`, `bin/logic check`, `bin/logic eval` |
| `.gitattributes` | the output directory marked `linguist-generated` |
| `.github/workflows/logic.yml` | CI: every promise proved, generated code current (the appendix's step 7) |
| `AGENTS.md`, `CLAUDE.md` | a block for coding agents, between `<!-- leanto:begin … -->` and `<!-- leanto:end -->` markers, appended to what is there |
| your linter's configuration, if you have one | the output excluded: eslint flat config (`{ ignores: ["src/logic/"] }`, or `.eslintignore` beside an `.eslintrc`), `.rubocop.yml` (`AllCops: Exclude`) and `Steepfile` (`signature "lib/logic/sig"`, `ignore "lib/logic"`), ruff (`extend-exclude`, in `ruff.toml` or pyproject.toml's `[tool.ruff]` when it names ruff). The generated Go passes `go vet`, staticcheck and golangci-lint's defaults, so Go needs nothing |
| `pom.xml` or `build.gradle` (Java) | the output added as a source root: `build-helper-maven-plugin`'s `add-source`, or `sourceSets["main"].java.srcDir(...)` |

Then it builds, generates and runs `leanto check`, and prints what to do
next, with your module's names and import path. `gen` builds only the
rules (`lake build Logic`), so a proof you are still fixing never stops you
regenerating; `check` (and CI) build the specs and proofs too.

**Running it again.** Run it whenever you like. Two kinds of files:

- yours: `Logic.lean`, `Specs/`, `Proofs/`. Init creates them when they
  are missing and never replaces them, not even with `--force`;
- leanto's: everything else. A file of leanto's that still holds what init
  wrote last (`logic/.leanto-init.json` keeps its hash) is brought up to
  date; one you changed is kept and listed, and `--force` replaces it. Text
  init added to your files (a `.gitattributes` line, a linter exclude,
  `package.json`'s scripts) is added once, and replaced when it changes.

Init remembers the options you gave (in `logic/.leanto-init.json`): a later
run without them keeps them. So `init --out <new dir>` moves the output
everywhere at once: `bin/logic` (or the scripts), CI, the agents block,
`.gitattributes` and the linter excludes. Delete the old output directory
yourself, then regenerate.

| Option | Default, or what it does |
|---|---|
| `--lang ts\|rb\|py\|go\|rs\|java` | from `package.json`, `Gemfile`, `pyproject.toml`/`setup.py`/`requirements.txt`, `go.mod`, `Cargo.toml`, `pom.xml`/`build.gradle`, in that order |
| `--out <dir>` | `src/logic` (ts), `lib/logic` (rb), `logic_gen` (py; in a src layout `src/<package>/logic_gen`), `gen/logic` (go, rs), `src/generated/java` (java) |
| `--dir <dir>` | `logic` |
| `--name <Module>` | `Logic` |
| `--go-module <path>` | Go: a module of its own with this path (a `go.mod` in `--out`, which your module then requires and replaces). Without it, when the host has a `go.mod`, the generated packages are part of the host's module: `leanto gen --module <its module path>/<out> --no-go-mod`, so `go build ./...` and `go vet ./...` cover them ([Go layout](#go-layout)) |
| `--package <prefix>` | Java: the generated packages' prefix (`com.acme.logic`, `com.acme.lean`, `com.acme.leanto.rt`); default: `pom.xml`'s `groupId` or `build.gradle`'s `group` ([Java layout](#java-layout)) |
| `--ts-imports ts\|js\|bare` | from `tsconfig.json`: `js` for `nodenext`/`node16`, `bare` for `bundler` or none set, `ts` with `allowImportingTsExtensions` or `rewriteRelativeImportExtensions`, or with no tsconfig, when init writes one that allows them ([typescript.md](typescript.md#import-style-and-tsconfig)) |
| `--no-build` | skip the build, generate and check at the end |
| `--force` | replace leanto's files you changed (never your Lean sources, specs or proofs) |

### Go layout

In a Go project (one with a `go.mod`), `init` generates into your own
module: with `module example.com/shop` in `go.mod` and the default
`--out gen/logic`, `bin/logic gen` runs `leanto gen Logic --to go --out
../gen/logic --module example.com/shop/gen/logic --no-go-mod`, and your code
imports `example.com/shop/gen/logic/logic` (the runtime is
`example.com/shop/gen/logic/rt`). There is no second `go.mod`, no
`replace`, `go install …@latest` works, and `./...` holds the generated
packages. The generated code needs `go 1.23` or later in `go.mod`; `init`
says when yours is older. With `--go-module <path>` (`--go-module logic`
is the layout of leanto 0.6.0 and earlier) the code is a module of its own
in `gen/logic/`, which your module requires with `go mod edit
-require=logic@v0.0.0 -replace=logic=./gen/logic`. Without a `go.mod`,
`init` writes that layout with the module path `logic`.

### Python layout

In a src layout (`src/<package>/__init__.py`, as `uv init --package` makes
it), `init` generates inside your package, `src/<package>/logic_gen`, so
that the installed package and its console scripts import it: `from
<package>.logic_gen.logic import ...` (the generated code imports itself
relatively). The package is pyproject.toml's project name, or the only one
in `src/`. Otherwise it generates `logic_gen/` at the root.

### Java layout

`init` generates into `src/generated/java`, a source root of its own:
`src/main/java` stays yours, and `.gitattributes`, CI and the agents block
mark only the generated one. It adds that root to the build: to `pom.xml`,
`build-helper-maven-plugin` (`add-source`, phase `generate-sources`); to
`build.gradle`, `sourceSets["main"].java.srcDir("src/generated/java")`. With
`pom.xml`'s `groupId` `com.acme`, the packages are `com.acme.logic` (your
rules), `com.acme.lean` (Lean's library) and `com.acme.leanto.rt` (the
runtime), so that two generated libraries never share a package
([Several Java libraries in one application](#several-java-libraries-in-one-application)).
`--package` chooses another prefix.

The template files are in [`templates/`](../templates/) (built into
leanto). The rest of this guide is what `init` set up, in detail; the
[appendix](#appendix-setting-up-by-hand) does the same by hand.

## Running leanto

`lake exe leanto <command>` in `logic/`, or `lake exe leanto-<lang>
<command>` (`leanto-ts`, `leanto-rb`, `leanto-py`, `leanto-go`, `leanto-rs`,
`leanto-java`: every command, `gen` for that language only; what the scripts
`init` writes run, since it builds one backend instead of six), or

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
leanto --version        # leanto 0.6.0 (Lean 4.36.0)
```

It finds the project's build output (`.lake/build/lib/lean`, and that of each
package in `lake-manifest.json`) and the toolchain (`LEAN_SYSROOT`, or `lean
--print-prefix` run in the project with `ELAN_TOOLCHAIN` set to
`leanprover/lean4:v4.36.0`, so elan runs exactly that Lean and never one a
`lean-toolchain` file names), and refuses a project whose `lean-toolchain`
names anything else: `leanprover/lean4:v4.36.0`, `leanprover/lean4:4.36.0`,
`v4.36.0` and `4.36.0` are accepted, `someone/lean4:v4.36.0` (a toolchain
elan would download from someone else's GitHub releases) is not.

## Supported versions

What the generated code (and its runtime) needs, for each `--to`:

| `--to` | Needs | Where it is stated |
|---|---|---|
| `ts` | Node 18+; tsconfig `"target": "es2020"` or later | `engines` in runtime/ts/package.json; [typescript.md](typescript.md) |
| `py` | Python 3.12+ (older ones get an `ImportError` on import) | the generated `__init__.py`; `requires-python` in runtime/py/pyproject.toml; [python.md](python.md) |
| `rb` | Ruby 3.2+ | `required_ruby_version` in runtime/rb/leanto-runtime.gemspec; [ruby.md](ruby.md) |
| `go` | Go 1.23+ | `go 1.23` in the generated `go.mod`; [go.md](go.md) |
| `rs` | Rust 1.88+ | `rust-version = "1.88"` in the generated `Cargo.toml` |
| `java` | Java 21+ (generated code and the runtime jar) | `--release 21` in runtime/java/pom.xml; [java.md](java.md) |

leanto itself needs exactly Lean v4.36.0 (above).

## Commands

`leanto gen <Module> --to ts|rb|py|java|go|rs --out <dir>` writes one file
(or package) per Lean module plus a small runtime. Generated Python needs
Python 3.12 or later (it uses `type` aliases and `class C[T]`; importing it
on an older Python raises an `ImportError` saying so). In every language it also
writes JSON codecs for your types (docs/design.md §3.5); `--no-codecs`
leaves them out. `--runtime package` imports the runtime installed from
this repository instead of writing it ([Install the runtime](#install-the-runtime)).
Two modules that would get one file (names that differ only in case or
underscores, docs/limitations.md) are an error, before anything is
written.

For Ruby it also writes `sig/` (RBS signatures of the generated modules and
`sig/runtime.rbs`, for `rbs`/Steep), and takes `--rb-namespace A::B`, which
nests every generated module in a module of yours: needed when a Lean root
module is named like one of Ruby's (`Comparable`, `Set`, `Data`), which
leanto otherwise refuses. `@[leanto]` functions check their arguments, and
structures check their fields when host code builds them, inside lists,
options and maps too ([Ruby: values the host makes](#ruby-values-the-host-makes)):
a value Lean would not accept raises `Leanto::Rt::InvalidValueError` (an
ArgumentError). Ruby methods keep Lean's `?` and `!` (`valid?`), and `'`
becomes `_prime`; of two functions with one snake-case name (`countBelow`,
`CountBelow`), the second keeps its Lean name (a private helper gets a
number instead, `count_below_2`). [ruby.md](ruby.md) has the whole Ruby API. `leanto gen Billing` also
writes `billing.rb`, which requires every generated file.

The other commands:

| Command | What it does |
|---|---|
| `leanto list <Module>` | the declarations tagged `@[leanto]` |
| `leanto dump-ir <Module>` | the intermediate representation, as JSON |
| `leanto explore <Module> [<model>] [query]` | bounded exhaustive exploration of your own state machine (below) |
| `leanto check Specs Proofs` | every `Spec.*` has a proof, none uses `sorry` or a non-standard axiom (exit 1 otherwise) |
| `leanto summary Specs Proofs` | the specs as Markdown for a PR description: statement, docstring, assumptions, proof status, axioms |
| `leanto eval <Module> <expr> [<file.json>\|-]...` | the value of `<expr>` (a Lean term, `<Module>`'s namespace open) applied to arguments read from the files (`-`: standard input), printed as one line of JSON in the generated codecs' format; [golden tests](#golden-tests-expected-values-from-lean) |
| `leanto replay <trace.json>...` | run traces a host recorded through the Lean workflow they name; the first step that differs, with a JSON diff (exit 1), or that they agree (exit 0); [workflows.md](workflows.md) |

For a coding agent working in your repository, [agents.md](agents.md) is a
`CLAUDE.md` snippet: edit the Lean, not the generated code, and these
commands.

## Exploring your own state machines

Before you prove something about a state machine (or instead of it), you
can have leanto try every run of it within small bounds and show you the
shortest one that breaks a property. Write the model as a
`Leanto.Explore.Spec` and tag it `@[leanto_explore]`:

```lean
import Leanto.Explore

namespace Shop.Stock

structure Config where
  /-- units in stock at the start -/
  stock : Nat := 3
  /-- concurrent orders -/
  orders : Nat := 2
  /-- units each order wants -/
  qty : Nat := 2

inductive Phase where
  | waiting | checked | shipped | rejected
  deriving BEq, Hashable, Repr

structure State where
  stock : Nat
  sold : Nat
  orders : List Phase
  deriving BEq, Hashable, Repr

inductive Action where
  | check (order : Nat)
  | take (order : Nat)
  deriving Repr

/-- orders checked, then taken, concurrently -/
@[leanto_explore] def orders (cfg : Config) : Leanto.Explore.Spec State Action where
  init := [{ stock := cfg.stock, sold := 0, orders := List.replicate cfg.orders .waiting }]
  actions s := s.orders.zipIdx.flatMap fun (p, i) =>
    match p with
    | .waiting => [.check i]
    | .checked => [.take i]
    | _ => []
  step s
    | .check i => { s with orders := s.orders.set i (if s.stock ≥ cfg.qty then .checked else .rejected) }
    | .take i => { stock := s.stock - cfg.qty, sold := s.sold + cfg.qty, orders := s.orders.set i .shipped }
  properties := [
    .invariant "noOversell" (fun s => s.sold ≤ cfg.stock) "never sells more units than were in stock",
    .transition "soldGrows" (fun s _ s' => s.sold ≤ s'.sold) "units sold are never returned",
    .reachable "someShipped" (fun s => s.orders.contains .shipped) "an order can ship"]
```

- `init` are the initial states, `actions s` the actions enabled in `s`
  (a finite list: this is where the bounds live), `step` the state after one.
- `.invariant` properties must hold in every reachable state,
  `.transition` ones (`s`, the action, `s'`) on every step, and
  `.reachable` ones in some reachable state: if none is reached, the model
  or its bounds cannot do what they should and the invariants hold
  vacuously, and `check` fails.
- The state type needs `BEq` and `Hashable` (states are deduplicated by
  64-bit fingerprint, or exactly with `--exact`), and `Repr` for the
  printed trace unless you give `showState` (and `showAction`). A structure
  prints one field per line, and a trace shows only the fields each step
  changed.
- A configuration structure of `Nat` fields with defaults (`Config` above)
  becomes the model's command-line bounds, documented by the fields'
  docstrings. Without one, the declaration is just a `Spec State Action`.
- `canon` maps a state to a representative of its symmetry class (for
  example, interchangeable clients sorted), so equivalent states are
  explored once. `--no-symmetry` ignores it, to check that the answer is
  the same.

Then, after `lake build` (`tests/host/Shop/Stock.lean` in leanto's
repository is this model with more properties and a fixed version):

```sh
lake exe leanto explore Shop.Stock                    # the module's models, bounds, properties
lake exe leanto explore Shop.Stock orders             # check every property (exit 1 if one fails)
lake exe leanto explore Shop.Stock orders --orders 3 --stock 5 violates noOversell
lake exe leanto explore Shop.Stock.orders scenario "check 0" "check 1" "take 0"
```

```
orders (stock 3, orders 2, qty 2): check
FAILED: 1 of 3 properties
  FAIL invariant noOversell: violated after 4 steps
  ok   transition soldGrows: holds on every reachable run
  ok   reachable someShipped: reached after 2 steps
shortest run violating noOversell (4 steps):
  0. init
       stock := 3
       sold := 0
       orders := [waiting, waiting]
  1. check 0
       orders := [checked, waiting]
  2. check 1
       orders := [checked, checked]
  3. take 0
       stock := 1
       sold := 2
       orders := [shipped, checked]
  4. take 1
       stock := 0
       sold := 4
       orders := [shipped, shipped]
11 states, 23 transitions, depth 4; stopped at the first match
```

The queries are `check` (the default), `violates P` and `witness P` (the
shortest run breaking, or reaching, one property), `differ P Q` (the
shortest run one property allows and the other forbids), `scenario
ACTION...` (is this sequence of actions possible, and which properties hold
along it) and `explore` (just count the reachable states). The limits are
`--depth D`, `--max-states M` and `--timeout SECONDS`; the last line says
whether every reachable state was explored or a limit stopped the search.
`--json` prints the answer as JSON. Finding no violation proves nothing
beyond the bounds explored; it is a reason to write the proof, not a
substitute for it.

`leanto explore` runs your model in Lean's interpreter, about 30 times
slower than compiled code: fine for thousands of states, slow for
millions. For a big model, compile the same command line into an
executable of your project:

```lean
-- ShopExplore.lean, with [[lean_exe]] name = "shop-explore", root = "ShopExplore"
import Leanto.Explore
import Shop.Stock

def main (args : List String) : IO UInt32 :=
  Leanto.Explore.Cli.main "shop-explore" leanto_explore_models% args
```

`lake exe shop-explore orders --orders 3` then prints the same as `lake
exe leanto explore Shop.Stock orders --orders 3`. `tests/host/` in leanto's
repository has both, and leanto's own Paxos and Raft models
(`Examples/Explore/`) are written the same way.

## Install the runtime

By default the runtime is a file written next to the generated code
(`runtime.ts`, `runtime.rb`, `leanto_rt.py`, `leanto/rt/`, `rt/`,
`src/rt.rs`): nothing to install. With `leanto gen … --runtime package`
leanto writes no runtime and the code imports one installed as a package,
so several generated trees (two `gen` roots, or two projects in one app)
share one runtime: one `DecodeError`, one map type, one copy of the code.
Every runtime installs straight from this public repository at the release
tag `v<version>`, with no registry account (the forms for leanto 0.6.0;
the version is always leanto's own):

| `--to` | install the runtime | generated code imports |
|---|---|---|
| `ts` | `npm install --save-exact @leanto/runtime@0.6.0` (published on npm at every leanto release; the release's tarball `https://github.com/jordw/leanto/releases/download/v0.6.0/leanto-runtime-0.6.0.tgz` works too) | `@leanto/runtime` |
| `go` | `go get github.com/jordw/leanto/runtime/go@v0.6.0` (or `go mod tidy`: the generated `go.mod` already requires it; Go fetches the tag `runtime/go/v0.6.0`) | `github.com/jordw/leanto/runtime/go/rt` |
| `rs` | nothing: the generated `Cargo.toml` has `leanto-rt = { git = "https://github.com/jordw/leanto", tag = "v0.6.0", default-features = false }` (with `features = ["bigint"]` when the code uses `Nat` or `Int`) | `pub use leanto_rt as rt;` (host code: `<crate>::rt`) |
| `py` | `pip install "leanto-runtime @ git+https://github.com/jordw/leanto@v0.6.0#subdirectory=runtime/py"` (the same line in `requirements.txt` or `pyproject.toml` dependencies) | `import leanto_rt as rt` (typed: `py.typed`; Python 3.12+) |
| `rb` | Gemfile: `gem "leanto-runtime", git: "https://github.com/jordw/leanto", tag: "v0.6.0", glob: "runtime/rb/*.gemspec"` | `require "leanto/runtime"` |
| `java` | JitPack: repository `https://jitpack.io`, dependency `com.github.jordw:leanto:v0.6.0` (Gradle: `implementation("com.github.jordw:leanto:v0.6.0")`) | `leanto.rt.*` from the jar (Java 21+) |

The runtime's helpers are leanto's internals and change between versions,
so generated code needs the runtime of exactly the leanto version that
generated it: pin the tag (never a branch), and regenerate and bump it in
one change. Each language checks it: code naming another version fails to
compile (`rt.Version_0_6_0` in Go, `rt::VERSION_0_6_0` in Rust,
`Rt.VERSION_0_6_0` in Java; `tsc` and pyright reject the
`requireVersion("0.6.0")`/`require_version("0.6.0")` call, whose parameter
is typed with the installed version) and, where nothing compiles it, to load
(TypeScript, Python, Ruby), naming both versions.

`--runtime file` stays the default: no install step, no network, and the
runtime cannot get out of step with the code. `--ts-runtime` is another name
for `--runtime` with `--to ts`.

**Availability.** These installs work from 0.3.0 on, the first release
with the package layout (the tag `v0.2.0` predates it). To use a commit
between releases, build from a checkout (`bin/release` writes the npm
tarball; the other forms take a local path or `file://` URL in place of the
GitHub one). The npm registry is live: `@leanto/runtime` is published at
every leanto release from 0.4.0 on (release.yml; npm Trusted Publishing, which
adds a provenance attestation, has not yet succeeded: docs/findings.md,
2026-12-09). The other registries (crates.io, PyPI,
RubyGems, Maven Central, a Go vanity path) are future work: the intended
names are `leanto-rt`, `leanto-runtime` and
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
| Ruby | `private_class_method` in `<Module>::LeanImpl` (types: `private_constant`) | in `<Module>::LeanImpl` |

Everything leanto generates from Lean's own library goes into one file:
`Lean.ts`, `lean.py`, `lean/Lean.java`, package `lean` in Go, module `lean`
in Rust. In Ruby it is the module `<Module>::LeanLib` of the module given to
`leanto gen` (for `leanto gen Billing`: `Billing::LeanLib`, in
`billing/lean_lib.rb`), so that two generated trees loaded into one process
never share it. In Go, package `lean` holds the library's types
(`Ordering`, `BEq`, …) and its functions go to `internal/leanfn`: they are
exported for the other generated packages, and some update an argument in
place, so code outside the generated module cannot import them.

### Constants

A definition with no parameters, such as `@[leanto] def freeShippingCents : Nat := 5000`, is a function of no arguments in every language, so host code calls it with `()`: `freeShippingCents()` in TypeScript, `free_shipping_cents()` in Python, `Rules.free_shipping_cents` in Ruby (a module function, so no parentheses), `rules.FreeShippingCents()` in Go, `Rules.freeShippingCents()` in Java and `free_shipping_cents()` in Rust (the names of the module, `Rules` in Lean, are `rules` in Go and Rust). It is computed at each call, and no language caches the value a host call returns, so keep a constant cheap (a literal) or cache the value in your own code; Ruby memoizes only the constants your code does not export, which host code cannot call. Constants are functions on purpose: every definition has the same shape in the API, and a constant that host code reads as a value would be an opt-in that leanto does not offer yet.

### Numbers: `Nat`, or `Nat53` for ids, counts and times

`Nat` and `Int` never overflow, so every language gets them as a big
integer (`bigint` in TypeScript, `BigInteger` in Java, `rt.Nat` in Go and
Rust), and host code converts at every call (`rt.nat(id)` in TypeScript).
Most of an app's numbers never come near 2⁵³: ids, counts, quantities,
sizes, timestamps in milliseconds. Declare those `Leanto.Nat53` (or
`Leanto.Int53`) and they are each language's plain number (`number`,
`long`, `uint64`/`int64`, `u64`/`i64`, `int`), with nothing to convert:

```lean
open Leanto

@[leanto] structure Booking where
  id : Nat53          -- an id
  room : Nat53        -- the key of a map below
  start : Nat53       -- milliseconds since the epoch
  guests : Nat53      -- a count
  priceCents : Nat    -- money that is summed: keep it unbounded

@[leanto] structure State where
  rooms : Std.HashMap Nat53 (List Booking)
```

They are maps' and sets' keys, print with `toString` and `s!"…"`, and
derive `Repr`, `Hashable`, `Ord` and `DecidableEq` in structures that hold
them. Their `+`, `-` and `*` saturate at 2⁵³ − 1 instead of growing past
it, which for these numbers never happens (and `val_add_of_le` proves it
does not where that matters); their JSON is a plain number. Keep `Nat` for
values that are summed or multiplied without a bound you know (money
totals, scores), and convert between the two with `n.val` and
`Nat53.ofNat n` (which saturates). [typescript.md](typescript.md#plain-numbers-leantonat53-and-leantoint53)
has the details. A `Nat53` is decided in Lean, when you write the type:
nothing at generation time maps `Nat` to a smaller type, because a `Nat`
that grows past it would then come out differently from Lean.

### TypeScript: values the host makes

TypeScript's types are erased, and `any`, casts and JSON read without the
codecs let any value through. `Float` is a `number` (IEEE-754 binary64;
`Float.pow` follows the host's `Math.pow`, not bit-identical across
platforms) and `Int8`..`Int64`/`ISize` are `bigint` (wrapping, truncated
`/` `%`). A `@[leanto]` function checks its arguments
on entry and throws a `TypeError`/`RangeError` naming the argument and the
path for a value no Lean value is like (a `number` for a `bigint`, `-1n`
for a `Nat`, `300n` for a `UInt8`, an unknown tag, a lone surrogate): in
O(1) per argument by default, everything but list, array and map elements
(`rt.setArgChecks("deep")` checks those too, O(size) per call). A `match`
on an unknown tag always throws. Map keys compare by their type's declared
fields, so a key with extra properties (a wider host object) is the same
key. Details: [typescript.md](typescript.md#calling-generated-code).

### Go: values the host makes

The whole Go API (types, numbers, JSON, layout): [go.md](go.md).

Go cannot express some of Lean's guarantees in types. Generated code
closes the gaps where Go allows, and checks the rest where host values
enter:

- **Enums are sealed.** An enum is a struct with an unexported tag
  (`type Color struct{ tag uint8 }`) and one variable per constructor
  (`ColorRed`, `ColorGreen`): code outside the package cannot make a value
  that is no constructor (`Color("purple")` does not compile). The zero
  value is the first constructor, so a field left out of a struct literal
  is that constructor. `c.String()` is the constructor's Lean name; compare
  with `==` and `switch` as before. Do not assign to the variables.
- **Arguments are checked.** An exported (`@[leanto]`) function checks
  what it is passed, also inside structures, lists, arrays, options,
  pairs, `Except`s, maps and the results of functions it is passed: a
  `string` must be valid UTF-8, a `rune` a Unicode scalar value
  (`rt.IsScalar`), a union not `nil` (a union field left out of a struct
  literal), a `Nat53`/`Int53` within ±(2^53 − 1), an `Int8`..`Int64`/`ISize`
  in range (`float64` for a `Float`: IEEE-754 binary64; `Float.pow`
  follows the host's libm, not bit-identical across platforms). Otherwise it panics with
  an `*rt.InvalidValueError` naming the Lean type, the value and the
  argument (`Arg`). Values under a type parameter of a generic function
  are not looked into. The check walks the argument (about 27 ns per tree
  node, 17 ns per string of a 1,000-string slice, allocating nothing), so
  an exported function whose own work is O(1) pays O(n) for a large
  argument; calls between generated functions of one package skip it.
  The JSON encoders check the same things (`TryEncode` returns the error).
- **Slices are shared, never copied or written.** An exported function
  reads the slices it is passed and may keep them in its result (`Wrap(xs)`
  returns a value holding `xs` itself), so a call costs no O(n) copy. A
  Lean value never changes: don't write to a slice after passing it (`xs[0]
  = …`), or the values that hold it change too; pass `slices.Clone(xs)` if
  you must. Generated code never writes a slice it did not make itself,
  and never appends into the room past a slice's length (only a consuming
  entry point does, below).
- **Equality.** `rt.HashMap` is not comparable: Go rejects `==` on it, and
  on structs holding one, at compile time (it would compare versions, not
  entries). Use `m.Equal(o, eq)` or `rt.MapEqual`. Other values compare
  with `==` as their Lean `BEq` would when they hold no slices and no maps
  (Go rejects `==` on slices at compile time).
- **JSON.** The codecs (`<Type>Codec()`) are the format, and
  `encoding/json` gives the same JSON: every generated type with a codec
  has `MarshalJSON`/`UnmarshalJSON` that call it (Lean-name keys, `Nat`
  and `Int` as strings, `Int8`..`Int64` signed decimal strings in range,
  `Float` as its bits `"0x"` + 16 hex digits, unions as `{"tag":…}`, maps as arrays of pairs),
  and its fields carry `json:"<key>"` tags with the codec's keys. A nil
  union inside a value is an error, not `null`, and `json.Marshal` then
  `json.Unmarshal` gives back an equal value. `json.Marshal` escapes
  `<`, `>` and `&` (`\u003c`; the same JSON value), unless an Encoder
  has `SetEscapeHTML(false)`. A union is an interface, which carries no
  methods for encoding/json: a constructor struct (`EventRequest{…}`, also
  inside an `Event` variable) marshals as the whole union value, `"tag"`
  included, and unmarshals only its own constructor; `json.Marshal` of a
  nil `Event` is `null`, and `json.Unmarshal` into an `Event` (or a
  `[]Event` field of your own struct) fails. Decode those with the codec
  (`EventCodec().Decode`, or a `json.RawMessage` field and then the
  codec); a union field of a generated struct is fine. A generic type's
  methods refuse with an error: its codec needs the codecs of its type
  arguments (`PairCodec(rt.NatCodec())`). `rt.Option`, `rt.Except` and
  `rt.HashMap` on their own refuse too (use their codecs). Input nested
  deeper than `rt.MaxJSONDepth` (100,000) is a `DecodeError`.
- **Names.** Exported names are MixedCaps. When two Lean names would give
  the same Go name, the choice does not depend on declaration order, and
  `leanto gen` prints a warning naming both Lean declarations: a function
  named like a type gets `Fn` (`audit` next to `Audit`: `AuditFn`), a
  constructor named like another declaration is `<Type>_<Ctor>`
  (`Shape.circle` next to a type `ShapeCircle`: `Shape_Circle`), a codec
  `<Type>_Codec`, and two types or two functions (`fooBar`, `foo_bar`) are
  numbered in the order of their Lean names (`FooBar`, `FooBar2`). Subscript
  digits are digits (`P₁`: `P1`). A collision none of these resolve is an
  error. Lean module names map to lowercase directories; two modules equal
  up to case are rejected.
- **Deep recursion.** Tree recursion over a recursive type and mutual
  recursion run as a loop past a depth of 200 (Leanto/Machine.lean). What
  still recurses on the goroutine's stack (recursion through a lambda or
  under a lazy `&&`/`||`, tree recursion over numbers) counts its depth:
  every `rt.StackChunk` (4,096) nested calls it continues on a new
  goroutine, so Go's stack limit (which ends the process) is never
  reached, and past `rt.MaxDepth` (1,000,000, a variable the host may set)
  it panics with an `*rt.DepthError`, which the host can recover from. A
  closure that escapes the call that made it counts from that call's
  depth, so a long chain of such closures can reach the limit with a
  shallow stack.

### Ruby: values the host makes

The whole Ruby API (types, `PMap`, JSON, errors, RuboCop and Steep):
[ruby.md](ruby.md).

Ruby has no static types, so generated code checks what host code gives it,
where it enters, and raises `Leanto::Rt::InvalidValueError` (an
`ArgumentError`, with `path`, `expected` and `value`) for anything that is
no Lean value:

- **Structures and union values** check their fields when host code builds
  them: `Item.new(qty: -2)`, `Item[...]` and `item.with(qty: -2)` raise
  (`Item.qty: expected a Nat (an Integer, at least 0), got -2`). A field
  holds a value of its Lean type: an Integer in range for `Nat`, `Int`,
  `UIntN`, `Int8`..`Int64`/`ISize` (wrapping; `/` `%` truncate, `÷0` is 0),
  `Fin n`, `Nat53`; a `Float` (IEEE-754 binary64; `Float.pow` follows the
  host's libm) for a `Float`; `true` or `false` for `Bool`; text for
  `String` (converted to UTF-8 from another encoding, so `File.binread`
  data is fine) and one code point for `Char`; one of the enum's symbols; an
  instance of the structure or union; an Array whose elements are checked
  the same way (and of `n` elements for a `Vector`); `nil` or a value for
  an `Option`; `Ok`/`Err`, a pair, a Hash for a map; a callable for a
  function, whose results are then checked. A structure's invariant
  (`pos : n > 0`) is checked too. Generated code builds its values with
  `lean_new` and `lean_with`, which skip the checks: they cost nothing
  inside generated code. A structure or union inside a value is checked
  by its class alone, since it was checked when it was built.
- **Arguments of `@[leanto]` functions** are checked the same way, inside
  lists, options, pairs and maps (`total([1, -2])` raises at `xs[1]`). The
  check of a list is O(n) per call; generated code calls the unchecked
  body (`<Module>::LeanImpl`), so a function calling another pays nothing.
- **Not checked:** values of a type parameter (a generic structure's
  fields, the elements of a `List α`); a `PMap` (a map generated code
  returned; a `Hash` is checked); objects made without `new`
  (`allocate`, `Marshal.load`).
- **Deep values.** Recursion that stays recursive (a function calling
  itself inside a lambda, `evs.attach.map fun e => count e`) and the JSON
  codecs move to a fresh `Fiber` stack every 25 levels, so Lean's answer
  comes back at any depth memory allows (100,000 levels of a nested
  inductive: about 150 ms and 190 MB). Mutual recursion through a lambda
  is not covered (see docs/limitations.md).

### Python: values the host makes

The whole Python API (types, constructor classes, codecs and the JSON
format, state machines, ruff): [python.md](python.md).

Python does not check types at run time, so leanto checks what host code
passes in, where it enters, and raises `rt.InvalidValueError` (both a
`ValueError` and a `TypeError`) naming where the bad value was, instead of
computing an answer no Lean value gives:

```
leanto: Order.items[1].qty: -1 is not a Nat (an int ≥ 0)
leanto: total(xs)[2]: True is not a Nat (an int ≥ 0)
leanto: shout(s): 'caf\udce9' is not a String: it has a lone surrogate (U+DCE9 at index 3)
```

- **Where.** A dataclass your code constructs (`Item(name="pen", qty=2)`)
  checks its fields in `__post_init__` (so does `dataclasses.replace`); a
  `@[leanto]` function checks its arguments. Nested values are checked:
  the elements of tuples, options, pairs, the keys and values of maps,
  and the fields a generic type's arguments fix (`Box[int]` as a
  parameter checks `box.val`). A structure is checked when it is made, so
  checking stops at one. A callback you pass has each result checked.
- **What.** A `Nat` is an `int` ≥ 0 (not a `bool`), an `Int` an `int`,
  `UInt8`…`UInt64` in range, an `Int8`..`Int64`/`ISize` in range as its
  signed value, a `Float` a `float` (IEEE-754 binary64; `Float.pow`
  follows the host's libm, not bit-identical across platforms), `Fin n` below `n`, a `List`/`Array` a
  `tuple` (a `list` is refused, not converted), an enum one of its
  strings, a union one of its classes, a `String` a `str` without lone
  surrogates (a `surrogateescape` file name has them: decode it with
  `errors="replace"` or reject it), a `Char` one code point, and a
  structure's invariants (proof fields, `Fin`/`Vector` bounds) hold, as
  the JSON decoders check them.
- **Maps.** A `dict` is copied into leanto's own persistent map (`PMap`) on
  the way in, at any depth, so changing your `dict` afterwards changes
  nothing. A map generated code returned is taken as it is: pass maps back
  as you got them. (`rt.PMap(...)` built by hand is not checked: build a
  `dict`.)
- **Cost.** O(1) for a structure, O(n) for a tuple or `dict` of n
  elements (in C for numbers and strings, about 30 ns an element); a tuple
  of 64 elements or more that passed a check is remembered (the last 8 per
  type), so calling `f(xs, i)` in a loop checks `xs` once. docs/costs.md,
  "Host values", has the measurements.
- **Inside.** Generated code skips the checks: it constructs with
  `Cls.unchecked(...)` and calls `f_unchecked`, the twin of a `@[leanto]`
  function that other generated code calls. They are for values Lean
  made; neither is in `__all__`.
- **Recursion.** Importing generated code changes nothing. A function that
  can recurse on the host stack (recursion through a lambda, or a tree
  past Leanto/Machine.lean's 200 levels) and the codecs raise the
  recursion limit to 200,000 while they run and restore it when the last
  such call in any thread returns (`with rt.deep:`). Such functions call
  their callbacks from Python, never from C, whose own limit is a few
  thousand, so they recurse as deep as Lean: 20,000 levels through
  `xs.map fun x => f x` is tested.
- **Names.** A field named like a builtin the annotations use (`str`,
  `int`, `bool`, `tuple`, `list`, `object`, `rt`) or `unchecked` gets a
  `_` (`str_`), so `typing.get_type_hints` (dataclass tools, pydantic)
  reads the annotations right; its JSON key stays Lean's (`"str"`).
- **Type checkers.** The generated code and the runtime pass both
  `pyright --strict` and `mypy --strict` (bin/test runs both).

### Rust: calling the generated API

- Parameters are by value, leanto's own calling convention: a host that
  does not opt in gets exactly the by-value ABI and passes owned values
  (`step(state, event)`, `available(state, room, …)`). With `leanto gen
  --to rs --borrow-params`, a function that only reads a parameter instead
  borrows it: a `String` as `&str` (pass `"text"` or `&s`), any other type
  that is not `Copy` (a structure, a list, a map, a `Nat`) as `&T`
  (`available(&state, &room, …)`). One that
  keeps or updates a value takes it by value (`step(state, event)`): it is
  moved, so a map or an array it updates is updated in place when nothing
  else holds it. To drive such a function from a `&mut self` method, take
  the state out and put the result back:
  `let s = std::mem::take(&mut self.state); self.state = step(s, e);`
  (every type with a Lean `Inhabited` instance, derived or hand-written,
  implements `Default`). Lean docstrings of functions, types, fields and
  constructors are the crate's rustdoc.
- The root module's items are also at the crate root: `logic::State` as
  well as `logic::logic::State`.
- A `Float` is an `f64` (IEEE-754 binary64, edge for edge,
  [design.md §3.3](design.md); its `powf` follows the host's libm, not
  bit-identical across platforms), and `Int8`..`Int64`/`ISize` are `i8`..
  `i64` (wrapping with `wrapping_*`; `/` `%` truncate like Lean's, `÷0`
  and `min / -1` through `rt::SDiv`/`SMod`).
- Generated files start with `#![cfg_attr(rustfmt, rustfmt::skip)]`:
  `cargo fmt` (with the crate a workspace member) and an editor's
  format-on-save leave them as leanto wrote them, so they keep matching
  `leanto gen`'s output.
- A field that holds its own type (`next : Chain`, `next : Option Chain`)
  is an `rt::Rec<T>`: build it with `Rec::new(v)` (or `v.into()`), read it
  through `Deref`. Values of any depth drop, compare, print and encode
  without overflowing the stack (docs/limitations.md, "Deep values in
  Rust").
- `==`, `Hash` and `Default` follow the type's Lean instances. A type whose
  Lean `compare` is hand-written has `lean_compare`, for
  `xs.sort_by(T::lean_compare)` (stable, like Lean's sorts); it is also
  the type's `Ord` (`<`, `sort`, `BTreeMap` keys) only when Lean proves it
  agrees with `==`, with a `Std.LawfulBEqOrd` instance (or
  `Std.LawfulEqOrd`):

  ```lean
  instance : Std.LawfulEqOrd Score where
    compare_self {a} := Nat.compare_eq_eq.mpr rfl
    eq_of_compare {a b} h := by
      have h' : b.v = a.v := Nat.compare_eq_eq.mp h
      cases a; cases b; simp_all
  ```

### Several Java libraries in one application

The whole Java API (types, names, numbers, pairs, JSON, packaging,
checkers): [java.md](java.md).

Java packages are global to a classpath. By default the generated packages
are named after your Lean modules (`billing`, `examples`), the Lean library
helpers a library uses go into class `lean.Lean`, and the runtime into
`leanto.rt`: fine for one generated library, but a second one, generated
separately, has its own `lean.Lean` (with other helpers) and the two break
each other (`NoSuchMethodError`). Give each library its own prefix:

```sh
leanto gen Billing --to java --out gen --package com.acme.billing
```

Every generated package then lives under the prefix
(`com.acme.billing.billing.Invoice`, `com.acme.billing.lean.Lean`), and so
does the runtime when it is written next to the code (`--runtime file`, the
default): `com.acme.billing.leanto.rt`. Two prefixed libraries share
nothing, whichever leanto version generated each. With `--runtime package`
both use the one runtime jar (`leanto.rt`, exactly one leanto version on the
classpath, checked when compiling: [Install the runtime](#install-the-runtime))
and keep their own helpers under their prefixes. JPMS modules work the same
way: each library's packages are its own. `--package` exists for Java only
(Go's `--module` plays this part there).

### Lists and maps your code passes in (Java)

Lean values never change, but a Java `List` or `Map` can. A `@[leanto]`
function keeps the lists and maps your code passes it, and a generated
record its components, only if your code cannot change them afterwards: a
list leanto built is kept as is (O(1)); an immutable JDK list or map
(`List.of`, `List.copyOf`, `Map.of`) is checked once and wrapped; anything
else (an `ArrayList`, a `HashMap`, a `LinkedList`) is copied on the way in,
at any depth of lists, maps, `Optional`s and pairs, and inside a value of a
type parameter (a `Box<A>` holding an `ArrayList`). So pass lists leanto
returned, or immutable ones, where you can. The lists leanto returns are
read-only: their mutators throw `UnsupportedOperationException`, and none is
a view of yours. Not followed: the lists a function value of yours returns
to leanto; keep those unchanged.

### Values your code passes in (Java)

Java's types say less than Lean's: a `Nat` is a `BigInteger`, a `UInt8` a
`long`, a `Char` an `int`, and any reference may be null. So a `@[leanto]`
function checks the arguments your code passes, and a public record its
components, at any depth (list elements, options, pairs, map keys and
values), and refuses a value that is not a Lean value instead of computing
a result Lean cannot:

```java
JavaHost.natFact(BigInteger.valueOf(-1));
// IllegalArgumentException: Fixtures.JavaHost.natFact argument #1 n: -1 is not a Nat (it is negative)
new JavaHost.Reading(BigInteger.valueOf(3), "t", List.of(), Optional.empty());
// IllegalArgumentException: Fixtures.JavaHost.Reading.slot: 3 is not a Fin 3
JavaHost.strLen(null);
// NullPointerException: Fixtures.JavaHost.strLen argument #1 s is null (Lean values are never null)
```

Checked: `Nat` (not negative), `UInt8`/`UInt16`/`UInt32` (in range), `Char`
(a Unicode scalar value), `String` (no lone surrogate), `Nat53`/`Int53`,
`Fin n` and `Vector α n` fields, and null anywhere. Calls inside generated
code skip the checks (an exported `f` is a public entry that checks and
calls its body, `fUnchecked`), so they cost your calls only, about O(1) per argument
(O(n) the first time a list or string of yours comes in). Not checked: a
structure's proof fields (decode it with its codec, which checks them), a
`Fin n` parameter of a function, scalars inside a value of a type parameter
(Java erases it), and what your function values return
([limitations.md](limitations.md)).

### Functions that return functions (Java)

A definition that returns a function, written with `fun`, is exported as
one: `@[leanto] def adder (k : Nat) : Nat → Nat := fun x => x + k` is
`Function<BigInteger, BigInteger> adder(BigInteger k)`, so `adder(k)` is
Lean's `adder k` (two curried arguments are a `BiFunction`, and so on). A
definition by pattern matching (`def f : Nat → Nat | 0 => … | n + 1 => …`)
is an ordinary method of its arguments, as are the other languages' exports
of both.

## Golden tests: expected values from Lean

Host tests of the generated code should compare with Lean's answers, not
with values someone typed. `bin/logic eval` (TypeScript: `npm run -s
logic:eval --`) prints the value of a Lean expression as JSON, in the
format the generated codecs read (strings for `Nat`s, `[[key, value], ...]`
for maps, `{"tag": ...}` for inductives):

```sh
bin/logic eval 'subtotal [{ sku := "a", unitCents := 250, qty := 3 }]'      # prints "750"
bin/logic eval discounted price.json percent.json   # files holding "849" and "15": prints "722"
bin/logic eval run test/events.json > test/golden/run.json
```

The expression is elaborated in your root module (`Logic`, its namespace
open). Each file after it is one argument, decoded at the type the function
takes (`-` reads standard input), up to four. Arguments and result are read
and printed with `Leanto.DecodeJson` and `Leanto.EncodeJson`; for your
module's `@[leanto]` types that have neither, `eval` derives them (`deriving
instance Leanto.EncodeJson for T`, the generated codecs' format), so you need
to write `deriving Leanto.EncodeJson, Leanto.DecodeJson` only on other types
the values contain. So a
golden test is: write the input with the generated encoder (or by hand, as
JSON), run `bin/logic eval '<function>' input.json > expected.json` (commit
both, or run it in the test), then decode `expected.json` with the generated
decoder and compare it with what the generated function returns. The
evaluation runs in Lean's interpreter (`lean --run`, a few seconds to
start): fine for test inputs, slow for millions of steps. It is `leanto eval <Module> <expr> [<file>...]`
underneath ([Commands](#commands)).

## Driving a state machine from host code

The usual shape of an app: the state lives in host code and each request or
message applies one event, `s = step(s, e)`. In Rust, ownership already
says who holds a value: `step` takes the state by value, and a state you
move in (`step(s, e)`, or `std::mem::take(&mut self.state)`) is updated in
place, O(1) per event; a function that only reads it borrows it (Rust:
calling the generated API). In the other languages a generated function
never updates its arguments in place (the host may still hold them), so a `step`
that pushes onto an array in its state copies that array on every call:
O(n) per event, quadratic overall, where Lean's own loop is O(1) per event.

Each `@[leanto]` function that would update an argument's arrays in place
if it owned them also has a **consuming** entry point: `<function>Consume`
in TypeScript and Java, `<Function>Consume` in Go, `<function>_consume` in
Ruby and Python. Rust needs none (below).

```lean
structure Log where
  log : Array Nat
  count : Nat

@[leanto] def step (s : Log) (e : Nat) : Log :=
  if e == 0 then s else { s with log := s.log.push e, count := s.count + 1 }
```

```ts
import { stepConsume, type Log } from "./gen/App.ts";

let s: Log = { log: [], count: 0n };
for (const e of events) s = stepConsume(s, e); // O(1) per event, in place
```

```go
var s app.Log
for _, e := range events {
	s = app.StepConsume(s, e) // O(1) per event, appends in place
}
```

```ruby
s = App::Log.new(log: [], count: 0)
events.each { |e| s = App.step_consume(s, e) }
```

```python
s = app.Log(log=(), count=0)
for e in events:
    s = app.step_consume(s, e)
```

```java
App.Log s = new App.Log(List.of(), BigInteger.ZERO);
for (BigInteger e : events) s = App.stepConsume(s, e);
```

`stepConsume(s, e)` returns what `step(s, e)` returns; 32,000 events take
1.5 ms through `stepConsume` and 2.9 s through `step` in TypeScript
(docs/findings.md), and every language's consuming entry point is O(1)
per event likewise (`bin/test --perf`, `perf.hostStep`).
The price is a promise from the caller, as with a Rust move:

- pass a value nothing else holds: one your code built or decoded, or one a
  consuming function returned;
- never use the value you passed again, nor an array you read out of it
  (`const log = s.log; s = stepConsume(s, e)`: `log` may have changed), nor
  a value a plain (non-consuming) function made from it, which may share its
  arrays (`step(s, 0)` returns `s` itself).

To keep an old state, take it from a plain call (`const before = s; s =
step(s, e)` copies) or don't consume it. The result of a consuming function
owns all its arrays, and no two of its places share one (a constant's
array, or one array the result holds twice, `(s', s'.log)`, gets a copy),
so `s = aConsume(s, e1); s = bConsume(s, e2)` chains freely, and an array
it hands you beside the state stays as it was while you go on consuming the
state. Only exported functions that update an argument in place get one: a
function that only reads its arguments has no `…Consume`.

What each language hands you and takes:

- **TypeScript, Go**: arrays and slices as usual. Go: a slice you keep from
  a consumed value may see appended elements past its length, or a changed
  element.
- **Ruby**: plain arrays. A frozen array you pass (a decoder's, a constant)
  is copied once, at its first update; never changed.
- **Java**: the lists in a consuming function's result are `Rt.Owned`
  (read-only to you, like every list leanto builds); a list you pass that
  is not one (`List.of`, `Arrays.asList`) is copied once, at its first
  update, and never changed. An `ArrayList` you pass is updated in place.
- **Python**: the arrays in a consuming function's result are lists
  (`rt.Held`) standing for tuples: they compare, hash, order and
  concatenate as tuples, and plain functions and constructors take them;
  a consuming function updates them in place. Tuples you pass are copied
  once, at their first update.
- **Rust** needs no consuming entry point: its functions take their
  arguments by value, so `s = app::step(s, e)` moves the state in, and its
  arrays (`rt::List`, an `Arc`) are updated in place when nothing else
  holds them (`Arc::make_mut`; a clone you kept makes that call copy
  once). State kept in a field moves out with `std::mem::take(&mut
  self.state)` (or `std::mem::replace`): `self.state =
  app::step(std::mem::take(&mut self.state), e)`. The compiler checks the
  ownership; nothing is promised.

A broken promise gives wrong results, not an error, so check it in tests.
In Go, Java and Python there is no development check. In TypeScript and
Ruby, with `LEANTO_DEV=1` in the environment (or `rt.setDevChecks(true)`,
`Leanto::Rt.dev_checks = true`), the runtime records every value passed to
a consuming function (TypeScript: in a `WeakSet`; Ruby: an
`ObjectSpace::WeakMap`, by identity) and throws `rt.ConsumedError`
(`Leanto::Rt::ConsumedError`, naming the function and parameter) when one
is passed to a consuming function again. It does not see reads of a stale
value or of an array taken out of it, nor stale values passed to plain
functions; and it costs a weak-set lookup per argument, plus a copy of an
argument that is itself an array (so in a development build such a
function is O(n) per call).

A loop in Lean is still the fastest when the events come in a batch (what
one Python `step` costs, part by part: [python.md](python.md#driving-a-state-machine)): a
`@[leanto]` function over the list of events updates in place
(docs/costs.md, "Patterns"). Its accumulator may be a structure or a pair
(`es.foldl (fun (s, out) e => …) (s, #[])`): either way the arrays in it are
updated in place.

Go also checks every argument on entry (strings valid UTF-8, unions not
`nil`), through slices and maps: a state holding n values that need a check
(a union, a string) costs O(n) per call even through `…Consume`, though it
allocates nothing ("Arguments are checked", above). A state of numbers
costs nothing.

## Checking state you load against a proof's premise

A guarantee about a state machine usually has a premise: "if no two
confirmed bookings overlap before an event, none do after it",
`Consistent s → Consistent (step s e).1`. States that came from `step`
satisfy it. A state your app *loads* (decoded from JSON, a database, a
file someone edited) need not: the codecs check that a value has the right
shape, not that it satisfies your invariants, and on a state that breaks
the premise the proof says nothing.

So check the premise where state comes in. Write it as a `Bool` function
leanto generates, prove that it implies the premise, and run it on every
state you decode. The worked example is
[Fixtures/WellFormed.lean](../Fixtures/WellFormed.lean) (built and
generated in every language by `bin/test`):

```lean
@[leanto] structure Ledger where
  entries : List Nat
  total : Nat

/-- What the guarantee assumes: the total is the sum. -/
def Consistent (l : Ledger) : Prop := l.total = l.entries.sum

@[leanto] def record (l : Ledger) (amount : Nat) : Ledger :=
  { entries := amount :: l.entries, total := l.total + amount }

/-- The guarantee. -/
theorem record_consistent (l : Ledger) (a : Nat) (h : Consistent l) :
    Consistent (record l a) := by
  simp only [Consistent, record, List.sum_cons] at *
  omega

/-- The check the host runs on a decoded ledger. -/
@[leanto] def wellFormed (l : Ledger) : Bool := l.total == l.entries.sum

/-- What makes the check worth running. -/
theorem wellFormed_sound (l : Ledger) (h : wellFormed l = true) : Consistent l := by
  simpa [wellFormed, Consistent] using h
```

```ts
import { record, wellFormed, type Ledger } from "./logic/Logic.js";
import { decodeLedger } from "./logic/Logic.codec.js";

function load(json: unknown): Ledger {
  const l = decodeLedger(json);   // throws rt.DecodeError on a wrong shape
  if (!wellFormed(l)) throw new Error("ledger: total is not the sum of its entries");
  return l;                       // record_consistent now applies to it
}
```

State that a spec of this shape belongs in `Specs/` alongside the guarantee
(`def wellFormedIsConsistent : Prop := ∀ l, wellFormed l = true →
Consistent l`), so `leanto check` keeps the check honest when either side
changes: a `wellFormed` that misses a case no longer proves.

When the premise is decidable as written (no `∀` over all `Nat`s, say), Lean
writes the check for you, and the soundness proof is one lemma:

```lean
instance (l : Ledger) : Decidable (Consistent l) := inferInstanceAs (Decidable (_ = _))

@[leanto] def wellFormed' (l : Ledger) : Bool := decide (Consistent l)

theorem wellFormed'_sound (l : Ledger) (h : wellFormed' l = true) : Consistent l :=
  of_decide_eq_true h
```

A premise over a map (`∀ r rs, s.rooms[r]? = some rs → NoOverlap rs.bookings`)
is not decidable as written: write the `Bool` check over the map's entries
(`s.rooms.toList.all fun (_, rs) => noOverlapB rs.bookings`, which leanto
accepts because `all` ignores the order) and prove it implies the premise
(`Std.HashMap.mem_toList_iff_getElem?_eq_some` connects the two).

The check costs a pass over the state (O(size)) once per load, not per
event. Run it where untrusted state enters; a state a generated function
returned needs no check.

## Errors in your editor

`@[leanto]` also checks the declaration while Lean elaborates it, so an
unsupported construct shows up as an error in your editor (and fails
`lake build`) at the attribute, with the message `leanto gen` would give:

```
Fixtures/Unsupported.lean:55:2: error: `for` over a `Subarray` (`arr[a:b]`) is not supported yet: loop over `arr.extract a b` instead
  in `Fixtures.Unsupported.sumSlice`
```

`set_option leanto.check.warn true` reports warnings instead;
`set_option leanto.check false` turns the check off.

## Proving things about your code

The code leanto translates is ordinary Lean, so proofs about it are ordinary
Lean proofs. [proofs.md](proofs.md) is a short cookbook for business rules:
the handful of tactics most proofs need, reading `omega`'s counterexamples,
and checking whether a spec is false. One thing that trips people up: a
definition with a `let` in it.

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
`leanprover/lean4:v4.36.0`. Each leanto release is built and tested against
the `.olean` format and standard library of one Lean release; with any other,
building leanto fails with an error naming the version to pin. New stable
Lean releases are followed within about four weeks
([CONTRIBUTING.md](../CONTRIBUTING.md#lean-versions)).

**3. Require leanto.** In `logic/lakefile.toml`:

```toml
name = "logic"
defaultTargets = ["Billing"]

[[require]]
name = "leanto"
git = "https://github.com/jordw/leanto.git"
rev = "v0.6.0"   # a release tag, or a commit

[[lean_lib]]
name = "Billing"
```

or in `logic/lakefile.lean`:

```lean
import Lake
open Lake DSL

package logic

require leanto from git "https://github.com/jordw/leanto.git" @ "v0.6.0"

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
command, a few minutes; `lake exe leanto-rb`, with one language's backend, is
quicker to build):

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
| `rs` | a Cargo crate (`Cargo.toml`, `src/lib.rs`, `src/rt.rs`): Rust 1.88 or later (`rust-version`), MIT like its runtime; num-bigint & co. only when the code uses `Nat` or `Int` (otherwise an optional `bigint` feature, off by default, adds them) |
| `go` | a Go module (`go.mod`, one package per module, runtime package `rt`); `--module <path>` sets its path (default `leanto.gen`); with `--no-go-mod`, no `go.mod`: the packages join the host's own module (`--out rules --module example.com/app/rules` inside module `example.com/app`) |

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
lake build Billing            # the rules only: an unfinished proof does not block this
lake exe leanto gen Billing --to rb --out ../app/logic/generated
lake exe leanto gen Billing --to ts --out ../app/javascript/logic
```

**7. Check it in CI**: regenerate and fail if anything changed.

```yaml
# .github/workflows/logic.yml
name: logic
on: [push, pull_request]
permissions:
  contents: read
jobs:
  generated-code-is-current:
    runs-on: ubuntu-latest
    steps:
      # for a hardened setup, pin actions to commit SHAs and elan to a
      # checksummed release, as leanto's own CI does (docker/install-elan.sh)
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
