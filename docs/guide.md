[← README](../README.md)

# Using leanto in your project

leanto is a Lake dependency of a Lean project inside your repo. Pin a
release tag (`rev = "v0.7.3"`) or a commit and bump it deliberately, since
generated code can change between versions
([CHANGELOG.md](../CHANGELOG.md#versioning) says what changed).

[`apps/billing/`](../apps/billing/) in this repo is a complete worked
example: a subscription billing app with specs, proofs, committed generated
code, and TypeScript and Ruby host code. `tests/host/` is a minimal one.
`bin/test` runs both.

## Quick start: `leanto init`

In your project's root:

```sh
curl -sSfL https://raw.githubusercontent.com/jordw/leanto/v0.7.3/init.sh | sh
```

`…/leanto/<tag>/init.sh | sh` requires that release. For the development
version, use `…/main/init.sh | sh -s -- --ref main`. [`init.sh`](../init.sh)
only bootstraps, and is short enough to read first. It does three things:

1. if `lake` is not on your `PATH` (or in `~/.elan/bin`), it offers to
   install [elan](https://github.com/leanprover/elan), Lean's version
   manager, into `~/.elan`. This needs no sudo, and `--yes` answers for you.
2. it writes `logic/lean-toolchain` (Lean v4.36.0) and a `logic/lakefile.toml`
   that requires leanto at the script's release. `--ref <tag|branch|commit>`
   picks another revision, and `--leanto-path <dir>` uses a local checkout.
   That path is written relative to `lakefile.toml`, so the project builds
   on any machine with the same layout (a checkout beside the project, say).
   A lakefile with an absolute path draws a warning, since other machines
   and CI cannot build it.

   A branch is pinned to the commit it names now: `--ref main` writes
   `rev = "<that commit>"`, with a comment. A later `lake update` therefore
   never moves leanto by itself. To update, run `init.sh --ref main` again
   in a new checkout, or put a newer tag or commit in `rev` and run
   `lake update leanto` in `logic/`.

   Without `--force`, it refuses to replace a toolchain naming another
   Lean, or a lakefile that does not require leanto.
3. it runs `lake exe leanto-init` in `logic/` with all your options. This is
   `leanto init` without any backend, so the first build is small. The
   scripts it writes run `leanto-<lang>` (`leanto-ts`, `leanto-rb`, ...),
   which is leanto with only your language's backend. The first time, Lake
   downloads Lean and builds leanto and that one backend (a few minutes).

`leanto init` does the rest. If you have Lean, you can run it without the
script. Either run the [release binary](#running-leanto)'s `leanto init` in
your project's root (it writes `lean-toolchain` and `lakefile.toml`
itself), or run `lake exe leanto-init` in a Lean project that already
requires leanto. It writes:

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

Then it builds, generates, runs `leanto check`, and prints the next steps
using your module's names and import path. `gen` builds only the rules
(`lake build Logic`), so a proof you are still fixing never stops you from
regenerating. `check` and CI build the specs and proofs too.

**Running it again.** You can rerun init at any time. It treats files in
two groups:

- Yours: `Logic.lean`, `Specs/`, `Proofs/`. Init creates them when they
  are missing and never replaces them, even with `--force`.
- leanto's: everything else. If one still holds what init wrote last
  (`logic/.leanto-init.json` keeps its hash), init brings it up to date. If
  you changed it, init keeps it and lists it, and `--force` replaces it.
  Text init added to your own files (a `.gitattributes` line, a linter
  exclude, `package.json`'s scripts) is added once, and replaced when it
  changes.

Init remembers the options you gave in `logic/.leanto-init.json`, and a
later run without them keeps them. So `init --out <new dir>` moves the
output everywhere at once: `bin/logic` (or the scripts), CI, the agents
block, `.gitattributes` and the linter excludes. Delete the old output
directory yourself, then regenerate.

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
module. With `module example.com/shop` in `go.mod` and the default
`--out gen/logic`, `bin/logic gen` runs `leanto gen Logic --to go --out
../gen/logic --module example.com/shop/gen/logic --no-go-mod`. Your code
imports `example.com/shop/gen/logic/logic`, and the runtime is
`example.com/shop/gen/logic/rt`. There is no second `go.mod` and no
`replace`, `go install …@latest` works, and `./...` holds the generated
packages. The generated code needs `go 1.23` or later in `go.mod`; `init`
says when yours is older. With `--go-module <path>` (`--go-module logic`
is the layout leanto used in 0.6.0 and earlier) the code is a module of its own
in `gen/logic/`, which your module requires with `go mod edit
-require=logic@v0.0.0 -replace=logic=./gen/logic`. Without a `go.mod`,
`init` writes that layout with the module path `logic`.

### Python layout

In a src layout (`src/<package>/__init__.py`, as `uv init --package` makes
it), `init` generates inside your package, in `src/<package>/logic_gen`.
The installed package and its console scripts can then import it as `from
<package>.logic_gen.logic import ...`. The generated code imports its own
modules relatively. The package is pyproject.toml's project name, or the
only one in `src/`. Otherwise `init` generates `logic_gen/` at the root.

### Java layout

`init` generates into `src/generated/java`, a source root of its own.
`src/main/java` stays yours, and `.gitattributes`, CI and the agents block
mark only the generated root. `init` adds that root to the build. In
`pom.xml` it uses `build-helper-maven-plugin` (`add-source`, phase
`generate-sources`); in `build.gradle`,
`sourceSets["main"].java.srcDir("src/generated/java")`.

With `pom.xml`'s `groupId` `com.acme`, the packages are `com.acme.logic`
(your rules), `com.acme.lean` (Lean's library) and `com.acme.leanto.rt`
(the runtime). This way two generated libraries never share a package
([Several Java libraries in one application](#several-java-libraries-in-one-application)).
`--package` chooses another prefix.

The template files are in [`templates/`](../templates/) (built into
leanto). The rest of this guide covers what `init` set up in detail. The
[appendix](#appendix-setting-up-by-hand) does the same setup by hand.

## Running leanto

Run `lake exe leanto <command>` in `logic/`, or `lake exe leanto-<lang>
<command>`. The per-language executables (`leanto-ts`, `leanto-rb`,
`leanto-py`, `leanto-go`, `leanto-rs`, `leanto-java`) accept every command,
but `gen` only for their own language. The scripts `init` writes use them,
since each builds one backend instead of six. You can also run leanto
without Lake.

**Without Lake: the standalone binary.** Each
[release](https://github.com/jordw/leanto/releases) includes it for
linux-x64, linux-arm64 and darwin-arm64. `bin/release` builds
`dist/leanto-<version>-<os>-<arch>.tar.gz`, which holds `bin/leanto`,
statically linked. In the dev container this is `linux-<arch>`;
`bin/release --native` builds for your own machine with your elan.

The binary saves building the command in each checkout. It still needs the
Lean toolchain installed, because it reads Init, Std and Lean's `.olean`
files from it. It also needs the host project built with `lake build`, and
that project still requires leanto's library (for `@[leanto]`) at the
binary's version. Run it in `logic/` or with `--root`:

```sh
leanto --root logic gen Billing --to rb --out app/logic/generated
leanto --version        # leanto 0.7.3 (Lean 4.36.0)
```

It finds the project's build output (`.lake/build/lib/lean`, and that of each
package in `lake-manifest.json`) and the toolchain (`LEAN_SYSROOT`, or `lean
--print-prefix` run in the project with `ELAN_TOOLCHAIN` set to
`leanprover/lean4:v4.36.0`, so elan runs exactly that Lean and never one a
`lean-toolchain` file names). It refuses a project whose `lean-toolchain`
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
leaves them out. `--json api` adds a second set for public APIs, with numbers
for `UInt8`/`UInt16`/`UInt32` and objects for `HashMap String` ([TypeScript
JSON](typescript.md#api-json-leanto-gen---json-api)); canonical codecs stay for
storage and for other leanto programs. `--runtime package` imports the runtime installed from
this repository instead of writing it ([Install the runtime](#install-the-runtime)).
If two modules would map to one file (their names differ only in case or
underscores; see docs/limitations.md), `gen` reports an error before
writing anything.

For Ruby it also writes `sig/`: RBS signatures of the generated modules and
`sig/runtime.rbs`, for `rbs` and Steep. It takes `--rb-namespace A::B`,
which nests every generated module in a module of yours. You need this
when a Lean root module is named like one of Ruby's (`Comparable`, `Set`,
`Data`); otherwise leanto refuses it.

`@[leanto]` functions check their arguments, and structures check their
fields when host code builds them, including inside lists, options and
maps ([Ruby: values the host makes](#ruby-values-the-host-makes)). A value
Lean would not accept raises `Leanto::Rt::InvalidValueError` (an
ArgumentError).

Ruby methods keep Lean's `?` and `!` (`valid?`), and `'` becomes `_prime`.
If two functions share one snake-case name (`countBelow`, `CountBelow`),
the second keeps its Lean name; a private helper gets a number instead
(`count_below_2`). `leanto gen Billing` also writes `billing.rb`, which
requires every generated file. [ruby.md](ruby.md) has the whole Ruby API.

The other commands:

| Command | What it does |
|---|---|
| `leanto list <Module>` | the declarations tagged `@[leanto]` |
| `leanto dump-ir <Module>` | the intermediate representation, as JSON |
| `leanto dump-ir --plain <Module>` | the same IR before the self tail call loop (Leanto/TailLoop.lean): the bodies lowering passes to the passes after it, as JSON; the input of translation validation (`Correctness/Validate/`) |
| `leanto dump-ir --lean <Module>` | a Lean definition `<f>_ir` for each `@[leanto]` function, from its plain IR, with each primitive written as the Lean function `Lower/Prims.lean` maps it to (`Leanto/Transcribe.lean`); a function it cannot transcribe is printed as `-- refused <f>: <reason>` and has no definition |
| `leanto validate [--verbose] <Module>` | each public function, proved or tested only and why: the check `gen --validate` labels its doc comments with ([Translation labels](#translation-labels-gen---validate)) |
| `leanto explore <Module> [<model>] [query]` | bounded exhaustive exploration of your own state machine (below) |
| `leanto check Specs Proofs` | every `Spec.*` has a proof, none uses `sorry` or a non-standard axiom (exit 1 otherwise); a proved spec whose statement says nothing (`True`, `x = x`, `P → P`) is a warning, not a failure ([vacuous specs](#contracts-what-a-generated-function-guarantees)) |
| `leanto summary Specs Proofs` | the specs as Markdown for a PR description: statement, docstring, assumptions, proof status, axioms (per function, not per module: `leanto contract`, [Contracts](#contracts-what-a-generated-function-guarantees)) |
| `leanto contract <Module> --proofs Specs Proofs [--md] [--records <file\|dir>...] [--require-spec[=one\|any\|all]] [--check <json>]` | each public function's contract: the checks its entry point runs, the specs that mention it and whether each is proved, proved under assumptions, explored within bounds or tested only ([Contracts](#contracts-what-a-generated-function-guarantees)) |
| `leanto eval <Module> <expr> [<file.json>\|-]...` | the value of `<expr>` (a Lean term, `<Module>`'s namespace open) applied to arguments read from the files (`-`: standard input), printed as one line of JSON in the generated codecs' format; [golden tests](#golden-tests-expected-values-from-lean) |
| `leanto vectors <Module> [--seed N] [--count N] [--out DIR] [--ts DIR] [--fn NAME]... [--skip-refused [--allow-partial]] [--timeout SECONDS] [--check]` | Lean's results for every exported function (`--fn` selects some), on seeded random arguments, as JSON lines in `--out`; with `--ts`, also the TypeScript test that replays them, written into `--out` beside the vector file; `--skip-refused` writes the drawable rest (exit 1 unless `--allow-partial`); `--timeout` bounds the Lean program (default 120s); `--check` compares a regeneration with the committed files ([conformance vectors](#conformance-vectors-leans-results-for-every-exported-function)) |
| `leanto replay <trace.json>...` | run traces a host recorded through the Lean workflow they name; the first step that differs, with a JSON diff (exit 1), or that they agree (exit 0); [workflows.md](workflows.md) |

[agents.md](agents.md) is a `CLAUDE.md` snippet for coding agents working
in your repository. It tells them to edit the Lean, not the generated code,
and lists these commands.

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

- `init` lists the initial states. `actions s` lists the actions enabled
  in `s`; it is a finite list, and this is where the bounds live. `step`
  gives the state after one action.
- `.invariant` properties must hold in every reachable state, and
  `.transition` properties (over `s`, the action and `s'`) on every step.
  A `.reachable` property must hold in some reachable state. If none is
  reached, the model or its bounds cannot do what they should and the
  invariants hold vacuously, so `check` fails.
- The state type needs `BEq` and `Hashable`, and `Repr` for the printed
  trace unless you give `showState` (and `showAction`). States are
  deduplicated by a 64-bit fingerprint of their own `Hashable` (a coarse
  instance merges distinct states and can hide a violation), or exactly
  with `--exact`, which `--record` always uses. A
  structure prints one field per line, and a trace shows only the fields
  each step changed.
- A configuration structure of `Nat` fields with defaults (`Config` above)
  becomes the model's command-line bounds, documented by the fields'
  docstrings. Without one, the declaration is a plain `Spec State Action`.
- `canon` maps a state to a representative of its symmetry class (for
  example, interchangeable clients sorted), so equivalent states are
  explored once. `--no-symmetry` ignores it, to check that the answer is
  the same.

`tests/host/Shop/Stock.lean` in leanto's repository is this model with
more properties and a fixed version. After `lake build`, run:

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

The queries are:

- `check` (the default): check every property.
- `violates P` and `witness P`: the shortest run that breaks, or reaches,
  one property.
- `differ P Q`: the shortest run one property allows and the other
  forbids.
- `scenario ACTION...`: whether this sequence of actions is possible, and
  which properties hold along it.
- `explore`: count the reachable states.

The limits are `--depth D`, `--max-states M` and `--timeout SECONDS`. The
last line of the output says whether every reachable state was explored or
a limit stopped the search. `--json` prints the answer as JSON.

Finding no violation proves nothing beyond the bounds explored. It is a
reason to write the proof, not a substitute for it.

`leanto explore` runs your model in Lean's interpreter, about 30 times
slower than compiled code. That is fine for thousands of states and slow
for millions. For a big model, compile the same command line into an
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
`src/rt.rs`), so there is nothing to install. With
`leanto gen … --runtime package`, leanto writes no runtime and the code
imports one installed as a package. Several generated trees (two `gen` roots, or two
projects in one app) then share one runtime: one `DecodeError`, one map
type, one copy of the code.
Every runtime installs straight from this public repository at the release
tag `v<version>`, with no registry account (the forms for leanto 0.7.3;
the version is always leanto's own):

| `--to` | install the runtime | generated code imports |
|---|---|---|
| `ts` | `npm install --save-exact @leanto/runtime@0.7.3` (published on npm at every leanto release; the release's tarball `https://github.com/jordw/leanto/releases/download/v0.7.3/leanto-runtime-0.7.3.tgz` works too) | `@leanto/runtime` |
| `go` | `go get github.com/jordw/leanto/runtime/go@v0.7.3` (or `go mod tidy`: the generated `go.mod` already requires it; Go fetches the tag `runtime/go/v0.7.3`) | `github.com/jordw/leanto/runtime/go/rt` |
| `rs` | nothing written by hand: the generated `Cargo.toml` has `leanto-runtime = { git = "https://github.com/jordw/leanto", tag = "v0.7.0", default-features = false }` (with `features = ["bigint"]` when the code uses `Nat` or `Int`), which Cargo fetches from this repository at the tag. The same crate is on crates.io from 0.7.0 on: `leanto-runtime = "=<version>"`, pinned exactly (below, "crates.io") | `pub use leanto_runtime as rt;` (host code: `<crate>::rt`) |
| `py` | `pip install "leanto-runtime==0.7.3"` (from PyPI, once published) or `pip install "leanto-runtime @ git+https://github.com/jordw/leanto@v0.7.3#subdirectory=runtime/py"` (the same line in `requirements.txt` or `pyproject.toml` dependencies) | `import leanto_rt as rt` (typed: `py.typed`; Python 3.12+) |
| `rb` | Gemfile: `gem "leanto-runtime", "~> 0.7.3"` (from RubyGems, once published) or `gem "leanto-runtime", git: "https://github.com/jordw/leanto", tag: "v0.7.3", glob: "runtime/rb/*.gemspec"` (the git form works for every release) | `require "leanto/runtime"` |
| `java` | JitPack: repository `https://jitpack.io`, dependency `com.github.jordw:leanto:v0.7.3` (Gradle: `implementation("com.github.jordw:leanto:v0.7.3")`) | `leanto.rt.*` from the jar (Java 21+) |

**Rust, `--runtime package`.** This works from 0.7.0 on, the first release
whose tag names the crate `leanto-runtime` (lib `leanto_runtime`). Earlier
releases do not resolve: their tags predate the crate's rename (it had
another name in 0.6.0), so with them generate Rust with
the default `--runtime file`, which writes the runtime into the crate and
needs no registry.

The runtime's helpers are leanto's internals and change between versions.
Generated code therefore needs the runtime of exactly the leanto version
that generated it. Pin the tag (never a branch), and regenerate and bump
it in one change. Each language checks this: code naming another version fails to
compile (`rt.Version_0_7_3` in Go, `rt::VERSION_0_7_3` in Rust,
`Rt.VERSION_0_7_3` in Java; `tsc` and pyright reject the
`requireVersion("0.7.3")`/`require_version("0.7.3")` call, whose parameter
is typed with the installed version) and, where nothing compiles it, to load
(TypeScript, Python, Ruby), naming both versions.

`--runtime file` is the default. It needs no install step and no network,
and the runtime cannot get out of step with the code. `--ts-runtime` is another name
for `--runtime` with `--to ts`.

**Availability.** These installs work from 0.3.0 on, the first release
with the package layout (the tag `v0.2.0` predates it). To use a commit
between releases, build from a checkout (`bin/release` writes the npm
tarball; the other forms take a local path or `file://` URL in place of the
GitHub one). On npm, `@leanto/runtime` is published at
every leanto release from 0.4.0 on (release.yml; npm Trusted Publishing, which
adds a provenance attestation, has not yet succeeded; see docs/findings.md).
The other registries (crates.io, PyPI, RubyGems, Maven Central, a Go vanity
path) are future work or pending their first upload. The intended names are
`leanto-runtime` (crates.io, PyPI and RubyGems alike) and
`com.github.jordw.leanto:leanto-runtime`.

**crates.io.** The Rust runtime is packaged for crates.io as
`leanto-runtime` (the `.crate` is attached to each release, and from 0.7.0 on
the release workflow's `crates` job uploads it by crates.io Trusted
Publishing, after the owner approves the job — docs/releasing.md, step 6;
proposals/crates-package.md). The name's `0.0.1` there is the maintainer's
placeholder; the first real version is the one in 0.7.0. Decision: the
generated `Cargo.toml` keeps the git-tag form above as its default, even
once the crate is on crates.io. Three reasons, in order: generated code for
a leanto that has no crates.io version (a local checkout, a pre-release)
must still build, and the git form names every commit; the git form is what
`tests/runtimes` and `bin/verify-release` exercise, so the default stays
the checked path; and a freshly generated project must not wait on registry
propagation after a release. A crate that uses generated code reaches the
runtime through it (`<generated crate>::rt`) and adds no dependency of its
own: Cargo treats the git and the crates.io source as two crates, whose
types (`Nat`, `DecodeError`) do not mix. A crate with no generated code may
depend on crates.io directly, pinned exactly, as Cargo otherwise takes a
later patch release the code rejects: `leanto-runtime = "=<version>"`, with
the same `default-features` and `features` the generated line carries. Switching the generated default
later is one line in `Leanto/Backend/Runtime.lean` plus a regeneration.

[`tests/runtimes/`](../tests/runtimes/) installs every runtime this way
from a local copy of the repository, offline, and runs two generated trees
on it. [`tests/npm/`](../tests/npm/) does the same for TypeScript.

## What gets generated

Tag the types and functions your app calls with `@[leanto]`. They are the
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
(`Ordering`, `BEq`, …), and its functions go to `internal/leanfn`. They
are exported for the other generated packages, and some update an argument
in place, so code outside the generated module cannot import them.

### Constants

A definition with no parameters, such as
`@[leanto] def freeShippingCents : Nat := 5000`, is a function of no
arguments in every language, so host code calls it with `()`:

- TypeScript: `freeShippingCents()`
- Python: `free_shipping_cents()`
- Ruby: `Rules.free_shipping_cents` (a module function, so no parentheses)
- Go: `rules.FreeShippingCents()`
- Java: `Rules.freeShippingCents()`
- Rust: `free_shipping_cents()`

The module is `Rules` in Lean and `rules` in Go and Rust.

The value is computed at each call, and no language caches the value a
host call returns. Keep a constant cheap (a literal), or cache the value
in your own code. Ruby memoizes only the constants your code does not
export, which host code cannot call. Treating constants as functions gives
every definition the same shape in the API. leanto does not yet offer an
opt-in for host code to read a constant as a value.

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

They work as map and set keys, print with `toString` and `s!"…"`, and
derive `Repr`, `Hashable`, `Ord` and `DecidableEq` in structures that hold
them. Their `+`, `-` and `*` saturate at 2⁵³ − 1 instead of growing past
it. For these numbers that never happens, and `val_add_of_le` proves it
does not where that matters. Their JSON is a plain number.

Keep `Nat` for values that are summed or multiplied without a bound you
know (money totals, scores). Convert between the two with `n.val` and
`Nat53.ofNat n` (which saturates). [typescript.md](typescript.md#plain-numbers-leantonat53-and-leantoint53)
has the details. You choose `Nat53` in Lean, when you write the type.
leanto never maps `Nat` to a smaller type at generation time, because a
`Nat` that grew past it would then give a different result from Lean.

### TypeScript: values the host makes

TypeScript's types are erased, and `any`, casts and JSON read without the
codecs let any value through. `Float` is a `number` (IEEE-754 binary64;
`Float.pow` follows the host's `Math.pow`, not bit-identical across
platforms). `Int8`..`Int64`/`ISize` are `bigint`, wrapping, with truncated
`/` and `%`.

A `@[leanto]` function checks its arguments on entry. For a value no Lean
value is like, it throws a `TypeError` or `RangeError` naming the argument
and the path. Examples are a `number` for a `bigint`, `-1n` for a `Nat`,
`300n` for a `UInt8`, an unknown tag, or a lone surrogate. By default the
check costs O(1) per argument and covers everything but list, array and
map elements. `rt.setArgChecks("deep")` checks those too, at O(size) per
call. A `match` on an unknown tag always throws. Map keys compare by their
type's declared fields, so a key with extra properties (a wider host
object) is the same key. Details:
[typescript.md](typescript.md#calling-generated-code).

### Go: values the host makes

[go.md](go.md) covers the whole Go API: types, numbers, JSON and layout.

Go cannot express some of Lean's guarantees in types. Generated code
closes the gaps where Go allows, and checks the rest where host values
enter:

- **Enums are sealed.** An enum is a struct with an unexported tag
  (`type Color struct{ tag uint8 }`) and one variable per constructor
  (`ColorRed`, `ColorGreen`). Code outside the package cannot make a value
  that is not a constructor (`Color("purple")` does not compile). The zero
  value is the first constructor, so a field left out of a struct literal
  holds that constructor. `c.String()` is the constructor's Lean name.
  Compare values with `==` and `switch`, and do not assign to the
  variables.
- **Arguments are checked.** An exported (`@[leanto]`) function checks
  what it is passed, including inside structures, lists, arrays, options,
  pairs, `Except`s, maps and the results of functions it is passed. A
  `string` must be valid UTF-8 and a `rune` a Unicode scalar value
  (`rt.IsScalar`). A union must not be `nil`, which is what a union field
  left out of a struct literal holds. A `Nat53`/`Int53` must be within
  ±(2^53 − 1), and an `Int8`..`Int64`/`ISize` in range. A `Float` is a
  `float64` (IEEE-754 binary64; `Float.pow` follows the host's libm, not
  bit-identical across platforms).

  A value that fails panics with an `*rt.InvalidValueError` naming the
  Lean type, the value and the argument (`Arg`). Values under a type
  parameter of a generic function are not looked into. The check walks the
  argument: about 27 ns per tree node, or 17 ns per string of a
  1,000-string slice, and it allocates nothing. So an exported function
  whose own work is O(1) pays O(n) for a large argument. Calls between
  generated functions of one package skip the check. The JSON encoders
  check the same things (`TryEncode` returns the error).
- **Slices are shared, never copied or written.** An exported function
  reads the slices it is passed and may keep them in its result (`Wrap(xs)`
  returns a value holding `xs` itself), so a call costs no O(n) copy. A
  Lean value never changes, so don't write to a slice after passing it
  (`xs[0] = …`), or the values that hold it change too. Pass
  `slices.Clone(xs)` if you must write to it. Generated code never writes
  to a slice it did not make itself, and never appends into the room past
  a slice's length; only a consuming entry point does that (below).
- **Equality.** `rt.HashMap` is not comparable. Go rejects `==` on it, and
  on structs holding one, at compile time; otherwise it would compare
  versions, not entries. Use `m.Equal(o, eq)` or `rt.MapEqual`. Other
  values compare with `==` as their Lean `BEq` would, as long as they hold
  no slices and no maps (Go rejects `==` on slices at compile time).
- **JSON.** The codecs (`<Type>Codec()`) define the format, and
  `encoding/json` gives the same JSON. Every generated type with a codec
  has `MarshalJSON`/`UnmarshalJSON` methods that call it, and its fields
  carry `json:"<key>"` tags with the codec's keys. The format uses
  Lean-name keys, `Nat` and `Int` as strings, `Int8`..`Int64` as signed
  decimal strings in range, `Float` as its bits (`"0x"` + 16 hex digits),
  unions as `{"tag":…}`, and maps as arrays of pairs.

  A nil union inside a value is an error, not `null`. `json.Marshal` then
  `json.Unmarshal` gives back an equal value. `json.Marshal` escapes
  `<`, `>` and `&` (`\u003c`; the same JSON value), unless an Encoder
  has `SetEscapeHTML(false)`.

  A union is an interface, which carries no methods for encoding/json. A
  constructor struct (`EventRequest{…}`, also inside an `Event` variable)
  marshals as the whole union value, `"tag"` included, and unmarshals only
  its own constructor. `json.Marshal` of a nil `Event` is `null`, and
  `json.Unmarshal` into an `Event` (or a `[]Event` field of your own
  struct) fails. Decode those with the codec (`EventCodec().Decode`, or a
  `json.RawMessage` field and then the codec). A union field of a
  generated struct is fine.

  A generic type's methods refuse with an error, because its codec needs
  the codecs of its type arguments (`PairCodec(rt.NatCodec())`).
  `rt.Option`, `rt.Except` and `rt.HashMap` on their own refuse too; use
  their codecs. Input nested deeper than `rt.MaxJSONDepth` (100,000) is a
  `DecodeError`.
- **Names.** Exported names are MixedCaps. When two Lean names would give
  the same Go name, `leanto gen` prints a warning naming both Lean
  declarations, and the outcome does not depend on declaration order:
  - A function named like a type gets `Fn`: `audit` next to `Audit`
    becomes `AuditFn`.
  - A constructor named like another declaration is `<Type>_<Ctor>`:
    `Shape.circle` next to a type `ShapeCircle` becomes `Shape_Circle`.
    A codec in the same position is `<Type>_Codec`.
  - Two types or two functions (`fooBar`, `foo_bar`) are numbered in the
    order of their Lean names (`FooBar`, `FooBar2`).

  Subscript digits become digits (`P₁` is `P1`). A collision none of these
  rules resolve is an error. Lean module names map to lowercase
  directories, and two modules equal up to case are rejected.
- **Recursion depth.** A self call in tail position is a loop; other
  recursion runs on the goroutine's stack, which grows to Go's limit
  (1 GB on 64-bit platforms). Past it the process ends with a fatal error
  that `recover` cannot catch. leanto does not change the limit
  ([limitations.md](limitations.md), "Recursion depth").

### Ruby: values the host makes

[ruby.md](ruby.md) covers the whole Ruby API: types, `PMap`, JSON, errors,
RuboCop and Steep.

Ruby has no static types, so generated code checks what host code gives
it, where it enters. For anything that is not a Lean value it raises
`Leanto::Rt::InvalidValueError`, an `ArgumentError` with `path`,
`expected` and `value`:

- **Structures and union values** check their fields when host code builds
  them. `Item.new(qty: -2)`, `Item[...]` and `item.with(qty: -2)` all raise
  (`Item.qty: expected a Nat (an Integer, at least 0), got -2`). A field
  must hold a value of its Lean type:
  - an Integer in range for `Nat`, `Int`, `UIntN`,
    `Int8`..`Int64`/`ISize` (wrapping; `/` `%` truncate, `÷0` is 0),
    `Fin n` and `Nat53`;
  - a `Float` (IEEE-754 binary64; `Float.pow` follows the host's libm)
    for a `Float`;
  - `true` or `false` for `Bool`;
  - text for `String` (converted to UTF-8 from another encoding, so
    `File.binread` data is fine), and one code point for `Char`;
  - one of the enum's symbols, or an instance of the structure or union;
  - an Array whose elements are checked the same way (and of `n` elements
    for a `Vector`);
  - `nil` or a value for an `Option`; `Ok`/`Err`, a pair, a Hash for a
    map;
  - a callable for a function, whose results are then checked.

  A structure's invariant (`pos : n > 0`) is checked too. Generated code
  builds its values with `lean_new` and `lean_with`, which skip the
  checks, so they cost nothing inside generated code. A structure or union
  inside a value is checked by its class alone, since it was checked when
  it was built.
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

[python.md](python.md) covers the whole Python API: types, constructor
classes, codecs and the JSON format, state machines, and ruff.

Python does not check types at run time, so leanto checks what host code
passes in, where it enters. Instead of computing an answer no Lean value
gives, it raises `rt.InvalidValueError` (both a `ValueError` and a
`TypeError`) naming where the bad value was:

```
leanto: Order.items[1].qty: -1 is not a Nat (an int ≥ 0)
leanto: total(xs)[2]: True is not a Nat (an int ≥ 0)
leanto: shout(s): 'caf\udce9' is not a String: it has a lone surrogate (U+DCE9 at index 3)
```

- **Where.** A dataclass your code constructs (`Item(name="pen", qty=2)`)
  checks its fields in `__post_init__`, and so does `dataclasses.replace`.
  A `@[leanto]` function checks its arguments. Nested values are checked
  too: the elements of tuples, options and pairs, the keys and values of
  maps, and the fields a generic type's arguments fix (`Box[int]` as a
  parameter checks `box.val`). A structure is checked when it is made, so
  checking stops at one. A callback you pass has each result checked.
- **What.** A `Nat` is an `int` ≥ 0 (not a `bool`), an `Int` an `int`,
  and `UInt8`…`UInt64` in range. An `Int8`..`Int64`/`ISize` is in range
  as its signed value. A `Float` is a `float` (IEEE-754 binary64;
  `Float.pow` follows the host's libm, not bit-identical across
  platforms), and `Fin n` is below `n`. A `List`/`Array` is a `tuple`; a
  `list` is refused, not converted. An enum is one of its strings and a
  union one of its classes. A `String` is a `str` without lone
  surrogates. A `surrogateescape` file name has them, so decode it with
  `errors="replace"` or reject it. A `Char` is one code point. A
  structure's invariants (proof fields, `Fin`/`Vector` bounds) must hold,
  as the JSON decoders check them.
- **Maps.** A `dict` is copied into leanto's own persistent map (`PMap`) on
  the way in, at any depth, so changing your `dict` afterwards changes
  nothing. A map generated code returned is taken as it is, so pass maps
  back as you got them. An `rt.PMap(...)` you build by hand is not
  checked; build a `dict` instead.
- **Cost.** O(1) for a structure, and O(n) for a tuple or `dict` of n
  elements (in C for numbers and strings, about 30 ns an element). A tuple
  of 64 elements or more that passed a check is remembered (the last 8 per
  type), so calling `f(xs, i)` in a loop checks `xs` once. docs/costs.md,
  "Host values", has the measurements.
- **Inside.** Generated code skips the checks: it constructs with
  `Cls.unchecked(...)` and calls `f_unchecked`, the twin of a `@[leanto]`
  function that other generated code calls. They are for values Lean
  made; neither is in `__all__`.
- **Recursion.** Generated functions run at the recursion limit the host
  set (1,000 by default); leanto does not raise it for them. A self call
  in tail position is a loop. Past the limit, an exported function raises
  `rt.RecursionTooDeepError` (a `RecursionError`) whose message and `fn`
  name it ([limitations.md](limitations.md), "Recursion depth"). The
  codecs raise the limit to 200,000 while they run and restore it when
  the last one in any thread returns (`with rt.deep:`).
- **Names.** A field named like a builtin the annotations use (`str`,
  `int`, `bool`, `tuple`, `list`, `object`, `rt`) or `unchecked` gets a
  `_` (`str_`), so `typing.get_type_hints` (dataclass tools, pydantic)
  reads the annotations right; its JSON key stays Lean's (`"str"`).
- **Type checkers.** The generated code and the runtime pass both
  `pyright --strict` and `mypy --strict` (bin/test runs both).

### Rust: calling the generated API

- Parameters are by value by default, and a host that does not opt in
  passes owned values (`step(state, event)`, `available(state, room, …)`).
  With `leanto gen --to rs --borrow-params`, a function that only reads a
  parameter borrows it instead. A `String` is borrowed as `&str` (pass
  `"text"` or `&s`), and any other type that is not `Copy` (a structure, a
  list, a map, a `Nat`) as `&T` (`available(&state, &room, …)`).

  A function that keeps or updates a value takes it by value
  (`step(state, event)`). The value is moved, so a map or an array it
  updates is updated in place when nothing else holds it. To drive such a
  function from a `&mut self` method, take the state out and put the
  result back:
  `let s = std::mem::take(&mut self.state); self.state = step(s, e);`
  This works because every type with a Lean `Inhabited` instance, derived
  or hand-written, implements `Default`.
- Lean docstrings of functions, types, fields and constructors become the
  crate's rustdoc.
- The root module's items are also at the crate root: `logic::State` as
  well as `logic::logic::State`.
- A `Float` is an `f64` (IEEE-754 binary64, edge for edge,
  [design.md §3.3](design.md)). Its `powf` follows the host's libm and is
  not bit-identical across platforms. `Int8`..`Int64`/`ISize` are
  `i8`..`i64`, wrapping with `wrapping_*`. `/` and `%` truncate like
  Lean's; `÷0` and `min / -1` go through `rt::SDiv`/`SMod`.
- Generated files start with `#![cfg_attr(rustfmt, rustfmt::skip)]`. As a
  result `cargo fmt` (with the crate a workspace member) and an editor's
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

[java.md](java.md) covers the whole Java API: types, names, numbers,
pairs, JSON, packaging and checkers.

Java packages are global to a classpath. By default the generated packages
are named after your Lean modules (`billing`, `examples`). The Lean
library helpers a library uses go into class `lean.Lean`, and the runtime
into `leanto.rt`. That is fine for one generated library. A second one,
generated separately, has its own `lean.Lean` with other helpers, and the
two break each other (`NoSuchMethodError`). Give each library its own
prefix:

```sh
leanto gen Billing --to java --out gen --package com.acme.billing
```

Every generated package then lives under the prefix
(`com.acme.billing.billing.Invoice`, `com.acme.billing.lean.Lean`), and so
does the runtime when it is written next to the code (`--runtime file`, the
default): `com.acme.billing.leanto.rt`. Two prefixed libraries share
nothing, whichever leanto version generated each. With
`--runtime package`, both use the one runtime jar (`leanto.rt`). Exactly one leanto
version can be on the classpath, and compilation checks it
([Install the runtime](#install-the-runtime)). Each library keeps its own
helpers under its prefix. JPMS modules work the same way: each library's
packages are its own. `--package` exists for Java only; Go's `--module`
plays this part there.

### Lists and maps your code passes in (Java)

Lean values never change, but a Java `List` or `Map` can. A `@[leanto]`
function keeps the lists and maps your code passes it, and a generated
record keeps its components, only if your code cannot change them
afterwards:

- A list leanto built is kept as is (O(1)).
- An immutable JDK list or map (`List.of`, `List.copyOf`, `Map.of`) is
  checked once and wrapped.
- Anything else (an `ArrayList`, a `HashMap`, a `LinkedList`) is copied on
  the way in. This applies at any depth of lists, maps, `Optional`s and
  pairs, and inside a value of a type parameter (a `Box<A>` holding an
  `ArrayList`).

So where you can, pass lists leanto returned, or immutable ones. The lists
leanto returns are read-only: their mutators throw
`UnsupportedOperationException`, and none is a view of yours. leanto does
not follow the lists a function value of yours returns to it, so keep
those unchanged.

### Values your code passes in (Java)

Java's types say less than Lean's: a `Nat` is a `BigInteger`, a `UInt8` a
`long`, a `Char` an `int`, and any reference may be null. So a `@[leanto]`
function checks the arguments your code passes, and a public record checks
its components, at any depth (list elements, options, pairs, map keys and
values). It refuses a value that is not a Lean value instead of computing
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
code skip the checks: an exported `f` is a public entry that checks and
then calls its body, `fUnchecked`. So only your calls pay, about O(1) per
argument, or O(n) the first time a list or string of yours comes in.

Not checked: a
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
is a method that takes its arguments directly. The other languages export
both forms that way.

## Golden tests: expected values from Lean

Host tests of the generated code should compare against Lean's answers,
not values someone typed. `bin/logic eval` (TypeScript:
`npm run -s logic:eval --`) prints the value of a Lean expression as JSON,
in the format the generated codecs read: strings for `Nat`s,
`[[key, value], ...]` for maps, `{"tag": ...}` for inductives.

```sh
bin/logic eval 'subtotal [{ sku := "a", unitCents := 250, qty := 3 }]'      # prints "750"
bin/logic eval discounted price.json percent.json   # files holding "849" and "15": prints "722"
bin/logic eval run test/events.json > test/golden/run.json
```

The expression is elaborated in your root module (`Logic`, with its
namespace open). Each file after it is one argument, decoded at the type
the function takes (`-` reads standard input), up to four. Arguments and
result are read and printed with `Leanto.DecodeJson` and
`Leanto.EncodeJson`. For your module's `@[leanto]` types that have
neither, `eval` derives them
(`deriving instance Leanto.EncodeJson for T`, in the generated codecs'
format). You only need to write
`deriving Leanto.EncodeJson, Leanto.DecodeJson` on other types the values
contain.

A golden test then works like this:

1. Write the input with the generated encoder, or by hand as JSON.
2. Run `bin/logic eval '<function>' input.json > expected.json`. Commit
   both files, or run it in the test.
3. Decode `expected.json` with the generated decoder and compare it with
   what the generated function returns.

The evaluation runs in Lean's interpreter (`lean --run`, a few seconds to
start). That is fine for test inputs and slow for millions of steps.
Underneath, it is `leanto eval <Module> <expr> [<file>...]`
([Commands](#commands)).

## Conformance vectors: Lean's results for every exported function

Golden tests check the values you think of. `leanto vectors` checks every
exported function on arguments you did not think of:

```sh
lake exe leanto gen Shop --to ts --out gen/ts
lake exe leanto vectors Shop --seed 1 --count 200 --out test/vectors --ts gen/ts
node --test test/vectors/Shop.test.ts
```

For each `@[leanto]` function of `Shop` (and of the modules it imports), Lean
draws `--count` argument tuples from `--seed`, calls the function, and writes
the arguments and Lean's result as one JSON line each (`test/vectors/Shop.jsonl`,
in the generated codecs' format). With `--ts`, leanto also writes
`test/vectors/Shop.test.ts`, a `node:test` file that decodes each line with the
generated codecs, calls the generated function, and checks that its result
encodes to Lean's. Nothing in either file is typed by a person: every expected
value is Lean's. The same seed gives the same file, byte for byte.

**Commit the vector files.** They are the record of what Lean says your
functions do, so review sees a change in Lean's results as a diff of
`test/vectors/Shop.jsonl`. The first line is a header
(`{"leanto_vectors":1,"dist":2,...}`): the format version and the version of the
draws. The replay test refuses a file whose versions it does not know. Run
`leanto vectors ... --check` in CI: it regenerates in memory and exits 1 if the
committed files differ from what Lean gives now (the first differing line is
printed), so a stale file fails the build instead of passing silently.

leanto refuses what it cannot draw from faithfully, with a location and a
reason, and writes nothing (exit 1). `--skip-refused` writes the rest, prints
each skipped function with its reason, and still exits 1, because a skipped
function is a surface you no longer check; `--skip-refused --allow-partial`
exits 0 for a run that accepts the gap. This version draws `Nat`, `Int`, `Bool`,
`String`, `Char`, `UInt8`..`UInt64`, `Int8`..`Int64`, `Float` (its specials
on purpose: signed zeros, infinities, NaN, subnormals), `List`, `Array`,
`Option`, enumerations, structures and unions of those. A structure's proof
fields (`pos : n > 0`) are drawn with their proofs, by rejection (up to 100
tries; a function whose invariant no draw meets is refused). Generics, refined
fields (`Fin`, `Vector`, subtypes), recursive types, and maps are refused. `--fn
NAME` selects functions. The integer draws include their edges on purpose
(0, 1, `2^32 ± 1`, `2^53 ± 1`, `2^63`, `2^64 - 1`, `2^64`, and negatives for
`Int`). If a function hangs or dies on a draw (say, building a list of
`2^64` elements), the Lean program is killed after `--timeout` seconds
(default 120) and the report names the function, the draw and the exit,
with nothing written. The design, the draws and what is left out are in
[proposals/vectors.md](../proposals/vectors.md). The vector file is
language-neutral; this version replays it in TypeScript only.

## Driving a state machine from host code

In a typical app, the state lives in host code and each request or message
applies one event, `s = step(s, e)`. In Rust, ownership already says who
holds a value. `step` takes the state by value, and a state you move in
(`step(s, e)`, or `std::mem::take(&mut self.state)`) is updated in place,
O(1) per event. A function that only reads the state borrows it (see
"Rust: calling the generated API"). In the other languages, a generated
function never updates its arguments in place, because the host may still
hold them. So a `step` that pushes onto an array in its state copies that
array on every call. That is O(n) per event and quadratic overall, where
Lean's own loop is O(1) per event.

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

`stepConsume(s, e)` returns what `step(s, e)` returns. In TypeScript,
32,000 events take 1.5 ms through `stepConsume` and 2.9 s through `step`
(docs/findings.md). Every language's consuming entry point is likewise
O(1) per event (`bin/test --perf`, `perf.hostStep`). The price is a
promise from the caller, as with a Rust move:

- pass a value nothing else holds: one your code built or decoded, or one a
  consuming function returned;
- never use the value you passed again, nor an array you read out of it
  (`const log = s.log; s = stepConsume(s, e)`: `log` may have changed), nor
  a value a plain (non-consuming) function made from it, which may share its
  arrays (`step(s, 0)` returns `s` itself).

To keep an old state, take it from a plain call
(`const before = s; s = step(s, e)` copies), or don't consume it. The
result of a consuming function owns all its arrays, and no two of its
places share one. A constant's array, or one array the result holds twice
(`(s', s'.log)`), gets a copy. So `s = aConsume(s, e1); s = bConsume(s, e2)`
chains freely, and an array it hands you beside the state stays as it was
while you go on consuming the state. Only exported functions that update
an argument in place get a consuming entry point; a function that only
reads its arguments has no `…Consume`.

What each language hands you and takes:

- **TypeScript, Go**: arrays and slices as usual. Go: a slice you keep from
  a consumed value may see appended elements past its length, or a changed
  element.
- **Ruby**: plain arrays. A frozen array you pass (a decoder's, a constant)
  is copied once, at its first update, and never changed.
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
  app::step(std::mem::take(&mut self.state), e)`. The compiler checks
  ownership, so the caller makes no promise.

A broken promise gives wrong results, not an error, so check it in tests.
Go, Java and Python have no development check. In TypeScript and Ruby,
set `LEANTO_DEV=1` in the environment (or call `rt.setDevChecks(true)` or
`Leanto::Rt.dev_checks = true`). The runtime then records every value
passed to a consuming function (TypeScript: in a `WeakSet`; Ruby: in an
`ObjectSpace::WeakMap`, by identity). It throws `rt.ConsumedError`
(`Leanto::Rt::ConsumedError`, naming the function and parameter) when one
is passed to a consuming function again. It does not see reads of a stale
value or of an array taken out of it, nor stale values passed to plain
functions. It costs a weak-set lookup per argument, plus a copy of an
argument that is itself an array, so in a development build such a
function is O(n) per call.

When the events come in a batch, a loop in Lean is still the fastest: a
`@[leanto]` function over the list of events updates in place
(docs/costs.md, "Patterns"). Its accumulator may be a structure or a pair
(`es.foldl (fun (s, out) e => …) (s, #[])`); either way the arrays in it
are updated in place. [python.md](python.md#driving-a-state-machine)
breaks down what one Python `step` costs.

Go also checks every argument on entry (strings valid UTF-8, unions not
`nil`), through slices and maps. A state holding n values that need a
check (a union, a string) therefore costs O(n) per call even through
`…Consume`, though it allocates nothing ("Arguments are checked", above).
A state of numbers costs nothing.

## Checking state you load against a proof's premise

A guarantee about a state machine usually has a premise: "if no two
confirmed bookings overlap before an event, none do after it",
`Consistent s → Consistent (step s e).1`. States that came from `step`
satisfy it. A state your app *loads* (decoded from JSON, a database, a
file someone edited) need not. The codecs check that a value has the right
shape, not that it satisfies your invariants, and the proof says nothing
about a state that breaks the premise.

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

For a database row boundary (including the schema check and a SQLite
worked example in `apps/billing`), see [adapters.md](adapters.md).

Put a spec of this shape in `Specs/` alongside the guarantee
(`def wellFormedIsConsistent : Prop := ∀ l, wellFormed l = true →
Consistent l`). Then `leanto check` keeps the check honest when either
side changes: a `wellFormed` that misses a case no longer proves.

When the premise is decidable as written (no `∀` over all `Nat`s, say), Lean
writes the check for you, and the soundness proof is one lemma:

```lean
instance (l : Ledger) : Decidable (Consistent l) := inferInstanceAs (Decidable (_ = _))

@[leanto] def wellFormed' (l : Ledger) : Bool := decide (Consistent l)

theorem wellFormed'_sound (l : Ledger) (h : wellFormed' l = true) : Consistent l :=
  of_decide_eq_true h
```

A premise over a map (`∀ r rs, s.rooms[r]? = some rs → NoOverlap rs.bookings`)
is not decidable as written. Write the `Bool` check over the map's entries
(`s.rooms.toList.all fun (_, rs) => noOverlapB rs.bookings`, which leanto
accepts because `all` ignores the order), and prove it implies the
premise. `Std.HashMap.mem_toList_iff_getElem?_eq_some` connects the two.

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

## Cost lint: superlinear Lean source

`leanto gen` also checks that your Lean source is not itself
accidentally superlinear, and warns at the declaration with the cheaper
alternative named ([costs.md](costs.md), "Cost lint"):

```
Billing/Account.lean:138:1: warning: cost lint: `Billing.Account.renew` appends to the end of a list or array (`list_append`) inside a loop, fold or recursion over it: each append copies the part built so far, so building n elements this way is O(n²). Cheaper: cons onto the front (`x :: acc`) and reverse once at the end, or push onto an Array. To silence a justified case, add `leanto_cost_lint "<reason>"` to the `@[...]` attributes of `Billing.Account.renew` (the reason is required)
```

The patterns are append-at-end in a loop/fold/recursion, list indexing
by a varying index, rescanning a list (`length`/`contains`/`elem`)
every iteration, an array update in a loop that generation will copy
every iteration because the old value is still reachable, and
`fib`-style exponential recursion. A warning does not fail translation.
`leanto gen --cost-lint=error` makes the hits errors (nothing is
written); `--cost-lint=off` turns the lint off. Where the quadratic is
justified (a digit list, a fuel-bounded loop), opt the declaration out
with a reason, which then stands in the source as documentation:

```lean
@[leanto, leanto_cost_lint "bounded by the fuel argument (periods elapsed); each step appends at most two actions"]
def Account.renew ...
```

## Proving things about your code

The code leanto translates is Lean, so you prove things about it with
standard Lean proofs. [proofs.md](proofs.md) is a short cookbook for
business rules. It covers the handful of tactics most proofs need, reading
`omega`'s counterexamples, and checking whether a spec is false. A common
stumbling block is a definition with a `let` in it.

```lean
def clampHalf (n : Nat) : Nat :=
  let half := n / 2
  if half > 10 then half else n
```

After `unfold clampHalf` the goal still has the `let` (shown as `have half :=
…`), and `split` reports that it cannot find an `if` to split. Use
`simp only [clampHalf]`, which substitutes the `let` as it unfolds, and then
`split`. Or case on the condition directly:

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

## Contracts: what a generated function guarantees

A host reviewer, or an agent writing host code, reads a generated function's
signature and one line, `Lean: Billing.renew (Billing.lean:42)`. Nothing
there says which specs constrain `renew`, whether they are proved, or what the
code checks of its arguments. `leanto contract` computes that from the specs,
their proofs and the generated entry points; `leanto gen ... --proofs` prints
it in each public function's doc comment, in every language, in the same words:

```sh
leanto contract Billing --proofs Specs Proofs          # JSON, for review and CI
leanto contract Billing --proofs Specs Proofs --md     # Markdown
leanto gen Billing --to ts --out src/gen --proofs Specs Proofs
```

```
/**
 * Lean: `Billing.renew` (Billing.lean:42)
 * Contract:
 *   checked at the call: `ms` is a Nat53 (below 2^53) (in ts, rb, py, java, go; not in rs)
 *   not checked at the call (Lean's signature requires it): `i : Fin 3`
 *   proved: Billing.Spec.neverOvercharges (Specs/Billing.lean; axioms: propext)
 *   tested only: Billing.Spec.idempotent (Specs/Billing.lean)
 *   translation: tested against Lean (conformance vectors); the proofs are about the Lean definition
 */
```

**The words.** Each spec line starts with one of exactly these (no other word
is used, and never "verified"): `proved`, `proved under assumptions` (the
statement takes an assumption kit's `Faults` as a hypothesis: [Assumption
kits](assumptions.md); the line names the kit and the faults it excludes),
`explored within bounds` (a recorded run of `leanto explore`, below, with its
bounds and state count) and `tested only` (`@[leanto_unproved]`). A function
with no spec and no exploration is `none`. The translation line is always
"tested against Lean (conformance vectors)": a proof is about the Lean
definition, not about the generated code.

**Assumptions: when a spec is "proved under assumptions".** Computed from the
statement, never declared. A *kit* is a structure named `Faults` with a
`Faults.spec` of that type (`Examples.RaftKit`); a spec that has it, or
anything in its namespace, in a hypothesis or in the type of a bound variable
(also through a helper of the spec modules) uses the kit. The line names the
kit and the faults it excludes, read from `Faults.spec` itself (the `Bool`
fields it makes `false`); two kits are both named. Those exclusions are only
what the statement assumes when it bounds the environment by `Faults.spec`
alone, written exactly `f.le K.Faults.spec = true →`. A hypothesis that uses
anything else of the kit (`K.Faults.none`, a constructor or `{ K.Faults.spec
with … }`, a field condition such as `f.loss = false`, any other definition
in the kit's namespace `K` such as `K.strict`, `f.le K.Faults.spec = false`,
a `let`-bound bound, also through a helper, or passed to one: `Under K.Faults.none p`
with `def Under b p := ∀ f, f.le b = true → p` is read as the helper's body
with `K.Faults.none` in place) may assume more, so the spec reads
`proved under assumptions (unresolved: kit K beyond its Faults.spec (…))`
and no exclusions are claimed. Fields read inside an inductive predicate's
constructors (an environment relation, `f.loss = true → …`) define what the
environment does and are not a bound; a bound written as such a predicate is
therefore not seen. A hypothesis that looks
like an environment assumption but names no kit gets `proved under assumptions
(unresolved: ...)`: a type or structure whose name or fields contain `fault`,
`assum`, `environ`, `adversar`, `byzantine`, `crash`, `lossy`, `unreliable`,
`reliab`, `network` or `partition`, a bound variable named so, or a
hypothesis about a quantified predicate (`∀ Net : _ → Prop, Net w → ...`). An
ordinary precondition (`0 < n →`, `xs ≠ [] →`, a hypothesis about a bound data
function, `Reachable s →`) does not make a spec conditional. The rule errs
toward the weaker label (a word match on an unrelated name is a false
positive). What it does not see: an environment baked into the spec's own
model (a `Step` relation whose constructors say what the network does:
`Specs/Paxos.lean`) or an environment hypothesis with no kit and none of the
words. Those specs read as the spec states them: `Specs/` review decides
whether its model is the world you run in. A spec that takes a kit but is
`@[leanto_unproved]` stays `tested only` and still names the kit. A function
with both a plain proved spec and a kit spec is `proved`, and the block lists
both lines (Fixtures/ContractKits.lean has a case of each).

**Which specs are listed.** Every `Spec.*` of the modules given to
`--proofs` whose statement mentions the function, directly or through a
definition (or inductive predicate) in those same modules, followed
transitively. leanto does not unfold a `@[leanto]` function's body: a spec
about `step` is not listed for the `apply` that `step` calls. Where the
function occurs decides what the spec says of it. In the conclusion
(`dec (inc n) = n`) the spec constrains it. Only in a hypothesis
(`succeeds n = m → 2 ≤ m`) it assumes it, and the line reads `assumes
`succeeds`: only in the hypotheses of <spec>`: it never counts as a status for
the function. The position is the same however the hypothesis is written: a
helper of the spec modules is read with its arguments in place
(`Implies (succeeds n = m) (2 ≤ m)`, with `def Implies (a b : Prop) := a →
b`, assumes `succeeds`), a `let` value and an applied `fun` take the place
of each use, and `¬ p` is `p → False`. A constant that is not unfolded (a
helper outside the `--proofs` modules, `if … then … else`) gets the weaker
reading for its `Prop` arguments: each is read as a hypothesis, unless the
constant is `∧`, `∨`, `∃`, `↔` or `decide`, whose arguments stay where they
stand (Fixtures/ContractPositions.lean). The split is about where
the function is written, not what the spec implies: `succeeds n = m → 2 ≤ m`
says as much about `succeeds` as `2 ≤ succeeds n`, and is still listed as an
assumption (the weaker label). That a spec mentions a function does not mean it constrains it
well: `f = f` mentions `f`. Reviewing the specs stays a human's job (`Specs/` is
human-owned).

**Checked at the call.** Only a `Nat53`/`Int53` argument is listed as
checked (TypeScript and Ruby check the ones the body uses, Python, Java and Go
all; Rust's entry points have no checks, its types carry the argument). A
`Fin`, `Vector` or subtype parameter and a proof argument are *not* checked
at the call by any language; the contract says so (`not checked at the call`)
rather than leaving it out. A structure's refined fields (a `Fin` or `Vector`
field, a proof field) are checked when a host builds or decodes the value; the
contract lists the argument types that carry them. The list is pinned to the
generated code by `tests/contract/drift.py`, so it cannot name a check the
code does not run.

**Long lists.** The doc comment shows at most five spec lines, strongest
first, then `and N more: <how many of each status> (`leanto contract`)`, so
the lines left out are the weakest and the block says what they are (`and 1
more: 1 tested only`). Spec lines name the spec and its file, never a line
(a host's diff would churn on every edit to the specs file); `leanto contract`
has the line.

**Failing early.** Under `--proofs`, a listed spec whose proof is missing, uses
`sorry` or a non-standard axiom fails `gen` and `contract` with the spec's
file and line, as `leanto check` does for the specs. `--require-spec` also
fails when a public function has no `proved` (or `proved under assumptions`)
spec; `--require-spec=any` accepts `tested only` and `explored within bounds`
too. A spec that only assumes the function does not count. One such spec is
enough: a function with a proved spec and a tested-only one passes, and its
status (the `leanto contract` heading and JSON `status`) is the strongest,
`proved`; the block lists every spec with its own status. `--require-spec` and
`--require-spec=one` are the same gate.

**`--require-spec=all`** asks more: every spec that mentions the function must
be proved, and none may be vacuous (below). "Proved" here is strict: a spec
`proved under assumptions` does not pass. The error names the function and
each spec that is not a proof, with its file, line and status, so one tested-only
spec fails a function that has a proved one. A spec that only assumes the
function counts as a spec that mentions it. Explorations are not specs and do
not count for `all`; a function with only explorations still fails `one`.

**What to gate in CI.** The gates are opt-in and different, so pick them
knowingly (there is no "verified" tier):

- `--proofs Specs Proofs` fails on missing proofs, `sorry` or non-standard
  axioms for the specs it lists, but does not require a function to have a
  spec.
- `--require-spec` (or `=one`) requires only *one* spec whose strongest status
  is `proved` or `proved under assumptions`; a function with a proved spec
  and a tested-only spec passes. It also counts the three vacuous shapes
  below as proved. Use it as a nudge, not as the production promise.
- `--require-spec=all` is the strict spec gate: every spec that mentions the
  function must be strictly proved (not `proved under assumptions`, not
  vacuous by the three structural checks). It still cannot judge whether a
  spec says what you meant: `Specs/` review remains human.
- `--validate` only writes translation labels into doc comments; it never
  fails a build. `--require-proved` (which implies `--validate`) is the
  translation gate: it refuses to write when an exported function is not
  proved end to end. **Today it covers TypeScript, Rust, Go, Java and Ruby**:
  the languages without a backend proof (Python) get every function refused
  with `backend: no proof of the <Language> backend yet`.
  Even for those, only functions in the checked subset and
  whose runtime primitives are linked are proved end to end, and one named
  transcription hypothesis remains ([end-to-end.md](end-to-end.md)); other
  functions are tested against Lean, not proved.

A practical production gate is `--proofs Specs Proofs --require-spec=all`
for every language, plus `--require-proved` for TypeScript, Rust, Go, Java or Ruby when the
exported functions are proved today (check `leanto validate` or the generated
doc labels first). Which functions leanto means to prove at all is the
[provable subset](provable-subset.md): `leanto list --subset <Module>` says,
in seconds and before any proof, which are in and why the others are not. Generated-code conformance still comes
from the replay/vector/fuzz suites, not from the Lean proofs.

**Vacuous specs.** A proved spec can say nothing about the function it names:
`∀ n, f n = f n` (proved by `rfl`), a statement that is `True`, and `P → P`
(a conclusion that is one of its own hypotheses). These are recognised from
the statement's expression, not its text, and `leanto check`, `gen --proofs`
and `contract` warn about each (`warning: …: proved, but vacuous: …`). It is a
warning and never a failure. `--require-spec` (one or any) still counts such a
spec as a proof, as it always did; `--require-spec=all` does not: the spec is
listed as `proved (vacuous: …)` among the specs not proved. The contract JSON
carries the reason as the spec's `vacuous` key, and the doc block is unchanged.
Only these three shapes are flagged. `f n = g n` for a `g` other than `f` is
not, and neither is a tautology written another way (`f n + 0 = f n`): the
check is structural, so review the statements themselves.

**Stale blocks.** A host commits generated code, so a block can go stale when
a spec changes. `leanto gen ... --proofs ... --check` writes nothing and exits
1 when a block already in `--out` differs from the one generated now (it
prints the first differing line), and when a committed file still has a block
that would no longer be generated (the file is now written without one, or is
no longer written at all, as `.leanto-files` lists); `leanto contract ... --check contract.json`
does the same for a committed JSON file. Run either in CI.

**Explored models (`--records`).** `leanto explore <Module> <model> [bounds]
--record explored/<model>.json` runs every property of the model (like
`check`) and writes a record: the model and its declaration, the bounds
(defaults applied) and limits, each property's verdict, the states visited and
whether the search was complete, leanto's version, and the hash of the
project's source files the model's module is built from (the module and what
it imports, transitively: files under the project root, not Lean, Std, Init,
Lake or leanto's own). It always stores exact state sets (`--exact`): a
fingerprint is the model's own `Hashable`, which may merge distinct states,
and "every reachable state" must not rest on it. The command exits 1 if a
property fails, and still writes the record. It explores the *built* model,
so it first checks, for each of those files, that Lake's trace of the build
names the file's current contents, and that Lake would not rebuild the
module or anything it imports (`lake build --no-build`, through the `lake`
running leanto), and writes nothing otherwise (`run `lake build``): a record
always describes the source it hashes.
`--records <file|dir>...` on `leanto contract` and `leanto
gen --proofs` lets the contract use records, and only a **current** one: the
version is the running leanto's, the run stored exact states, every
`reachable` property was reached (otherwise the invariants may hold
vacuously), every source file still has its recorded hash, and the build is
of those sources (the same two checks as `--record`, so reverting a source
without rebuilding does not pass). A record that is not current is reported on stderr (`stale: ...`) and
ignored, never printed as explored, and makes `--check` (`gen`, `contract`)
fail. The model's existence counts for nothing, and neither does a property
that was violated or a `reachable` one (a sanity witness, not a guarantee). A
property that held is listed, as `explored within bounds: <model> <property>
(<bounds>; N states, every reachable state | search cut short)`, on every
public function the model's declaration uses as a value, as a spec's
conclusion does: the declaration is scanned through the definitions of its
own module (the step function itself, a helper such as `spec stepFn`, a
property predicate), never into a `@[leanto]` function's body, so a model of
`step` is not attached to the `apply` that `step` calls. A function the model
only assumes (an `if` condition such as an action guard, a hypothesis) is not
listed, as a spec that only assumes a function does not count for it. Any
other use counts, the state printer (`showState`) included, and a function
reached only through a `partial` helper is not seen. A `canon` (symmetry
reduction) is trusted: an unsound one merges states the search then never
visits, so use `--no-symmetry` when in doubt. `leanto explore --check
<file|dir>...` fails when a record is stale. In a directory, JSON that does not
say it is a record (`"kind": "leanto-explore-record"`) is skipped, but a `.json`
file that is not JSON, or a record that does not decode, is reported and fails
`--check`; `--record` writes beside the target and renames, so an interrupted
run leaves the old record or none. Commit the records next to the
generated code if CI runs `--check`; they change whenever a source they name
does (tests/contract/records.sh is the worked example).

**A record is a claim, not evidence.** Nothing in it is signed, and the hash
detects a changed *source*, not a changed *record*: edit `"verdict":
"violated"` to `"holds"`, or `"complete": false` to `true`, and the contract
believes it. Review a change to a committed record as you review the code it
describes, or have CI rerun `leanto explore ... --record` and diff the result
against the committed file (without `--timeout` the verdicts, bounds and
states are deterministic; the hash depends only on the sources). Two smaller limits: a
change to a Lake dependency outside the project root, or to leanto itself
within one version, does not make a record stale.

Specs about `Billing` can be anywhere: `--proofs Specs Proofs` names the
directories (or modules) holding both the specs and their proofs, as `leanto
check` does.

## Translation labels: `gen --validate`

`leanto gen --validate` checks, for each public function, that the Lean
function equals a typed transcription of its plain IR (the IR before leanto's
stack and loop rewrite), and says so in the function's doc comment, in every
language, in one of two words:

```sh
leanto gen Billing --to ts --out src/gen --validate
leanto validate Billing          # one line per public function: proved, or tested only and why
leanto validate --verbose Billing   # and the first Lean error of each failed proof
```

```
/**
 * Lean: `Billing.renew` (Billing.lean:42)
 * leanto: translation proved (pre-pass IR = source, mechanically checked)
 */
```

A function is **proved** when Lean's automation proves its transcription equal
to it (`funext`, `rfl`, `fun_induction` with `simp_all`, and a few more
tactics, in order, `Leanto/Validate.lean`), using only Lean's classical axioms.
It is **tested only** otherwise, and the label says why: the printer refuses it
(a construct, a type or a primitive it does not transcribe yet, which
`leanto dump-ir --lean <Module>` names), or the proof does not go through. A
failed proof is never read as a wrong translation, and a proof is never
written by hand: the label is what the checker found, and nothing more.

**What the label says, and what it does not.** It is about the plain IR, not
the generated code: the printer, the primitive table and the backends are
trusted, and a bug in any of them can make a proved function's generated code
wrong. It is not a claim about the functions your code calls, unless they carry
their own label. Without `--validate` the output is unchanged. Hint lemmas
(`Correctness/Validate/Hints.lean`) are used when leanto runs from its own
repository, which has them; a host project gets the proofs that need none of
them. The numbers for leanto's own fixtures and examples are in
[findings.md](findings.md).

**`--require-proved` (TypeScript, Rust, Go, Java and Ruby today).** `--require-proved`
implies `--validate` and refuses to write when any exported function is not
proved end to end; the error gives its first failing link, and says whether
the function is outside the [provable subset](provable-subset.md) (your code
uses something leanto does not promise to prove) or in it and not proved yet
(a gap in leanto). It covers TypeScript, Rust, Go, Java and Ruby: the
languages without a proved backend (Python) get every function refused (see "What to gate in CI" above and
[end-to-end.md](end-to-end.md) for the current coverage and the named
transcription hypothesis).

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
the `.olean` format and standard library of one Lean release. With any other,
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
rev = "v0.7.3"   # a release tag, or a commit

[[lean_lib]]
name = "Billing"
```

or in `logic/lakefile.lean`:

```lean
import Lake
open Lake DSL

package logic

require leanto from git "https://github.com/jordw/leanto.git" @ "v0.7.3"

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

**5. Generate**, from `logic/`. The first `lake exe leanto` builds the
command, which takes a few minutes. `lake exe leanto-rb`, with one
language's backend, is quicker to build.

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
That can include one `Lean` module. It holds the functions from Lean's
library and leanto's helpers that the code uses and that are more than one
expression; smaller ones are written out where they are used. Use one root
module (one that imports the others) per output directory.

**6. Commit the generated code**, runtime included. The runtime is a small
file written next to the code, so there is no package to install, unless
you choose `--runtime package` ([Install the runtime](#install-the-runtime)).
Files start with `@generated`. Mark the directories as generated (e.g.
`.gitattributes`: `app/logic/generated/** linguist-generated`) and never
edit them by hand. `gen` records what it wrote in `<out>/.leanto-files`;
commit that too. On the next run, `gen` removes the files it wrote before
but no longer generates, and leaves files it did not write alone: if one
is at a path it would now write (your own `__init__.py`, say), it stops
with exit 1, names the file and changes nothing (a file identical to what
it would write is fine). A
`bin/logic` script:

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
