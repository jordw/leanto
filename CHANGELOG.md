# Changelog

All notable changes to leanto. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## Versioning

leanto is versioned `0.MINOR.PATCH` until its output settles:

- **Pin a tag.** Generated code may change between minor versions (new
  names, new runtime helpers, different formatting). A patch version only
  fixes bugs and never changes generated code that was already correct.
- **One Lean version per release.** Each release supports exactly the Lean
  version in its `lean-toolchain` (see [CONTRIBUTING.md](CONTRIBUTING.md#lean-versions)).
  Upgrading Lean means upgrading leanto.
- Regenerate your code whenever you change the leanto version, and review the
  diff: it is the change in your generated code.

## [Unreleased]

### Breaking (Java)

- Exported functions check the arguments host code passes, and public
  records their components: a negative `Nat`, a `UInt8`/`UInt16`/`UInt32`
  out of range, a surrogate `Char`, a `String` with a lone surrogate, a
  `Fin n` field out of range, a `Vector` of the wrong size, or null now
  throws `IllegalArgumentException` (`NullPointerException` for null)
  instead of giving a result Lean cannot. Migration: pass Lean values (or
  decode untrusted input with the generated codecs); catch these where
  host input is not validated yet.
- A definition that returns a function written with `fun`
  (`def adder (k : Nat) : Nat → Nat := fun x => x + k`) is exported as
  returning one: `adder(k)` is a `Function<BigInteger, BigInteger>`.
  Migration: `adder(k, x)` → `adder(k).apply(x)`.
- `Codec.decode` accepts JSON nested up to 100,000 arrays and objects (was
  512; `-Dleanto.maxJsonDepth=<n>` changes it), and `encode` throws
  `IllegalArgumentException` for a value whose JSON would nest deeper.
  Migration: none, unless you relied on the 512 limit; set the property
  to keep a lower one.
- Records of recursive types implement `leanto.rt.Rt.Deep` (a method
  `leanto$components()`) and override `equals`, `hashCode` and `toString`
  (same results as before, without recursion; `hashCode` values differ).
  Migration: none, unless you stored hash codes.
- The runtime's `Rt.inList(xs, in)`, `inMap`, `inOption`, `inPair` and
  `inResult` overloads without a `what` argument are gone (generated code
  calls the checking ones). Migration: regenerate.

### Fixed (Java)

- `equals`, `hashCode` and `toString` of a value nested thousands of levels
  deep overflowed the stack (at 1,000 levels on a 512 KB thread stack); a
  list inside a value of a type parameter was not copied, so host changes
  reached the Lean value; decoding a deeply nested document built its JSON
  path per level (quadratic).
- `Nat` division and modulo are computed on `long`s when both fit (about
  6% faster on the audit's Collatz benchmark).

## [0.3.0] - 2026-12-05

### Breaking changes since 0.2

Regenerate your code and review the diff (see Versioning); these change
what host code sees:

- Maps and sets from generated code are persistent maps (`PMap`), not host
  maps: TypeScript `rt.HashMap<K, V>` (a branded `ReadonlyMap`; tsc rejects
  a host `new Map(...)` where one is expected), Python a `Mapping`, Ruby a
  frozen-`Hash`-like `PMap` (`to_h` gives a `Hash`), Java an unmodifiable
  `Map`. Host code that mutates them or checks for `Map`/`dict`/`Hash`
  breaks.
- JSON keys and union tags are Lean's own names in every language (`get?`,
  not `get_`; `δ`, not `d`), and duplicate keys are rejected: JSON stored by
  0.2 code for such fields does not decode.
- `USize` is a `UInt64` in every language: it wraps at 2^64, and its codec
  is `UInt64`'s.
- Ruby: method names keep `?` and `!` (`foo?` was `foo_`), `'` is
  `_prime`; Lean's library helpers moved from `::Lean` (`lean.rb`) to
  `<Module>::LeanLib` (`<module>/lean_lib.rb`).
- Go: a codec's `Dec` takes a `*rt.Path` (was a `string`); Lean's library
  functions moved from package `lean` to `internal/leanfn`; the runtime
  module is `github.com/jordw/leanto/runtime/go` (was `…/runtime/go/rt`).
- Rust: types with a hand-written `BEq`, `Ord`, `Hashable` or `Inhabited`
  call it from `PartialEq`, `Ord`, `Hash` and `Default` (they were derived
  field by field), or drop the trait; recursive types hold `Arc`s, not
  `Box`es; function values are `Arc<dyn Fn(…) + Send + Sync>`; a crate
  that uses `Nat`/`Int` no longer has a `bigint` feature.
- JSON decoders check what Lean's types promise (`Fin` bounds, `Vector`
  sizes, proof fields): JSON that 0.2 decoders accepted may now be a
  `DecodeError`, and a type whose invariant no decoder can check gets no
  codec (`leanto gen` stops with a located error unless `--no-codecs`).
- Java: lists leanto builds are read-only to host code (their mutators
  throw), and lists and maps from the host are copied where they enter.
- TypeScript: exported generic functions bound their type parameters
  `extends {}` (`lastOf<bigint | null>` no longer type-checks).
- Python: the generated package raises `ImportError` below Python 3.12.
- The runtimes moved to installable layouts (runtime/go/go.mod,
  runtime/py/leanto_rt/, runtime/rb/lib/leanto/runtime.rb) and are
  versioned: generated code checks its runtime is exactly its leanto
  version.

### Added

- docs/proofs.md: a short cookbook for proving business rules (the tactics
  most proofs need, reading `omega`'s counterexamples, `simp` against
  `simp only`, constants, and finding out whether a spec is false with
  `#eval` and `decide`), linked from the guide and the Proofs file
  `leanto init` writes.
- `leanto init` and `init.sh`: one command sets up leanto in an existing
  project, for people who have never used Lean.
  `curl -sSfL https://raw.githubusercontent.com/jordw/leanto/<tag>/init.sh | sh`
  installs elan if you agree (no sudo; `--yes`), writes
  `logic/lean-toolchain` and a `lakefile.toml` requiring leanto at the
  script's tag (`--ref`, `--leanto-path`), then runs `lake exe leanto init`,
  which detects the host's language (`package.json`, `Gemfile`,
  `pyproject.toml`, `go.mod`, `Cargo.toml`, `pom.xml`/`build.gradle`;
  `--lang`), writes an example module, a spec and its proof, adds
  `logic:gen`/`logic:check` to `package.json` (or `bin/logic`), marks the
  output `linguist-generated`, adds a CI workflow and a block for coding
  agents in `AGENTS.md` and `CLAUDE.md`, then builds, generates and runs
  `leanto check`. The TypeScript import style follows `tsconfig.json`.
  Idempotent: rerunning adds only what is missing and keeps files that
  differ unless `--force`. `leanto init` also works on its own (the release
  binary, or `lake exe leanto init` in a project requiring leanto).
  Templates are in `templates/`, embedded in the binary. `bin/test` runs it
  in fresh TypeScript, Ruby and Python projects (tests/init/run.sh).
- `leanto gen --to java --package <prefix>` puts every generated
  package under a prefix (`com.acme.billing`), the Lean library helpers
  (`<prefix>.lean.Lean`) and, with `--runtime file`, the runtime
  (`<prefix>.leanto.rt`) included. Two libraries generated separately used
  to ship the same `lean.Lean` and `leanto.rt` with different contents and
  break each other on one classpath (`NoSuchMethodError`); with different
  prefixes they share nothing (with `--runtime package`, only the versioned
  runtime jar). `tests/java/packages` runs two such libraries on one
  classpath in both runtime modes.
- TypeScript: `rt.uint(bits, n)` and `rt.str(s)` for app input, beside
  `rt.nat` and `rt.int`: an out-of-range `UInt8`…`UInt64` or a string with
  a lone surrogate throws a `RangeError` at the boundary instead of flowing
  into generated code, which trusts its arguments (TS audit #15, partly).
- TypeScript: `rt.mapEquals`, `rt.valueEquals` and `rt.toMap`, to compare
  maps from generated code in host tests: `assert.deepStrictEqual` says any
  two such maps are equal (docs/typescript.md) (TS audit #6).
- Tree recursion over a recursive type (`l.size + r.size`) and mutual
  recursion (`isEven`/`isOdd`, evaluators over `mutual` types) no longer
  use the host's stack past a depth of 200: deeper calls run as a loop
  with explicit stacks (Leanto/Machine.lean), so a tree 100,000 deep works
  in every language; shallow calls cost what they did. Mutual tail calls
  are a loop. Each function of such a group gets two private helpers,
  `f.rec` and `f.loop` (`f_rec`, `f_loop`, …).
- Ruby: `sig/*.rbs`, RBS signatures of every generated module (structures
  as `Data` classes, enums as symbol unions, unions as modules their
  constructor classes include, functions and codecs) and of the runtime;
  `bin/test` validates them and runs the Ruby tests under RBS's runtime type
  checker. `leanto gen --to rb --rb-namespace A::B` nests the output in a
  host module. Union constructor classes include the union's module
  (`v.is_a?(Shape)`). `PMap` has `to_json`, `each_pair`, `dig`,
  `transform_values`, `filter_map` and Hash-returning `select`/`reject`.
  Benchmark `perf.mapGetPresent`. tests/rb/host: a host project whose
  names collide with Ruby's (audit/rb/REPORT.md).
- Proofs/Impl.lean: most of the `Leanto.Impl` definitions Lower uses in
  place of a library string function are proved equal to it (compare,
  `isNat`/`toNat?`/`isInt`/`toInt?`, `startsWith`/`endsWith`, `take`/`drop`,
  the predicate and `Char` pattern functions, `trimAscii`, `split`, and the
  `String` position functions); the rest are listed in docs/design.md §3.6
  as checked by conformance vectors only.
- String positions: `String.Pos`, `String.Slice.Pos` and `String.Pos.Raw`
  are UTF-8 byte offsets (a `Nat`) in every language, with Lean's results
  on any offset, mid-character and past the end included: `startPos`,
  `endPos`, `get`, `get?`, `next`, `prev`, `pos?`, `extract`,
  `sliceFrom`/`sliceTo`/`slice?`, comparisons, `Pos.Raw` arithmetic;
  `find?`, `find`, `revFind?` and `Pos.find` with a `Char`, predicate or
  string pattern; `split` and `splitInclusive` as a list (`.toList`,
  `.toArray`); the legacy `String.Iterator`, `splitToList` and
  `Substring.Raw`. Eight new runtime primitives (`string_get`,
  `string_find`, …): Go, Rust and Ruby use the string's own bytes,
  TypeScript, Java and Python a UTF-8 copy kept for the 4 strings used
  last. Other uses of Lean's iterators (`for` over `s.split p`,
  `s.positions`) and a slice's underlying string and bounds are rejected
  with located errors. Benchmarks `perf.posWalk`, `posFields`, `posFresh`.
- `proposals/`: proposed specs, kept proved by bin/test and the build until
  a person moves them into the human-owned `Specs/`.
- Specs: `Spec.stableAgreement` (Specs/Paxos.lean, proved in
  Proofs/PaxosStable.lean): once any Paxos node has chosen a value, no node
  ever chooses a different one, at any later point of any execution.
  `Spec.electionSafetyUnderKit` (Specs/Raft.lean, proved in
  Proofs/RaftKit.lean): election safety under every fault set no weaker than
  the Raft kit's declaration; the kit's environment relation (`World`,
  `EnvStep`, `EnvReachable`) moved from Examples/RaftEnv.lean into the spec.
  apps/refund has `Specs/Refund.lean` (`providerCallsIdempotent`,
  `providerCallsBounded`), checked by `#leanto_check_specs`.
- The TypeScript runtime as an npm package, `@leanto/runtime`, at
  leanto's own version: `leanto gen --to ts --ts-runtime package` imports
  it instead of writing `runtime.ts`, so several generated trees (or
  projects) share one runtime and its `rt.DecodeError` and maps. Every
  generated file that imports it calls `rt.requireVersion("<version>")`: a
  runtime of another version fails `tsc` and throws when the code is
  loaded. `--ts-runtime file` (writing `runtime.ts`) stays the default.
  `bin/release` packs `dist/leanto-runtime-<version>.tgz`; the release
  workflow attaches it to the release and publishes it to npm when the
  repository has the secret `NPM_TOKEN`. Not published yet.
- The TypeScript runtime exports `VERSION` and `requireVersion` (also in
  the `runtime.ts` file mode).
- `leanto explore`: bounded exhaustive exploration of your own state
  machines. Write a `Leanto.Explore.Spec` (initial states, enabled
  actions, step, and `.invariant`, `.transition` and `.reachable`
  properties), tag it `@[leanto_explore]`, and `lake exe leanto explore
  <Module> [<model>]` checks every property within the bounds and prints
  the shortest run that breaks one, one changed field per line. A
  configuration structure's `Nat` fields become command-line bounds
  (`--orders 3`). Also `violates`, `witness`, `differ`, `scenario`,
  `--timeout`, symmetry reduction (`canon`, `--no-symmetry`), and
  `Leanto.Explore.Cli.main leanto_explore_models%` for a compiled explorer
  (about 30 times faster). See docs/guide.md, "Exploring your own state
  machines".
- Assumption kits, prototyped on Raft (docs/assumptions.md): the
  environment faults the Raft spec allows as a Lean value
  (`Examples.RaftKit.Faults.spec`), proved equal to the spec's model and
  carrying election safety to every stronger fault set
  (`Proofs/RaftKit.lean`); `leanto-kit raft report` (dev package) shows
  the shortest run breaking a safety property once each forbidden fault is
  allowed; a generated host monitor (`Audit`) and a TypeScript
  conformance harness (tests/ts/raftkit) that audits a host's network and
  storage against the declaration.
- Workflows with effects (docs/workflows.md): `Leanto.Step` (`await state
  request` / `done result`) and `Leanto.Workflow` (`start`, `resume`) in
  Leanto/Workflow.lean. A workflow is a pure state machine; the host
  performs each request and resumes it with the response. In Lean:
  `Workflow.steps`/`requests` (the run for a list of responses, for specs
  over every response sequence), `steps_invariant` and
  `countP_stepsFrom_le` (the lemmas such proofs need), `Workflow.trace`
  (vectors in the format hosts record).
- `leanto replay <trace.json>... [--workflow <Name>] [--module <Module>]`:
  runs traces a host recorded through the Lean workflow they name and
  reports the first step where the host's step differs from the model's,
  with the response that led there and the JSON paths that differ (exit 1),
  or that every trace agrees (exit 0). A file may hold an array of traces.
- TypeScript: for an `@[leanto]` definition of type `Leanto.Workflow`, the
  codec module exports `<name>Recorder()`, the workflow's `start` and
  `resume` recording every step and response as a trace; the runtime gains
  `rt.Step`, `rt.WorkflowRecorder` and `rt.Trace`.
- `Leanto.DecodeJson` (Leanto/JsonDecode.lean, `deriving Leanto.DecodeJson`):
  reads the JSON encoding back into Lean values, as strictly as the
  generated decoders and with their error messages.
- apps/refund: a refund workflow (database, payment provider over HTTP with
  retries and backoff, timer, email) run end to end by TypeScript, Ruby and
  Python hosts, with proofs over every response sequence, 51 Lean-computed
  trace vectors and `leanto replay` of the hosts' traces, run by `bin/test`.
- docs/agents.md: a `CLAUDE.md` snippet for repositories that use leanto
  (edit the Lean, not the generated code; specs are human-owned; `leanto
  check`, `summary` and `replay`).
- Every runtime installable straight from the GitHub repository at the
  release tag, with no registry account: `leanto gen --runtime
  file|package` for every `--to` (`--ts-runtime` stays as another name for
  TypeScript). With `package` no runtime is written and the code imports the
  installed one: the Go module `github.com/jordw/leanto/runtime/go` (tag
  `runtime/go/v<version>`, required by the generated `go.mod`), the Rust
  crate `leanto-rt` (a Cargo git dependency written into the generated
  `Cargo.toml`, its `bigint` feature forwarded), the Python package
  `leanto_rt` (`pip install "leanto-runtime @
  git+https://github.com/jordw/leanto@v<version>#subdirectory=runtime/py"`,
  with `py.typed`), the Ruby gem `leanto-runtime` (Bundler `git:` with
  `glob: "runtime/rb/*.gemspec"`, `require "leanto/runtime"`), the Java jar
  `com.github.jordw.leanto:leanto-runtime` built by JitPack (`jitpack.yml`;
  the runtime targets Java 21), and the TypeScript tarball attached to the
  GitHub release. Generated code checks the runtime is exactly its leanto
  version: a compile error in Go, Rust and Java (`rt.Version_<v>`,
  `rt::VERSION_<v>`, `Rt.VERSION_<v>`), pyright and an `ImportError` in
  Python, a `LoadError` in Ruby. Every runtime's version is checked against
  leanto's when leanto builds. `tests/runtimes` installs each one with its
  own tool from a local copy of the repository at GitHub's layout and tags,
  with no network, and runs two generated trees on it. From this release on
  (the tag `v0.2.0` predates the layout); docs/guide.md, "Install the
  runtime".
- The release workflow pushes the Go runtime module's tag
  `runtime/go/v<version>` and publishes `@leanto/runtime` to npm with
  provenance (`--provenance`, `id-token: write`).
- docs/costs.md: what every primitive and printer pattern costs in Lean
  and in each language, marking where a language is asymptotically worse.
  `bin/test` fails when a primitive has no row; `bin/test --perf` times 28
  scaling benchmarks (Fixtures/Perf.lean) in Lean and every language and
  fails when how their time grows disagrees with the table.
- `for` loops over an `Array` (with `break`, `continue`, early `return` and
  `throw`, nested): Lean compiles them to a loop over a `USize` index,
  which leanto reads as a `Nat`. `for x in arr[a:b]` (a `Subarray`) is
  still rejected, with an error that suggests `arr.extract a b`.
- Generic code used at an `Option` type in TypeScript, Ruby and Python:
  calling your own generic function with an `Option` or `Unit` type
  argument (`lastOf` on a `List (Option Nat)`, and `lastOf (α := Option β)`
  inside generic code over `β`), and structures with a field `Option α` at
  `α := Option _`. leanto generates a copy of the function or type at the
  argument's shape, keeping its non-`Option` part as a type parameter
  (`lastOf_at_OptionT<T>`, `Holder_at_OptionT<T>`), in which `some none` is
  boxed like any nested `Option`. `Holder (Option Nat)` is
  `Holder_at_OptionT<bigint>` in TypeScript (`Holder_at_OptionT<BigInteger>`
  in Java, …), whether concrete or generic code builds it. A function that
  calls itself at a deeper `Option` (polymorphic recursion) is rejected
  with an error at the call.
- A weekly workflow (`slow.yml`) runs the scaling benchmarks (`bin/test
  --perf`) and the corpus (`bin/corpus`, informational: its report is
  kept as an artifact).
- Go: `leanto gen --to go --no-go-mod` writes no `go.mod`, for output inside the
  host's own module.

### Changed

- TypeScript: a `@[leanto]` function checks its `Nat` and `UInt8`…`UInt64`
  arguments on entry, and those fields of a structure argument, with
  `rt.nat`/`rt.uint` (which take an optional name for the message): a
  negative or out-of-range `bigint` throws a `RangeError` naming it
  (`leanto: discount: expected a natural number, got -500`) instead of
  giving a result Lean cannot (a total above its subtotal). Numbers inside
  lists and other containers are not checked (docs/typescript.md).
- `partial def` is reported while Lean elaborates the file (in the editor,
  failing `lake build`), as `Float` and the rest are, instead of only by
  `leanto gen`; the message suggests structural recursion,
  `termination_by`/`decreasing_by`, or a fuel parameter.
- `leanto init`: package.json's `logic:gen`/`logic:check` and `bin/logic`
  find `lake` in `~/.elan/bin` when it is not on PATH (a shell opened before
  init.sh installed elan); init.sh then says to open a new terminal or run
  `. ~/.elan/env`. Its "Next:" hint gives the import path relative to the
  importing file (`./logic/Logic.js` from `src/index.ts`).
- Rust: a field is moved out of a variable while another of its fields is
  still to be read (a partial move), instead of cloned: a field of a field
  updated in a loop (`{ o with inner := { o.inner with … } }`) is O(1) per
  step instead of copying it.
- Rust: a `String` parameter that a crate-internal function only reads is
  `&str` (audit/rs R16), so the generated code no longer clones a string to
  pass it. Public (`@[leanto]`) functions keep taking `String`. The
  `Option` and panicking string position functions (`p.get?`, `p.next?`,
  `s.pos? off`, …) are O(1) per call instead of copying the string.
- Rust: function values are `Arc<dyn Fn(…) + Send + Sync>` and codecs are
  `Send + Sync`, so structures with function fields and codecs can cross
  threads; the codecs of types without parameters are built once. A generic
  function that builds or takes a closure requires `Send + Sync` of its type
  parameters.
- Rust: `Nat53`/`Int53` arithmetic on host values past 2^53 − 1 saturates
  (as `Nat53.ofNat`/`Int53.ofInt`) instead of overflowing; `-x`,
  `toInt53` and `toNat53` call runtime functions.
- Rust: a string search from an offset that is not a valid position
  (mid-character, past the end) returns `None`, as Lean's search from a
  `String.Pos.Raw` does, instead of panicking.
- `leanto-explore` (leanto's own Paxos and Raft models) is built on the
  same API: the models are `@[leanto_explore]` declarations, the default
  query is `check`, and the JSON form gains `timedOut`, `timeoutMs` and
  per-step `reached`. Scenarios show reachable properties as "reached" or
  "not reached" instead of "FAILS".
- Ruby, from the audit of the Ruby backend (audit/rb/REPORT.md), each a
  wrong result, crash or load failure before:
  - generated code names `::Leanto::Rt`, `::String`, `::Array` and other
    modules absolutely, so a Lean type `Leanto` or a module `X.String` no
    longer shadows them (#2);
  - two generated trees load into one process: an identical `runtime.rb`
    is skipped, a different one raises LoadError, and Lean's library
    helpers moved from a global `::Lean` (`lean.rb`) to
    `<Module>::LeanLib` (`<module>/lean_lib.rb`) (#3);
  - `m[k]` with a membership proof no longer copies the map (#4);
  - literals print flat (`[a, b, *xs]`) and constants are computed once and
    frozen (#5);
  - deep JSON gives `DecodeError` (nesting limit 10,000, and Ruby's stack)
    and `EncodeError`, not SystemStackError (#6);
  - an exhaustive `case` raises ArgumentError for a value that is none of
    its constructors; `@[leanto]` functions check numeric arguments and
    codecs what they encode (#8);
  - `String`/`Char` arguments in another encoding are converted to UTF-8,
    invalid bytes rejected (#9);
  - method names keep `?` and `!`, `'` is `_prime`, and clashing names are
    numbered in a fixed order with a warning, so adding a function never
    takes an exported function's name (#11): `foo?` was `foo_`;
  - functions named like Ruby's module hooks (`singleton_method_added`,
    `method_missing`, …) are escaped (#12);
  - a root module named like a Ruby core module is refused (#13);
  - `getD` takes a map's lock once (#14); decoders reject duplicate keys,
    comments and `{"ok", "error"}` together (#15); compound field codecs
    are built once (#16); constants and codecs work in non-main Ractors
    (#17); the runtime gem ships its RBS (#20).
- Python: list literals print as tuple literals; generated code passes
  `mypy --strict` but for one mypy limitation (docs/limitations.md); the
  generated package raises a clear `ImportError` below Python 3.12; PMap
  reads skip the lock (3-6x faster) and codecs call nested codecs directly.
- The runtime manifests say MIT (as LICENSE does), not Apache-2.0, and
  moved to installable layouts: runtime/go/go.mod (module
  `github.com/jordw/leanto/runtime/go`, was `…/runtime/go/rt`),
  runtime/py/leanto_rt/ (a package), runtime/rb/lib/leanto/runtime.rb. The
  files written next to generated code are unchanged apart from the new
  version constants.
- The dev image has setuptools (pip builds the Python runtime offline).
- Maps and sets update in place in TypeScript, Python, Ruby, Java and Go,
  as in Lean and Rust: 16,000 inserts take milliseconds instead of seconds
  (13 s in TypeScript, 17 s in Go). An update still leaves the old map
  unchanged; the runtimes keep versions (docs/design.md §3.4). Host code
  now receives a `PMap` (TypeScript: a `ReadonlyMap`; Python: a `Mapping`;
  Ruby: reads like a frozen `Hash`, `to_h` gives one; Java: an unmodifiable
  `Map`) instead of a plain host map. This breaks host code that mutates a
  map it got from generated code, or checks that it is a `Map`/`dict`/`Hash`.
- Arrays and lists grown in a loop or a `foldl` update in place in
  TypeScript, Ruby, Java and Go, and so do arrays held in structure fields
  (at any depth) and states threaded through step functions
  (`s := step s e`, `{ s with log := s.log.push e }`) when the old value is
  not used afterwards (`Leanto/Own.lean`, an ownership analysis across
  calls). 16,000 steps of a state machine that pushes onto its state took
  quadratic time; now 0.4 to 10 ms. Functions tagged `@[leanto]` never
  update what host code passes them; internal calls that own their
  argument call a hidden variant (`step_owned`), so generated files may
  gain such functions.
- Arrays update in place in Python too, with the same ownership analysis
  as TypeScript, Ruby, Java and Go (`Leanto/Own.lean`, "Python"): an array
  only one place holds is a private list (`rt.Owned`), typed as the tuple
  it stands for, and is made a tuple again wherever other code can see it
  (`rt.freeze`, `rt.freeze_fields`, once). Public types are unchanged
  (`tuple[T, ...]`), host code only ever receives tuples, and an `Owned`
  list raises if it is ever compared. 16,000 pushes onto a state's field
  in a loop: 0.49 s → 14 ms; 16,000 `set!`s through a step function:
  1.1 s → 19 ms. Generated Python gains owned variants (`_step_st_owned`),
  `rt.own` copies on entry to loops and freezes where ownership ends.
- Lists built with `::` are linear in every language: a loop or fold that
  conses onto its accumulator, and a recursion that conses onto its own
  result (`f (x :: xs) = g x :: f xs`), keep the list reversed in an array
  of their own and push onto it. 16,000 conses took 0.3 s in TypeScript and
  Python and 2 s in Go; now about a millisecond.
- Strings built with `push` or `++` in a loop or a fold use a builder in
  Java, Go, Ruby and Python (`StringBuilder`, `strings.Builder`, a mutable
  `String`, a list of pieces): 256,000 pushes took 0.6 to 2 s, now 10 to 30
  ms.
- `#[].size` and `[].length` of an empty literal compile in Rust, and
  `[].isEmpty` in Go (they were compile errors).
- The private helper Lean's compiler specialises for a loop over a library
  type is named without its module path (`mergeEntries_LegacyRangeForInLoop`
  instead of `mergeEntries_InitDataRangeBasic0StdLegacyRangeForInLoop`).
- Fewer of Lean's library functions in the generated `Lean` module. A
  library function whose body is a single expression (`Char.isDigit`, `bne`,
  `Nat.cast`, most of the string slicing helpers) is now
  written out where it is called, and a few more are primitives in every
  language: `Int.repr`, `String.intercalate`, `List.getD`, and `Ordering.isLT`
  and its siblings. `x != y` on numbers and strings is now `x !== y` (or the
  language's own form) instead of a call through an equality dictionary. In
  the billing app, the TypeScript and Ruby `Lean` modules shrink from 105 and
  108 lines to 9 (two interfaces); across the test suite's generated code,
  the `Lean` module goes from 126 functions to 61 (TypeScript 1131 lines to
  725, Ruby 1121 to 727, Python 1044 to 660, Rust 1020 to 656, Java 1156 to
  769, Go 1131 to 710), with a new conformance case covering the helpers.
- TypeScript: a generated map or set type is `rt.HashMap<K, V>`, a
  `ReadonlyMap` with a type-only brand that only generated code and
  `rt.mapOf`/`rt.mapOfList`/`rt.setOfList` produce, so tsc rejects a host
  `new Map(...)`: with structure or pair keys a host `Map` compares keys by
  identity and lookups silently missed. Lookups with an object key on a
  host `Map` passed past the brand throw a `TypeError` (TS audit #3).
- TypeScript: exported generic functions bound their type parameters
  `extends {}`, so tsc rejects `lastOf<bigint | null>` and
  `lastOf<undefined>`, which changed what `Option` means inside (TS audit
  #12).
- Generated Java targets Java 21 (the oldest LTS with record patterns)
  instead of 25: an unused component of a record pattern is a named
  variable (`var unused`), not Java 22's `_`. bin/test and the runtime's
  `pom.xml` compile with `--release 21`.
- Go: Lean's library functions are generated into `internal/leanfn` (they were
  exported from package `lean`, owned variants that update their argument
  in place among them); package `lean` keeps the library's types.
- Go: a codec's `Dec` takes a `*rt.Path` (was a `string`): hand-written codecs
  must change their signature. `Codec.DecodeJSON` still takes a string.
- Go: `HashMap.Equal` and `rt.MapEqual` compare entries (`==` compares
  versions, now documented).

### Fixed

- Java: a Lean type or module named like a JDK type the generated code
  uses by its simple name (a game's `Character`, a `Long`, a module
  `….String`) no longer breaks compilation: boxed `Long`/`Boolean`/`Integer`,
  `Character.toString`, `String.join`, `Long.compareUnsigned`,
  `Integer.toUnsignedLong`, `Math.max`/`min`, `new StringBuilder` and the
  codecs' `String` are written `java.lang.…` where such a name hides them,
  as the other JDK and runtime types already were
  (`Fixtures/JavaNames/Types.lean`, `Fixtures/JavaNames/String.lean`).
- Java: constructors, enum constants and fields named like a type the
  generated code uses no longer break compilation. A constructor `string`,
  `list`, `pair`, `map`, `result`, `codecs`… is a record nested in its sealed
  interface, which hid `java.lang.String`, `java.util.List`,
  `leanto.rt.Pair`… inside that body; the known case, `Response.payment`
  holding a `Payment`, gave `record Payment(Payment p)`. Inside such a body
  the printer now writes those types qualified (`java.lang.String`,
  `Shadow.Payment`), and so it does for a module class named like a JDK type
  in the same package (`Fixtures/JavaNames/Ctors.lean`).
- Java: a type named like a type parameter (`A`, `B`, `T`…; Lean's `α`
  prints as `A`) is no longer hidden by a generic function's or type's own
  parameter: that parameter is renamed (`A_`).
- Java: a function named like one of `Object`'s methods (`hashCode`,
  `toString`, `wait`, `equals`…) compiles: it is exported as `hashCode_()`,
  as fields of those names already were.
- Java: a structure field named `CODEC` no longer clashes with the record's
  static codec field: the component is `CODEC_()` (its JSON key stays
  `"CODEC"`).
- Java: a string literal containing `leanto.rt.Fn` no longer makes
  `leanto gen` print a `PANIC … Nat expected` backtrace, or write an unused
  `leanto/rt/Fn9.java` for `"leanto.rt.Fn9"`.
- A `Std.HashMap` or `HashSet` whose key type has a hand-written `BEq`
  that is not equality by value (`a.s.length == b.s.length`) gave wrong
  results in every language when the table only lived in a local, built
  from `∅`, `{}` or `emptyWithCapacity`: the generated maps compared keys
  field by field and ignored the instance (`ciMap "Ab" "aB"` was `none`,
  `some 1` in Lean). Such tables are now rejected with a located error
  naming the operation and the instance, whatever form the instance takes
  (a constant, a local `let`, a derived instance on a structure with such a
  field), as they already were in a signature or through `ofList`.
- JSON decoders accepted values Lean's types exclude, in all six languages: a `Fin 3` of `7`, a `Vector Nat 3` of one element, a
  structure whose proof field is false (`pos : n > 0` with `n = 0`). Code
  proved safe for every such value then crashed (Java:
  `IndexOutOfBoundsException` in `t.cells[t.cursor]`) or returned results
  Lean cannot. Decoders now check `Fin` bounds, `Vector` sizes and each
  proof field (`decide` of it, generated as a hidden `T.<field>_ok`
  function), with a `DecodeError` at the JSON path; valid JSON is
  unchanged. A type whose invariant no decoder can check (not decidable,
  or a bound leanto cannot compute) gets no codec: `leanto gen` reports a
  located error unless `--no-codecs`. Generated code gains the
  runtimes' `finCodec`/`vectorCodec` (each language's spelling) and, for
  types with proof fields, the `_ok` functions (docs/limitations.md, "JSON
  codecs"). `Leanto.EncodeJson` encodes `Fin`, `Vector` and subtypes.
- Java: values crossing the boundary with host code.
  A `@[leanto]` function's result could be a view of the host's list
  (`xs.take 3`, `xs.extract`; a later host change threw
  `ConcurrentModificationException`), a function or record kept the host's
  own `ArrayList`/`HashMap` (a later host change broke an invariant a smart
  constructor had checked), an array built in place was returned as a
  mutable `ArrayList`, and a host `LinkedList` made index loops quadratic.
  Exported functions and generated records now keep a list or map only if
  leanto built it or it is an immutable JDK one, and copy anything else
  (into a random-access list) at any depth of lists, maps, `Option`s,
  pairs and `Except`; every list leanto builds is read-only to host code
  (`Rt.Frozen`, `Rt.Owned`; their mutators throw), and decoded maps are
  leanto maps. A list leanto built crosses back in without a copy.
- Decoding a long `Nat` or `Int` was quadratic in Java (24 s for a
  million digits), Rust (25 s: its JSON string scan re-checked the rest of
  the input for every character, which made any long string quadratic) and
  Go (1.3 s), and failed in Python past 4,300 digits with `ValueError`
  (Python 3.11+'s limit on `int`/`str` conversions), in `toString` too.
  Java, Go and Rust now split long digit strings (`hi * 10^k + lo`), Python
  converts in chunks below the limit (`rt.int_of_digits`, `rt.int_str`,
  which `Nat.repr` now prints as), and Rust scans a string's characters in
  runs. A million digits decode in 0.2 to 0.9 s everywhere. A `UIntN` of
  more than 20 digits is out of range without being converted.
- Java decoded a lone surrogate written raw in the JSON text (not as
  a `\u` escape) as `?`, since `getBytes(UTF_8)` replaces it; it is now kept,
  so the `String` and `Char` decoders reject it as they do an escaped one
  (`$[1]: a string with a lone surrogate is not a Lean String`). Go likewise
  turned bytes that are not UTF-8 into U+FFFD: a surrogate in UTF-8's form
  is now rejected the same way, other bytes are `not JSON: invalid UTF-8`.
- JSON nested more than 512 arrays and objects deep is a `DecodeError`
  (`$: nested too deeply (more than 512 arrays and objects)`) in Java and
  Rust (`rt::MAX_JSON_DEPTH`), where it overflowed the stack (Java `StackOverflowError`, Rust
  abort) somewhere between 2,000 and 10,000 levels; both count in their
  parser. (TypeScript, Go, Python and Ruby, fixed by their own audits,
  accept deeper values: any depth, 100,000, about 35,000 and 10,000
  levels.)
- `leanto check` and `leanto summary` accept paths: `Specs/`,
  `./Specs/Money.lean` and `Specs/Money` used to fail ("import failed,
  trying to import module with anonymous name").
- Python (audit/py/REPORT.md): a module that is also a package is imported correctly under an
  alias (was `from pkg import __init__`); a type parameter named like a
  class is renamed (`A_`); deep JSON decodes (iterative fallback past
  `json`'s C recursion), and hostile nesting is a `DecodeError`, never a
  `RecursionError`; decoders no longer use memory quadratic in the depth;
  codecs never lower the process's recursion limit (a race between
  threads); host `dict`s are copied where they enter and decoded maps are
  read-only; enum constants in list literals pass pyright; a value outside
  an enum or union raises `TypeError` instead of returning `None`;
  encoding a lone surrogate raises `ValueError`; `==`/`hash`/`repr` of
  deep recursive values; the runtime's UTF-8 cache under threads; tree
  and mutual recursion past 1000 levels (audit/fuzz FZ-09: the runtime
  raises the recursion limit when imported).
- Go, Rust: generic functions over a generic inductive compile (`Tree.toList`: Go
  said `cannot infer A`): a union's marker method takes its type
  parameters (`isTree(A)`), and a type parameter seen only through `none`
  or an empty collection is instantiated at `rt.Unit` (Go) or `()` (Rust,
  which failed the same way). New conformance case `generic.tree`.
- Go: JSON nested deeper than `rt.MaxJSONDepth` (100,000) is a `DecodeError`;
  1.5 MB of `[` used to end the process (a fatal stack overflow).
- Go: decoding deeply nested JSON is linear: decoders build a value's
  JSON path only when decoding fails (it was O(depth²) in time and memory:
  440 KB took 2.9 GB).
- Go encoders reject what is no Lean value (a `nil` union, an enum
  conversion naming no constructor, a rune that is no scalar value,
  invalid UTF-8) with an `*rt.InvalidValueError` instead of writing text
  that is not JSON; `Codec.TryEncode` returns it. A match meeting such a
  value panics with it, naming the Lean type and the value, instead of
  `rt.ErrUnreachable`, and a match with a wildcard no longer sends it to
  the wildcard's arm.
- Go names: a private helper named `init` or `main` (`init_`), a helper
  named like an imported package, a module ending in `.Main` (was `package
  main`), a top-level module `Rt` (was written into the runtime's `rt/`)
  all compile now.
- Go: `encoding/json` on `rt.Nat` and `rt.Int` writes what the codecs write;
  on `rt.Option`, `rt.Except` and `rt.HashMap` it returns an error (it
  wrote `{}` and read back zero values without one).
- Go: `rt.StackPop` clears the slot it pops (it kept the value alive).
- TypeScript: `String.find`/`find?`/`Pos.find` with a string pattern is
  linear on non-ASCII text (the host's `indexOf`); it compared the pattern
  at every byte offset, 2.3 s at 80 KB (TS audit #4).
- TypeScript: a map version the host keeps no longer keeps every later
  update of the map (+36 MB per 100,000 updates of a 10-key map); it holds
  O(n) (TS audit #5).
- TypeScript: the UTF-8 copies of strings whose positions were read are
  dropped once the host's synchronous code is done, instead of staying
  held by the runtime module (~200 MB after four searches in 20 MB
  strings); `TextEncoder`/`TextDecoder` are made on first use, not at
  import (TS audit #13).
- TypeScript: a bundler drops the runtime's map code (`PMap`, `ValueMap`)
  from a program that uses no map: the `console.log` hook is installed on
  the first map made instead of being a computed method name (TS audit #16).
- TypeScript codecs: `UInt8`…`UInt64` reject a string with more digits than
  the type's bound before parsing it (a 10^6-digit string took 350 ms and
  was echoed in full in the error), and a union's `tag` must be the
  object's own property, as fields already were (TS audit #17).
- A function value applied to fewer arguments than it takes (`xs.filter
  (f k)`, and Lean's own `List.eraseDups`, which crashed on every type) is
  a lambda over the missing ones in every language; applied to more, a call
  of the call (TS audit #1).
- TypeScript: declarations named like the JavaScript globals generated code
  calls (`String`, `BigInt`, `Number`, `Math`, …) get a `_` instead of
  shadowing them (TS audit #8).
- Types whose identifiers collide (`P₁` and `P₂` are both `P_`) are
  numbered (`P_`, `P_2`) in TypeScript, Ruby, Python and Java, as functions
  were (Ruby silently replaced one class by the other); type parameters that
  print alike (`{a A}`) or like a type they see (`t` beside a structure
  `T`) are renamed in every language (TS audit #11).
- TypeScript: no unreachable `break;` after a loop (TS7027 with
  `allowUnreachableCode: false`); tests/ts now type-checks with the
  audit's strictest settings (TS audit #14).
- A parameter whose Lean name starts with a character that is not a letter
  or digit (`η`) no longer collides with another once the backends prefix
  unused ones with `_` (a duplicate parameter in TypeScript, the wrong
  argument silently in Ruby).
- TypeScript: a pair's unused half in `fun (k, _) => …` is not declared
  (TS6133); a recursion through `Option.map` types its loop temporary
  (TS7022); a `BEq` instance shared between `!=` and `HashMap.insert` no
  longer reaches the insert as an argument (`rt.map_insert(inst, …)`); a
  `const` of a list of enum values is annotated (TS2322).
- TypeScript runtime: `HashMap.union` with a plain map of object keys keys
  them by value; `all`/`any` and set equality stop at the first answer
  without copying the map first.
- TypeScript codecs: values nested deeper than the JavaScript call stack
  round-trip. A `Chain`/`Tree` 100,000 deep, which Lean encodes, used to fail
  with `RangeError: Maximum call stack size exceeded` (decode at ~4,000
  levels, encode at ~9,000). The outermost `encode`/`decode` now falls back to
  an explicit work stack (generated `encodeSteps`/`decodeSteps`), and
  `rt.stringifyJson` writes JSON at any depth (Node 24's `JSON.stringify`
  overflows at 100,000). A stack overflow that remains (a hand-written codec
  that recurses) is `rt.DecodeError` (`"$: nested too deeply"`), not a
  `RangeError`. Generated codecs use `rt.uint8Codec`…`rt.uint64Codec`
  instead of calling `rt.uintCodec(b)` per value, and `rt.listCodec(c)` and
  the other combinators return one codec per argument (TS audit #9, #17).
- `USize` is a `UInt64` in every language, as in Lean on a 64-bit platform
  (the only kind leanto supports): its arithmetic wraps at 2^64 (`(1 :
  USize) + (2^64 - 1)` was `2^64`, now `0`), `USize.ofNat` wraps, the
  conversions to and from `UInt8`…`UInt64` work, and a `USize` field's
  codec is `UInt64`'s (below 2^64). The index of a `for` loop over an
  array stays a `Nat`: loops generate the same code (TS audit #7).
- Rust: `arr.set! i x` (and `eraseIdx!`, a field's `set!`)
  in a loop no longer copies the whole array: a bounds check or size read
  before the update no longer keeps it from moving.
- Rust: values of recursive types are held in `Arc`s instead of
  `Box`es, so using a subtree twice no longer copies it.
- Rust, Go, Java: `UIntN` literals in lists, arrays, maps, generic
  calls and mapped lists compile (they printed as `Nat`).
- Rust: a loop whose body builds a closure over the loop's variables
  runs as a loop (it was a recursion that overflowed the stack at 100,000
  iterations).
- All languages: `Array.modify` inside a loop no longer stores `()`
  in the array (a compile error in Rust).
- Rust: `o.getD []` prints `unwrap_or_default()`, as clippy asks.
- Rust: three ordinary `Option`/`Except` shapes no longer
  fail `cargo clippy -D warnings`.
- Rust: a type parameter no longer shadows a type of the crate with the same
  name (`α` next to `structure A`).
- Rust: doc comments carry the Lean docstring and the erased
  preconditions of each `@[leanto]` function.
- Rust: `Array.modify` cloned the element before calling `f` while the
  array still held it, so updating an array element of an array of arrays
  (`xs.modify i (·.push x)`) copied that element every time. It is now
  taken out first and updated in place when unshared.
- Rust: a JSON decoding error named a whole number past 2^53 through
  `i64`, so `1e20` was "the number 9223372036854775807" and `2^60` kept
  all its digits; it is now written as JavaScript's `String(number)`
  writes it (`100000000000000000000`, `1152921504606847000`), as the other
  runtimes' messages do.
- Rust: a generic function comparing values of a type built from its type
  parameter (`[BEq α]` code calling `xs.contains (some x)` on
  `List (Option α)`) did not compile (E0277: `A` cannot be sent between
  threads safely): it builds the `Option α` instance, a closure, whose
  builder needs `α: Send + Sync + 'static`. A generic function calling one
  that needs that bound now has it too (Fixtures/GenericOption.lean,
  `generic.hasSome`).
- Rust: a type holding itself through a generic structure that keeps its
  parameter inline in another one (`Held` in `Hold Held`, with
  `structure Hold (α) where w : Wrap α`) was not boxed: rustc E0072,
  recursive type without indirection. Parameters held inline are now
  followed through named types (Fixtures/Trees.lean, `trees.held`).
- Rust: a crate that used string positions but never named `Nat` or `Int`
  (`s.endPos.prev h`, `s.utf8ByteSize == t.utf8ByteSize`) was generated
  with `Nat` behind the off-by-default `bigint` feature and did not build
  (E0425 on `rt::str_utf8_size`). The position functions now count as uses
  of `Nat` (Fixtures/PlainStrPos.lean, built by bin/test).
- Two Lean modules whose names differ only in case or
  underscores (`HTTPServer` and `HttpServer`) got one file in Ruby, Python,
  Rust and Go (and in TypeScript and Java on case-insensitive file systems),
  and the second silently overwrote the first. `leanto gen` now rejects them
  before writing anything, naming both modules; so are Java's `A` and `A.A`
  (both `a/A.java`; Rust: both `util.rs` for `X.Util` and `X.util`) and a
  module that would overwrite a runtime file (Ruby's top-level `Runtime`).
- Rust: the generated `Cargo.toml` says `rust-version = "1.88"`
  (the runtime uses let-chains: older toolchains now get cargo's version
  message instead of syntax errors) and `license = "MIT"` (runtime/rs said
  Apache-2.0, unlike LICENSE). A crate whose code uses `Nat` or `Int` no
  longer has a `bigint` feature: num-bigint, num-integer and num-traits are
  plain dependencies, so `--no-default-features` (a dependent's
  `default-features = false`) builds it. A crate without them keeps the
  optional feature, off by default, which only adds `Nat`/`Int` to its `rt`.
- Rust: a constructor field named `out` (the encoder's buffer) made the
  generated JSON codec fail to compile.
- Rust types derived `PartialEq`, `Ord` and `Hash` field by
  field even when the Lean type has its own `BEq`, `Ord` or `Hashable`, so
  a host's `==`, `<`, `sort`, `BTreeMap` or `HashSet` disagreed with Lean.
  Now a hand-written instance is called: `PartialEq` by `BEq`, `Ord` by
  `Ord` (its ties broken field by field when `==` is structural, so that
  `Ord` agrees with `==`), `Hash` by `Hashable`, and a hand-written
  `Inhabited` gives `Default`. Where deriving would contradict Lean's `==`
  the trait is left out: no `Ord` for a hand-written `BEq` without an `Ord`,
  no `Hash` for one whose `Hashable` is missing or does not translate, no
  traits from a hand-written instance of a generic type. Generated code
  changes: such types lose those derives and gain `impl` blocks (e.g.
  `Examples.Semver.Version`'s `Ord` is semver order).
- In-place updates (TypeScript, Ruby, Java, Go, and Python now that it
  updates arrays in place): an update whose other
  arguments hold the array it updates is no longer done in place. `a ++ a`
  looped until it ran out of memory in TypeScript, and
  `a.push (fun _ => a.size)` or `a.set! i (fun _ => a.size)` changed what
  the closure saw. Only reads (a size, an element, a fold) may appear there
  now; TypeScript's `appendOwned` is also safe on `xs ++ xs`.
- JSON (all six languages): keys and constructor strings are Lean's names
  as written, as `Leanto.EncodeJson` writes them. A field `get?` was
  `"get_"` in generated codecs and `"get?"` in Lean, so each rejected the
  other's JSON; likewise constructors such as `on'`. In TypeScript and
  Python an enum value (and a union's `tag`) is now that string. An object
  with a repeated key, and an `Except` object with both `ok` and `error`,
  are rejected by every decoder, as by Lean; TypeScript has
  `rt.parseJson(text)` for JSON text, since `JSON.parse` keeps the last of
  a repeated key. Fields such as `δ`, `x'`, `_hidden` and `__proto__` are
  likewise written under their Lean names (TypeScript writes `__proto__` as
  a computed key, which a quoted one would make the object's prototype)
  (TS audit #2, FZ-03).
- `sorry` in exported code or its dependencies, proofs included
  (`Nat53.mk (max53 + 1) (by sorry)`), is a located error, as
  docs/design.md §3.6 always said; it used to lower.
- A user `@[implemented_by g]` reached by exported code is rejected
  wherever it is called (it was only caught as a call of `g` in a
  do-block's stored code, which missed an inlined `g`, while ordinary code
  translated `f` and Lean's runs used `g`). A user `@[csimp]` lemma proved
  with `sorry` or a non-standard axiom is rejected where the function it
  replaces is called (its replacement used to be lowered silently).
- `leanto check` / `#leanto_check_specs`: a second proof of a spec that
  uses `sorry` is reported (it was hidden by the good one), and a theorem
  at one universe (`Spec.p.{0}`) no longer counts as a proof of a
  universe-polymorphic spec.
- apps/billing/run.sh no longer hides a failing `leanto check` behind
  `| tail` (sh has no pipefail), and the billing proofs run
  `#leanto_check_specs`; two more such pipes in bin/test and
  tests/explore/run.sh.
- Explorer: `truncated` is true only when a new state was dropped (it was
  `states ≥ --max-states`, so a search that kept exactly every reachable
  state said it was cut short), `--max-states 0` keeps no state, and a
  state with more than 65536 events stops the search with an error instead
  of replaying a different run. The Raft model hashes its ghost elections
  as a set, as its `BEq` compares them.

### Security

- The standalone binary accepts only `leanprover/lean4:v4.36.0` (or
  `leanprover/lean4:4.36.0`, `v4.36.0`, `4.36.0`) in a project's
  `lean-toolchain`. It used to read only the version after the `:`, so
  `someone/evil-lean:v4.36.0` passed and `lean --print-prefix` made elan
  download and run that toolchain. `lean --print-prefix` now runs with
  `ELAN_TOOLCHAIN` pinned, so a `lean-toolchain` in a parent directory is
  never used either.
- `leanto gen` writes and removes only regular files inside `--out`, through
  real directories. It used to follow symlinks in `--out` (writing or
  deleting files outside it, through a symlinked directory, file or
  `.leanto-files`), and crashed with EISDIR when `.leanto-files` named `.`
  or a directory. Manifest entries with `\`, `:` or empty components are
  now ignored, along with `..` and absolute paths.
- Imports use trust level 0 instead of 1024, so declarations leanto adds
  are kernel-checked. SECURITY.md ("Running leanto on a project") says why
  every command runs the project's initializers.
- CI: every GitHub Action pinned to a commit SHA; elan installed from a
  pinned, checksummed release (`docker/install-elan.sh`) instead of piping
  `elan-init.sh` from elan's master into `sh`; `test.yml` read-only; the
  Pages write permissions only on the deploy job; `.gitignore` covers
  `.env`, keys, `.npmrc` and `.claude/settings.local.json`.

## [0.2.0] - 2026-11-30

For Lean v4.36.0. Two changes break host code (see Changed): calling an
untagged helper, and importing from Lean's library modules.

### Added

- `Fin n` and `Vector α n`. A `Fin n` is its value (a `Nat` in every
  language) and a `Vector α n` its array; the bound and the size are erased
  proofs. Fin arithmetic wraps modulo `n` as in Lean (it translates through
  Lean's definitions), `xs[i]` with `i : Fin xs.size`, `List.finRange`,
  `#v[…]`, `Vector.set`/`map`/`toArray` and `v[i]` work.
- Structures with instance parameters (`structure Map (K V) [BEq K]`): the
  instance is not part of the generated type; functions take it as an
  argument, as before.
- Nested and mutual inductive types: `inductive Tree | node (label :
  String) (children : List Tree)`, types nested through `Array`, `Option`
  and pairs, and `mutual` blocks of types, with functions over them
  (mutual and structural recursion, `attach`, `for` loops). Generated code
  sees `List Tree` as a list of trees; Rust boxes fields that hold a type
  of their own cycle inline. `deriving Leanto.EncodeJson` derives a whole
  mutual block, and the TypeScript and Rust JSON codecs handle these types.
- **Nested `Option` in TypeScript, Ruby and Python:** `Option (Option α)`,
  `Option Unit`, and `find?`, `head?`, `getLast?`, `filterMap`, `Option.map`,
  `getD`, `HashMap.get?`/`m[k]?` and `alter` on lists and maps of `Option`s.
  An `Option` whose argument is an `Option` or `Unit` boxes its value
  (`{ some: v }` in TypeScript, `Rt::Some` in Ruby, `rt.Some` in Python), so
  `some none` and `none` stay apart; every other `Option` is unchanged. The
  TypeScript codecs read and write it as `{"some": v}`
  (`rt.boxedOptionCodec`), as `Leanto.EncodeJson` does. Your own generic
  functions and types used with an `Option` as the type argument are still
  rejected, with an error that says so.

### Changed

- **`@[leanto]` is the generated API (breaking for host code).** Only
  tagged declarations, and the types their signatures use, are public;
  everything else leanto generates is private, as far as each language
  allows (not exported in TypeScript, `pub(crate)` in Rust, unexported in
  Go, `private` or package-private in Java, `_`-prefixed and outside
  `__all__` in Python, `private_constant`/`private_class_method` in Ruby;
  docs/guide.md, "What gets generated"). Host code that calls an untagged
  helper no longer compiles: tag the helper `@[leanto]`. `@[leanto private]`
  checks a declaration like `@[leanto]` but keeps it private, and it is
  generated only when something uses it; a Lean `private def` is private.
  JSON codecs are generated for public types only, and never for type-class
  dictionaries (`Inhabited`, `BEq`).
- **Lean's library code is one file**: what used to be one file per Lean
  library module (`Init/Data/List/Basic.ts`, `init/prelude.rb`, …) is now
  `Lean.ts`, `lean.rb`, `lean.py`, `lean/Lean.java`, Go package `lean` and
  Rust module `lean`. Host code that imported one of them (for example
  `Ordering` or `BEq`) imports it from there.
- `rt.optionCodec` in TypeScript now throws on a nullable inner codec: use
  `rt.boxedOptionCodec`, which works on the boxed values.
- JSON codecs for Java and Go, the TypeScript and Rust codecs' encoding and
  errors exactly (docs/design.md §3.5): `LineItem.CODEC`, `toJson()` and
  `LineItem.fromJson(text)` in Java (`leanto.rt.Codecs` for the builtin
  types), `cart.LineItemCodec()` in Go (`rt.NatCodec()`, …). No dependency;
  `--no-codecs` leaves them out.
- **JSON codecs for Python and Ruby:** every generated type has a
  `<type>_codec` (Python: an `rt.Codec` object, or a function of its
  parameters' codecs if it is generic; Ruby: a module function), with
  `encode`/`decode` on JSON text and `encode_value`/`decode_value` on parsed
  data. The text is Lean's `Leanto.encodeJson` and the other languages'
  codecs', character for character; decoders reject malformed input with the
  same messages and JSON paths. A nested `Option` is `{"some": v}`
  (`boxed_option_codec`), as in TypeScript. Standard library only.
  `--no-codecs` leaves them out.
- Lean's string slicing and pattern functions, in every language: `take`,
  `drop`, `takeEnd`, `dropEnd`, `takeWhile`, `dropWhile`, `takeEndWhile`,
  `dropEndWhile`, `dropPrefix?`, `dropSuffix?`, `dropPrefix`, `dropSuffix`,
  `trimAscii`/`trimAsciiStart`/`trimAsciiEnd`, `contains`, `any`, `all`,
  `replace` and `String.isPrefixOf`, on a `String` or a `String.Slice`,
  with a `Char`, `Char → Bool` or `String` pattern; `startsWith`/`endsWith`
  now also take a predicate. A `String.Slice` is represented by its
  contents (`copy` and `toString` are free); code that takes a slice apart
  (its byte positions) is rejected. Counts are code points in every
  language, as in Lean.

### Fixed

- TypeScript: array literals of union values (`#[.num 1, .null]`) no longer
  fail to type-check, and neither do loops that copy a union-typed
  variable they reassign (TS7022).
- Go: a tail-recursive function matching on a parameter it passes on
  changed no longer fails to compile.
- `acc ++ [x]` was translated through Lean's `List.appendTR` (which Lean's
  compiler substitutes for `List.append`), rebuilding the list on every
  append: 2,000 appends took 8 s in TypeScript. It and the other
  tail-recursive versions of mapped list functions now use the host's
  operations, and their library helpers no longer appear in the output.
- Rust: updating a map or list held in a structure field (`{ t with m :=
  t.m.insert k v }`, also nested) copied the whole collection on every
  update, quadratic in a loop (16,000 inserts: 3 s, now 3 ms). The field is
  now borrowed where it is read and moved where it is updated.
- A type parameter no field uses (`structure Tagged (α : Type) where n :
  Nat`) no longer breaks the generated Rust (E0392) or strict TypeScript
  (unused type parameter): `leanto gen` drops such parameters, and function
  type parameters that then appear nowhere, in every language.

## [0.1.0] - 2026-11-30

The first release, for Lean v4.36.0.

### Added

- **JSON codecs for Rust:** every generated type has a `<type>_codec()`
  (taking its parameters' codecs if it is generic), and `to_json` /
  `from_json` when it has no parameters. The text is the TypeScript codecs'
  and Lean's `Leanto.EncodeJson`'s, character for character; decoders
  reject malformed input with the same messages and JSON paths. No new
  dependency. `leanto gen --to rs --no-codecs` leaves them out.
- **`Leanto.Nat53` and `Leanto.Int53`:** integers of magnitude up to
  2⁵³ − 1, generated as the host's plain number type (`number`, `u64`/`i64`,
  `long`, `uint64`/`int64`, `int`) instead of a big integer. Arithmetic
  saturates at the bound; `Nat53` subtraction truncates at zero; division is
  Lean's. JSON is a plain number.
- **Native equality on enums:** `=`, `≠` and `==` on an enum with derived
  `DecidableEq`/`BEq` generate `===`/`==`; `if a = .close` no longer fails
  (`getObjTagNat`).
- **Six backends from one Core IR:** `leanto gen <Module> --to ts|rb|py|java|go|rs`.
  Output type-checks under each language's strictest checker (tsc strict,
  `ruby -wc`, pyright strict, `javac -Xlint:all -Werror`, gofmt/go vet/staticcheck,
  `cargo clippy -D warnings`) and ships with a small runtime file that restores
  Lean's semantics (natural-number subtraction, Euclidean division, wrapping
  `UInt`s, code-point strings, arbitrary-precision integers).
- **Elaboration-time checks:** `@[leanto]` rejects unsupported constructs while
  Lean elaborates the declaration, with a location and a reason
  (`leanto.check.warn`, `leanto.check false` to soften or turn off).
- **Specs and proofs workflow:** `leanto check Specs Proofs` pairs every
  `Spec.*` with a proof and rejects `sorry` and non-standard axioms
  (`@[leanto_unproved]` marks tested-only specs); `leanto summary` prints the
  specs as Markdown for a pull request.
- **JSON codecs for TypeScript** (`<Module>.codec.ts`), checked against Lean's
  own `Leanto.EncodeJson`; `--ts-imports ts|js|bare`; `rt.nat`, `rt.int` and
  `rt.toNumber` for the `bigint` boundary.
- **Using leanto from another project:** as a Lake dependency, or the
  standalone binary from `bin/release` (`--root`, `--version`, a toolchain
  check against the host's `lean-toolchain`).
- **`leanto-explore`:** bounded exhaustive exploration of the example state
  machines, with shortest counterexamples.
- **Examples** with proved specs: Paxos agreement, Raft election safety,
  feature-flag rollouts, money formatting, Luhn and IBAN, semantic versions,
  an OR-Set CRDT.
- **`apps/billing`:** a realistic subscription billing app (plans, proration,
  coupons, tax, credit, invoices, refunds, dunning) laid out as a host
  project, with TypeScript and Ruby host code and 122 Lean-simulated customer
  histories replayed in all six languages.
- **A demo site** (`demo/`, `demo/build`): one page per example and a billing
  portal, each running the generated TypeScript, published to GitHub Pages.
- **Measurement:** the VERINA corpus (`bin/corpus`): 163 of 170 programs
  translate; every one that runs gives Lean's results in all six languages.
- **CI** runs `bin/test` on every push and pull request.

### Changed

- The explorer is its own executable, `leanto-explore`, so `lake exe leanto`
  in a host project builds only the compiler.
- Generated names are relative to the longest enclosing namespace of their
  module: `namespace Billing` in `Billing/Sim.lean` gives `simulate`, not
  `Billing_simulate`.
- `gen` records what it wrote in `<out>/.leanto-files` and removes the files it
  no longer generates (never files it did not write).
- `Examples/Billing.lean` is now `Examples/Cart.lean`.

### Fixed

- **Deep recursion no longer crashes generated code.** A function recursing
  once per element with work after the call (`x + f xs`, `x :: f xs`) ran out
  of host stack at about 1,000 elements in Python and 10,000 in JavaScript.
  It is now a loop with explicit stacks in every language (tail calls were
  already loops).
- `String.toNat?`, `toInt?`, `isNat`, `isInt`, `startsWith` and `endsWith`
  (with a `String` or `Char` pattern) translate, with Lean's exact rules.
- Helpers that no exported function reaches are no longer generated (for
  example `Ordering_ctorIdx`, left unused once a comparison became `===`).
- Several `let x := match …` in a row no longer fail with "a jump past an
  enclosing join point".
- Fields or constructors whose names collide in generated code (`a'` and
  `a_`; `fooBar` and `foo_bar` in Ruby, Python, Rust and Go) are rejected
  instead of silently producing a type with duplicate fields.
- `leanto check` and `leanto summary` honour `--root`, so they work from the
  standalone binary.
- leanto's own `Specs` and `Proofs` libraries no longer claim a host project's
  `Specs.*` and `Proofs.*` modules.
- `bin/dev` rebuilds the dev image when `docker/` changes.
