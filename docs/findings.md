# leanto: findings

A dated log of what was learned building leanto: spikes, backend notes,
measurements, bugs and open questions, newest first. Section numbers (§N)
refer to design.md. Paths are as they were when an entry was
written: before 2026-11-28 the test inputs (Spike, Lib, Classes, Numbers,
Collections, Regress, Edge, EdgeClosures, Unsupported) lived in `Examples/`
and the explorer in `Explore/` (`lake exe explore`); see "Layout" in the
archive.

## How this file is organised

- This file holds the current entries (back to 2026-12-06), newest first.
  It aims to stay under about 1,500 lines.
- Older entries (2026-12-06 and earlier, back to 2026-11-27) are in
  [archive/findings-2026-11-27_2026-12-06.md](archive/findings-2026-11-27_2026-12-06.md),
  verbatim and in their original order. Entries are never edited, merged
  or dropped when they move; only the headers change.
- To find something: search this file and the archive for a date, a title
  word or a path. Each entry starts with `- **<title> (<date>).**`.

## Adding an entry

Add one entry at the top of the entries below (newest first), in the
same form: `- **TypeScript: function bodies go IR -> syntax tree -> text; the semantics of the tree, and what is not yet proved (2026-12-12).**
  Link 3 of proposals/proofs-0.8.md, for TypeScript. `Leanto/Backend/TSAst.lean`
  is the tree of the subset the backend writes for a body, `TSLower.lean` the
  pure translator IR -> tree (structural recursion, so the proofs can unfold
  it; `none` for what is outside the subset), and `TS.lean` prints a tree by
  concatenation (parentheses are explicit `paren` nodes the translator put
  where the old printer's precedence would). `Correctness/Target/TS/Sem.lean`
  evaluates the tree (depth-indexed, `Option`-valued; host operators are
  definitions marked `-- model:`; the runtime calls are the Lean functions of
  `Correctness/Runtime/TS.lean`), `Mono.lean` proves a result at some depth
  stays at every greater one, `Rep.lean` relates IR values to host values.
  - Byte-identity: `leanto-target-ts compare Fixtures` prints every module twice
    (old printer, tree printer): 114 files, 266 of 1564 functions come from a
    tree, 0 files differ. `bin/gen-diff origin/main` is the check on the whole
    generated output.
  - Round trip: `tests/target-ts/check.mjs` parses the printed text with
    `ts.createSourceFile` and converts each body back to the dumped tree:
    266 functions, 0 differ (negative control: a tampered tree is caught).
  - Conformance: `leanto-target-ts-conform` draws arguments for the translated
    functions with scalar/string/list/array/pair parameters and runs each call
    through the IR evaluator and the tree evaluator (506 agree, 198 results of
    struct/option type not compared, 0 differ), and `conform.mjs` runs the
    printed function in node against the tree evaluator's result: 578 calls
    compared, 578 agree. This found one thing the model had wrong: the host
    names a field `tag` as `tag_` (`Common.fieldId`), so the tree's semantics
    applies `fieldId` to member and object property names, and the translator
    refuses a field named `tag_` (the only collision).
  - Coverage (`leanto-target-ts coverage Fixtures`): 199 of 1564 functions are
    translated with every callee translated (the functions a full simulation
    theorem would cover; 87 of them are proved today, 2026-12-14). The rest: 266 have a uintN/sintN/Float/function type in their
    signature, then list_cons 91, index_zero 85, lambdas 79, stack_new 74,
    list_foldl 54, other 53, list_map 39, nat_repr 38, map_empty 30, ...
    (the command prints the list); 63 are translated but call a function
    outside the subset.
  - **Proved** (`Correctness/Target/TS/Sim.lean`, `IRInv.lean`; `#print axioms`:
    propext, Classical.choice, Quot.sound): `sim_pure` (a variable, a `Nat`/`String`/
    `Bool` literal, or `nat_add/mul/eq/lt/le`, `string_append/eq` of two such: if the
    IR evaluator returns `v`, the tree evaluates at some depth to a host value
    representing `v`), `sim_straight` (lets of such, then a return) and `sim_call`
    (for a function whose body is that and which `lowerFn` takes: if
    `evalCall p f args fuel = .ok v`, then `tsCall tp n f targs = some tv` with
    `Rep ty v tv`, for representing arguments). 2026-12-14 the fragment grew by
    structure/enum/union constructors and field reads (in `sim_pure`) and by `if`
    (both branches returning, not an `else if` chain; and a guard `if c then ...`
    followed by the rest, in `sim_straight`): 87 of the 1568 Fixtures functions are
    of that shape (`leanto-target-ts coverage`; 49 before). An enum construct is now
    refused when its tags collide, as a union already was.
  - **Update 2026-12-14** (`Stmt.lean`, `Calls.lean`, `Match.lean`, `Loops.lean`): the
    statement theorem `sim_stmt`/`sim_block` (mutual) covers `let`, `var_`, `declare`,
    `assign` (one target or several), `return`, `continue`, `if` (all five lowered shapes,
    `else if` chains), `loop` (`sim_loop_run`, by induction on the depth) and `match` on an
    enum or a union with no default (`sim_match_core`: the arm chosen by constructor name is
    the `switch` case chosen by label, given `armsCoherent`; `terminates` is structural, so an
    arm needs no `break`). `sim_calls`/`sim_call` cover calls to covered functions and
    recursion, by strong induction on the call depth (`CallsOK`). The expressions
    (`sim_pure`): variables, literals, field reads, constructors, calls, the binary
    `nat_*`/`int_*`/`string_*` operators, `bool_and`/`bool_or` (lazy), the runtime calls
    `nat_sub/div/mod` and `int_div/mod` (the Lean functions of `Correctness/Runtime/TS.lean`,
    `natSub_correct` ...), `bool_not`, `int_of_nat`, `int_to_nat`, `int_nat_abs`,
    `list_length`, `array_size`, `prod_mk/fst/snd`, `except_ok/error`, `list_nil`,
    `array_empty`. The checker `goodB` is a Bool function with a soundness theorem and the
    coverage command counts with it: **196 of the 1568 Fixtures functions are proved through
    link 3** (87 before this branch's second session; 106 after the first). Of the 199 the
    translator accepts with every callee translated, 3 are not proved: each is a `match`
    with a default (or on a non-variable). The default runs when no arm matches, which for
    a value the IR does not type-check (a list, an option) differs from the tree, whose
    `switch` faults; closing it needs the scrutinee's type, which the IR evaluator does not
    check. The rest of the 1568: 266 have a `uintN`/`sintN`/`Float`/function type in the
    signature; then `list_cons` 92, `index_zero` 85, lambdas 79, `stack_new` 74,
    `list_foldl` 54, `list_map` 39, `nat_repr` 38, `map_empty` 30, ...; 63 are
    translated but call a function outside the subset.
  - Trusted/modelled: the host operators (`strictEq`, `+`, `<`, member, `in`,
    the tag), `fieldId`, the exported functions' argument checks (`rt.ck*`, printed
    outside the tree), identifier resolution (`useSymbol`), that a `const` is
    never assigned (the translator guarantees it), `uniqueLocals` (the identity
    here), and the printer being a plain concatenation.
  - If proofs-m3-lazy-bool lands, `bool_and`/`bool_or` become lazy in the IR
    evaluator and the tree's `&&`/`||` already is; the tree evaluator
    short-circuits.

- **Local `let` functions accepted by zeta/beta; function parameters refused by name (2026-12-18).** `let f := fun …; body` (and `let g := h x`, a partial application) is now substituted into its body at every depth -- under binders and inside arguments, not only when the `let` heads the term being translated -- and beta-reduced at its call sites, in both `gen` and `prove` (`zeta` in `Leanto/Small/Translate.lean`, applied over `norm` at each pass's entry). The substitution is restricted to lets whose type is a function type and not a Prop (plus the type/`String.Slice` lets `norm` already substituted at the head), and it is definitional, so the kernel proofs still check (`--verify`). Before this, a let-bound function that reached translation as a local variable was refused with a bare "no rule for `f x`"; now `Small/Fixtures/LocalFns.lean` (capturing lambda used in `any`/`filter`, used twice, nested, partial application, inside a match arm) runs in all six languages. A function *parameter* (a callback) stays refused until 0.9, but `view` now names it: "`isCred` is a function passed in as a parameter: leanto calls only definitions. Define it with `def` or in a `where` clause and pass what it uses as arguments (callbacks are planned for 0.9)" -- checked in `Small/fixtures.sh` beside the existing Refused grep, with a callback case in `Small/Fixtures/Refused.lean`. Guess/limit: zeta duplicates the let value at each use, which is fine for the small lambdas and partial applications people write locally, but a large value used many times under binders could blow up term size; no such case is in the tree today.

- **Two 0.8 bugs: `gen`'s refusal was an uncaught exception; `init` wrote beside a nested host (2026-12-18).** Both reported against this tree. (1) `gen` overwriting a user's file: on this tree the guard already existed and worked -- `writeOut` (Leanto/Cli.lean, since 2026-12-11, with staging-directory writes and renames since 2026-12-15) checks every target before writing or removing anything, refuses a file not in `.leanto-files` that differs from what would be written, and accepts a byte-identical one; the reported repro's `fixtures/contract_kits.py` is not even a path `gen Fixtures.ContractPositionsLib --to py` writes, so it was left alone (the generated subdirectory path `fixtures/contract_positions_lib.py` was refused correctly too). What was actually wrong: the refusal reached the user as `uncaught exception: ...`. `gen` now catches it at the `writeOut` loop, prints `error: <module>: <path and reason>` and exits 1. New `tests/genout/foreign.sh` (in its own file, wired into the checks lane beside `run.sh`) covers the subdirectory path, the non-target file left alone, and the byte-identical file accepted; the uncaught-exception assertion fails on the old code. (2) `init` without `--dir` in a repository whose host project is nested (`web/package.json`, or `apps/web`): init finds its host only at the current directory (or the parent of a Lake-project current directory) and never searches subfolders, so it treated the repository root as the host and wrote `logic/` beside the nested project -- silently when `--lang` was passed, and with a generic no-marker error otherwise. Chosen fix: refuse, rather than auto-detect the nested host -- a repository may hold several nested projects, and silently picking one could wire the wrong one. When there is no marker at the host, no `.leanto-init.json` from a previous init at `host/dir`, and no explicit `--dir`, `configure` names the host-looking directories one or two levels down (`web (package.json)`, `apps/api (go.mod)`) and says to pass `--host <candidate>` or `--dir <candidate>/logic`; a root-marker host with nested examples is unaffected, as is a rerun from inside `logic/`. New `tests/init/nested.sh`, in the init lane. Limit: candidates deeper than two levels are not named (the old generic error still applies there without `--lang`).

- **Managed Lean setup for new and cloned hosts, plus the cleanup review (2026-12-17).**
  `leanto init` now commits `logic/bootstrap.sh` (embedded from
  `templates/bootstrap.sh`, the one canonical copy) and every generated
  command goes through it: it reads `lean-toolchain`, reuses a warm
  `$ELAN_HOME` with no network or consent, and otherwise installs the
  pinned, checksummed elan v4.4.0 (`--no-modify-path`) and the pinned
  Lean under a mkdir lock, after consent (interactive, or
  `LEANTO_BOOTSTRAP_YES=1`/`CI=true`). `init.sh` installs the same
  pinned elan instead of piping elan's master branch into sh, and the
  new `npm/leanto/` launcher (`npx leanto init`) seeds the smallest
  project and forwards to the matching release's `leanto init`. The
  npm name `leanto` was 404 when checked (unregistered); publication
  is a separate maintainer step (npm/leanto/README.md) — tests pack
  and run a local tarball only.
  A review of the first version found real first-run bugs, all fixed
  with regression tests: presence must be probed with
  `elan toolchain list`, never `lake --version` (elan's proxy downloads
  the toolchain before consent — in the launcher, bootstrap.sh and
  init.sh alike); the launcher's lock must be held across its async
  download, and its temp directory cleaned on failure; `--help` must
  install nothing; and `--dir`/`--host` must be validated before the
  launcher writes anything. The elan version+checksums still exist in
  four standalone copies (docker, init.sh, templates, npm) because
  each must work alone (curled, committed, packed, imaged) — copies
  are not generated, but `tests/init/bootstrap.sh` and
  `tests/init/npm.sh` fail if any copy's sums or version disagree.
  Existing-host completion (`Proposals` library, default targets) and
  the stale-docs/dead-definition cleanup landed with this: historical
  `corpus/` and `runtime/` are labelled as such, not deleted (runtime
  quotes in `Leanto/Runtime/` still load-bear). Verified:
  `tests/init/bootstrap.sh`, `tests/init/npm.sh` (packed tarball,
  concurrency, consent, checksum, dir validation) and the new
  `tests/init/first-run.sh` end-to-end journey (ordinary app -> init
  -> propose/prove -> adopt -> run -> fresh clone -> offline ->
  regression breaks proof/gen, gen-dev repairs) pass; the full
  `bin/test --stamp` run follows this entry (prose is outside the
  stamp hash). Remaining before users can run the public launcher:
  the maintainer claims the npm name and publishes (steps in
  npm/leanto/README.md); macOS/ARM paths are exercised only by the
  fake-elan tests on this Linux container, not on real hardware.

- **0.8 close-out: managed-setup fixes, 10-of-10 examples, generated-code issues, trial items, stack safety (2026-12-17).**
  Bare `bin/logic` exited without generating (the default arm shifted an
  empty argv); init.sh now installs only the missing toolchain when elan
  is present, and an explicit `--ref`/`--leanto-path` rewrites the
  `[[require]]` (plain reruns keep the pin) -- without that, an upgrade
  reran the *old* leanto-init. Raft/RaftKit/ORSet are rewritten on
  `Leanto.Map`/`Leanto.Set` from Small/Samples: **10 of 10 examples**
  generate in all six languages, Specs unchanged, proofs rechecked.
  Built-in type names (`Date`, `Time`, …) get `_` in TS/Ruby too;
  `Float` is refused by name; TS no longer exports the JSON internals.
  Trial items: String `≤≥>` and Int53/Nat53 comparisons translate;
  `String.toUpper`/`toLower` already worked by unfolding. Stack safety:
  tail recursion already emits loops; non-tail recursion over a
  List/Array/Nat parameter in user code is now refused with a foldl
  message (library/test modules exempt -- the first cut broke Map.insert
  and mergeSort, hence the scoping). 100k map/filter/foldr/append/
  flatMap/foldl/sumDown Ops cases pass in all six languages; apps and
  fixtures lanes pass with the refusal on. Two further bugs found in
  review and fixed: targets sharing one `--out` deleted each other's
  files (writes now merge per output directory), and `Small.Json.field`
  errored on missing Option fields while the evaluator's model
  (`Leanto/JsonDecode.field`) decoded them as null -- now aligned, with
  a guard in Small/JsonTest.lean. Upgrade test (v0.7.3 ts+py, git-pinned
  and path-pinned, starter-file guard) passes; it also exposed a
  generator bug, unfixed: the preserved 0.7.3 example's
  `unitCents * qty.val` (Nat × Nat53) emits mixed BigInt/number TS
  (`TypeError: Cannot mix BigInt and other types`) -- minimal repro is
  that one line under the new compiler.
- **Not landed: boundary conversion (item 1) and callbacks (item 3).**
  Host-shaped signatures (arrays for lists) via translation-time mirror
  structures failed on elaborator auxiliaries: manual `inductDecl`
  mirrors lack `.match`/projections with equation lemmas, and cloned
  auxiliaries do not satisfy the translator's proof machinery
  (`BagHost_match: no argument to do induction on`). The sound route is
  syntax-elaborated mirrors (full `.match`/projection infrastructure),
  which needs the boundary phase to run as command elaboration; that is
  future work, so 0.8 exported signatures keep `rt.List` (see the
  changelog's Breaking list for the exact differences). Callbacks: the
  `ext`/`callExt` design fits (`V` never holds a function; helpers
  specialised per exported function; theorem quantified over `ext`),
  but it touches Core.Ev, JE, ToJSProof and every printer's call
  printing plus boundary checks -- not landable safely in this pass.
  Both are documented in the changelog as migration notes; neither is
  silently half-supported.
- **Fuzz, release rehearsal, speed (2026-12-17).**
  `tests/fuzz/run.sh` (slow.yml weekly): seeded cases for six
  scalar/list functions in Pricing+Billing, Lean answers from one
  `leanto eval` per function, generated answers in all six languages --
  240/240 agree (seed 1). `tests/release/rehearse.sh` runs
  release.yml's assemble/preflight `run:` blocks verbatim against a
  locally built dist/ (other-platform tarballs faked by copying) and
  prints the publish command without running it: passes.
  Speed, billing `gen` per language, seconds (v0.7.3 → this tree):
  ts 1→114, py 0→114, rb 1→112, go 1→119, rs 0→112, java 1→112.
  That is ~100x, dominated by the kernel core proof + hasJS check
  (measured 2026-12-17: 63s + 47s at billing scale); multi-target runs
  share it. Per the close-out brief, hasJS speed is out of scope for
  0.8; flagged here as the known regression. `bin/slot` now reads the
  cgroup cap; final stamp run at `LEANTO_DEV_MEMORY=8g` follows this
  entry.

- **Agent workflow in the scaffold: skill, proposals, approved contracts by default (2026-12-17).**
  Per docs/agent-workflow-brief.md. `leanto init` now installs
  `skills/leanto/SKILL.md` (the one canonical source, embedded verbatim
  like the templates, so packaged binaries ship it) into
  `.agents/skills/leanto/` and `.claude/skills/leanto/` under the usual
  place semantics: identical is unchanged, what init last wrote is
  updated, a locally edited copy is kept and reported (`--force`
  restores it, deleting it recreates it). Normal generation changed:
  `logic:gen`/`bin/logic gen` build rules, specs and proofs and pass
  `--proofs Specs Proofs`, so approved specs appear in generated
  comments and a broken proof fails generation; `logic:gen-dev` /
  `bin/logic gen-dev` is the rules-only path while repairing a proof
  (its output has no contracts and must not be committed as final).
  Drafts are mechanically excluded, not just conventionally:
  `contractsFor` only counts specs from the `--proofs` modules, so a
  proved proposal in `proposals/` (now a wired `Proposals` library,
  checked by `check Specs proposals Proofs`) never appears as
  approved until a person moves it into `Specs/` — verified end to
  end in tests/init/workflow.sh (draft absent from comments, adopted
  spec present, no duplicate declaration). Unspecified functions say
  `specs: none` in their comments; `--require-spec` was deliberately
  not added to default generation, which would fail generation for
  them instead of making the absence visible. Docs reconciled
  (docs/agents.md, templates/agents.md, starter headers): no
  `leanto contract`, `gen --validate` or `--require-proved` advice
  remains, and generated contract blocks no longer end their overflow
  line with "(`leanto contract`)" (Leanto/Backend/Common.lean).
  Verified: bin/test --no-build-checks --lang init passes (build +
  init lanes, incl. updated run.sh assertions and the new
  workflow.sh: ts and rb full workflow, rs scaffold, skill
  edit/delete/force, summary from logic/). Not done, per the brief:
  no changelog fragment, no new CI ownership policy (instructions
  cannot enforce it; check catches unproved, not weakened-and-
  re-proved), and no stamp renewal - the tree needs a fresh
  bin/test --stamp before push. Existing hosts keep their lakefile:
  the Proposals library is added only to fresh/completed lakefiles
  (proposals/README.md gives the three-line addition), and their
  scripts update to strict gen/gen-dev on rerun.

- **0.8 release-blocker audits: dead bin/ references, stale CLI examples, changelog fragments, runtime shipping, Examples coverage (2026-12-17).**
  Full tables in `audit/release-0.8/audits.md`. (1) Dead `bin/gen` is called
  by `release.yml:151,153` and `bin/test:81` (`--prepare`); `bin/gen-diff`,
  `bin/corpus` and `bin/fuzz` survive only in present-tense docs
  (`docs/releasing.md`, `docs/design.md`) and dated findings. `bin/logic`
  mentions are the host script `leanto init` writes, not this repo's `bin/`.
  Per-push CI now fails on a missing `bin/` call with no build
  (`tests/workflows/check_bin_refs.py` in `test.yml`); it is red until R1
  repairs or retires the generated-tree job. (2) Every `leanto …` example in
  the README, guide and language guides was checked against the
  Gen/Cli/Scaffold parsers and the rejected forms run in the container:
  `dump-ir`, `validate`, `contract`, `vectors`, `batch`, `list --subset`
  and the `gen` options `--validate`, `--require-proved`, `--runtime`,
  `--ts-runtime`, `--json`, `--borrow-params`, `--cost-lint` are all
  rejected (exit 2), as the tarball README's `--ts-runtime package`
  (`bin/release:107`). Generated contract blocks still print
  "(`leanto contract`)" (`Leanto/Backend/Common.lean:117`) — reported, not
  fixed here. (3) Changelog fragments advertising removed options were
  rewritten to the proved-by-default `gen` (there is no tested-only
  output); fragments about deleted passes are marked superseded.
  `changes/migrate-0.7-to-0.8.md` drafts the migration note. (4) The
  separate `runtime/` packages are built in `bin/release:42-68`, published
  and checksummed through `release.yml`'s registry jobs, versioned by
  `bin/bump-version`, and verified by `bin/verify-release` — the full
  file:line map is in the audit. (5) Examples coverage by `leanto gen`
  (codecs on): `leanto gen` with codecs on proves 7 of the 11 Examples modules in all
  six languages (Cart, Consent, FeatureFlags, Money, Paxos, Semver,
  Validators - 7 of the 10 that declare `@[leanto]` functions). ORSet, Raft
  and RaftKit (which imports Raft) are refused in every language at the same
  first reason, a recursive type of leanto's own,
  `Std.DHashMap.Internal.AssocList`, reached through `run`/`simulate`;
  Text declares no `@[leanto]` function and is refused for that alone.

- **Small core: `gen --to rb` writes RBS signatures (2026-12-16).** Branch `small-rb`. `sig/<module path>.rbs` for each module (types: a class per structure and per union constructor with readers, `initialize` and, for a structure, `with`; a module that a union's classes include; a type alias of symbols and a `VALUES` module for an enum; type parameters; then the public functions, doc comments carried over) and `sig/rt.rbs` (Small/rb/rt.rbs, by hand like rt.rb, all of the runtime's public names). Small/RbSig.lean; the printer's `moduleTexts` also returns the public methods with their Ruby names, so a function that is also called inside the module (`unchecked_f`) is signed under the name hosts use. The .rb text is byte-identical (5 modules diffed against the commit before). Names are fully qualified, so a constructor named like a type cannot hide it, and `--rb-namespace` is in them. Not carried over from the old compiler: `Data` (these are `Rt::Record`), codecs, `Ok`/`Err`/`PMap`/`TreeMap` (not in the small core's output). Checked: `rbs validate` and Small/rb/sigcheck.rb (each class, method with its argument shape, constant, both ways) on all 35 modules of Examples and CorpusHard that generate (CorpusHard.Policy.Abac does not: a recursive type, as before), and under RBS's runtime type checks the ops and sample vectors of check.sh (3763 + 5724 calls) pass; negative controls: a wrong arity, a missing method, a renamed field, an unknown type and a wrong result type are each caught. Not checked: Steep (not in the container), the runtime check of the classes' own `initialize` and `with` (the hook rewrites `initialize`'s parameter names, which check.rb reads; only the modules' functions are hooked).
- **Small core, Go: where the time went, and what was changed (2026-12-16).**
  New/old geometric mean 1.98x -> about 1.4 to 1.6x (a loaded machine; old and
  new measured in the same run, `go test -bench . -count 7`, `.lake/go-bench`).
  Allocation was the cause, not the code: with `GOGC=off` MoneyParse, VersionParse
  and Luhn are 2.0x, 2.2x and 1.5x of the old, with it 2.3x, 3.5x and 2.3x.
  Changes: (1) the printer writes `x :: xs` made of the head and tail of one list
  as that list (groupThousands allocated a string room per loop; MoneyParse
  4.5x -> 2.1x); (2) `rt.Chars` is `{s string; x *ext}`, 24 bytes, so that
  `Head` (cost 80) and `Tail` (cost 79) inline; a list of one ASCII character is
  a slice of a constant; a short plain string put a character in front of is
  copied into a room; rooms are 80 bytes, not 112; (3) no `a = a`.
  Not done, needs a decision: an inlinable small-number path in `rt/num.go`
  (`Add`, `Sub`, `Mul`, `Div`, `Mod`, `Lt`, `Le` of Nat; `Add`, `Sub`, `Lt`, `Le` of
  Int), the old ones kept as `addSlow` and so on: with it 1.42x. Option values
  are a heap `*T` (`rt.Some`): ParseI32 makes 3 allocations of 24 bytes for a
  number. Accumulate-and-reverse loops (`Cons` per element, then `Reverse`)
  allocate twice per element; reversing in place is valid where the
  accumulator is built by the loop alone, which the printer would have to know.

- **f = f_ir for `for` loops, erased proof parameters, `xs[i]?` and derived `==`: Examples 93 to 98 of 121 (2026-12-16).** Branch `proofs-transcription-eq`, cb629b20 (measured there with `leanto validate --verbose` per module, each function once: Raft 10 to 14 of 19, ORSet 7 to 8 of 10).
  - **A `for` over a range, kept in place** (`var`s and a `loop` at the end of the body: `Examples.Raft.mergeEntries`, `Cluster.heartbeat`) was refused ("form var"). The printer now writes the loop as a definition of its own, `f.loopv1_ir`, whose parameters are the outer locals it reads and the loop's variables: `continue` is the recursive call, an assignment rebinds, `termination_by stop - i` comes from the loop's first test (Lean checks it). A `let` of parameters only before the loop (`stop := xs.size`) is written in place, so an index's bound follows from the test; index proofs try `omega` after `assumption`.
  - **The proof against the source's loop.** Core Lean's `Std.Legacy.Range.forIn'` runs a private `loop`, so it cannot be unfolded by name. `Hints.forIn'_range` (and `forIn_range`, for `for i in` without `h :`) states, by induction on `List.range'`, that the loop of `Id` is `G start b` for any `G` that stops at `stop` and is otherwise the body followed by `G (i + 1)` (`loopNext`, a named step, so that `split` only sees the body's own matches). The rung `apply`s it with `G` the printed loop (unification finds it) and proves the two cases with the normal-form closer. `Id.run` and `Id` were being unfolded as inlined library functions, which broke `Id.run_pure`; they are kept folded.
  - **Erased proof parameters.** `Array.isEqvAux xs ys hsz p i h` has two proofs the IR drops, and every `==` on arrays went through it (`isPrefix`, `logMatching`, `Cluster.observe` and so `Cluster.apply`). An explicit binder whose type is a proposition is now a `.proof` binder of the signature: `f_ir` binds it by name, a call gives it `(by first | assumption | omega)`. A proof not found leaves the definition not elaborating, so the function stays tested only; a primitive's arity is unchanged (`binderKindsP` is for function signatures only).
  - **Normal forms.** `xs[i]?` against the transcription's `if h : i < xs.size then some xs[i] else none`: simp's own `getElem?_def` goes the wrong way (a `dite = some v` becomes an existential), so `Hints.array_dite_getElem?` rewrites the transcription to `xs[i]?` (`termAt`, then nine Raft helpers). An enum's derived `==` is the `ctorIdx` comparison the transcription prints: proved per enum type by `rfl` and added to the normal-form lemmas. `==` on arrays with decidable equality: `Hints.array_isEqv_decide`.
  - **A printer bug the cascade hid:** a name bound at two types in one function had no type in the printer's map, and `Cluster.request` printed `List.get!` on an Array. A `let`'s type now holds for the rest of its block.
  - Mutant: four new wrong cases (the loop's step, first index and index read; `Array.isEqvAux`'s index), tested only; right proved. Peak memory unchanged (3.8 to 3.9 GB per module run); tests/validate/run.sh 519 s.
  - Not proved yet: Raft's `logMatching` (`==` on arrays of `Entry`, a derived `BEq` with no decidable equality: `(a == b) = instBEqEntry.beq a b` by `rfl`, per type, next), `request`, `tick`, `run`, `simulate`; Paxos's six (`pickValue`'s `foldl` lambda).
- **Maps inside evaluator values stay well formed, through every primitive and every step (2026-12-16).** Branch `proofs-map-invariants`. `MapsOk : Val → Prop` (Correctness/Eval/MapsOk.lean) says every `Val.map` and `Val.tmap` in a value, however nested, is `WF`, and so is every value stored in it. `evalCall_mapsOk` (MapsOkEval.lean) is the one lemma a backend uses: a call whose arguments are `MapsOk` returns a `MapsOk` value. `encs_ok` (MapsOkEnc.lean) gives the premise for the denotation's arguments, encoded `HashMap`s and `HashSet`s included, under one hypothesis: each user type's encoder returns `MapsOk` values. A relabelled map is well formed because `toKey` keeps hashes and `==`, so the source map's `Raw.WFImp` carries over (`relabel_wfImp`).
  - TreeMap: `Key.cmp` is not `TransCmp` (keys of different kinds compare `.eq`), so Std's `TreeMap.Raw` lemmas do not apply. MapsOkTree.lean works one level down: Std's internal `Impl.WF` is closed under `insert`/`erase`/`filter` by its constructors, and the `toListModel_balance*` lemmas need no order laws. Lookups are only shown to return a stored value.
  - Key form (invariant 2): `mapKeyIn m k = (m, k)` when neither the map's keys nor `k` hold an `Int`/`UIntN`/`IntN` (MapsKeyForm.lean). That covers the key types Examples/ uses (Nat, String, pairs, structures and enums of them). Not proved for `Int`/`UIntN`/`IntN` keys: that a key argument already has its map's width is a typing fact the evaluator does not keep (a `UInt8` list element can be `.nat 5`).
  - No evaluator definition changed. The key laws come from main's `LawfulBEq Key` (Std derives `EquivBEq` and `LawfulHashable`).
  - Build cost: all of Correctness/Eval/MapsOk* builds in 156 s of CPU (102 s wall on 2 CPUs; the five generated arm files 113 s, the evaluator step 20 s, the dispatch 12 s). The first version took about 70 CPU-minutes: its arm tactic tried `solve_by_elim` (7 s a failing call, 60% of the time) and `grind` at every step before the alternative that applied, and `unfold evalPrimArms; dsimp only` reduced the 300-arm match at 282 ms a case where `dsimp only [evalPrimArms]` takes 20 ms. Now `mo_leaf` closes the 200 arms whose results are scalars (each bind ignored), `mo_fast` takes each bind by the one lemma for its helper and the result by the lemma of its shape (`ok_list_zip_prod`, `ok_tinsert`, ...), cases are split only up to each primitive's arity, and the evaluator step (`ev_fast`) applies each induction hypothesis at its exact arity. A step that applies or fails at once is the pattern; `split` on the whole 300-arm match times out in Lean's splitter.

- **A link may carry a hypothesis that nothing discharges: Ruby's map links taken out of the table (2026-12-16).** Found merging `proofs-e2e-ruby`. Its seven map links are theorems under two hypotheses, the evaluator's `Raw` is `WF` and its keys are of one kind (`Closed`), which `ruby_end_to_end` does not discharge; being in `rubyLinkedPrims`, they let `--validate` label a function using maps `proved end to end` on an assumption it does not name. They stay proved in RubyMaps.lean and go back in the table when the shared invariants (`Correctness/Eval/MapsOk*`) discharge both; Java's map links were kept out for the same reason.
  - *Still open, in every language with such links:* the fixed-width links are stated for arguments in their width's range (Rust: `a < 2 ^ w`; Ruby: `UIntN`/`IntN` arguments), the `Nat53`/`Int53` ones for values within 2^53-1, `enum_eq` for constructors with distinct names. Typed IR values satisfy them, but no theorem says that the evaluator's values match their types. One typing invariant of the evaluator would discharge these, the map keys' kind, and the kinds TypeScript's checker infers. Until then "no hypothesis" in the coverage tables means no *transcription* hypothesis.
- **Python's checker doubled its work at every level of nesting (2026-12-16).** Found merging `proofs-e2e-python`: `LEANTO_PY_AST_LOG=... leanto gen Fixtures --to py` (tests/lanes/py.sh, tests/py-ast) did not end in 15 minutes. `chkE` checked a primitive's operands twice, once at the kinds the result needs (`primArgs`) and once at the kinds its spelling was chosen for (`ak`), so an expression nested n deep took 2^n checks; `gen --to py --validate` runs the same check. Now each operand is checked once, at the meet of the two kinds (`meets`, PyCheck.lean; `fa_meets_left`, Correctness/Target/Py/Kinds.lean). The step takes 3 s: 1550 trees, 1240 accepted. A checker that calls itself twice on one subtree is the pattern to look for.
- **The provable subset: a rule on the source, and its check (2026-12-16).** Branch `proofs-subset`.
  docs/provable-subset.md defines which functions leanto means to prove;
  `leanto list --subset <Module>` (Leanto/Subset.lean) checks it from the
  elaborated environment in seconds (Fixtures: 4 s), and `gen --validate`,
  `leanto validate` and `--require-proved` now split "outside the provable
  subset: <reason>" from "in the subset, not proved yet" (after the
  first failing link, whose text tests match, so it is kept as it was).
  - The check reads the environment, not the IR: lowering drops instance
    arguments, monomorphizes at `Option`, eta-expands, and unfolds `IO` and
    `StateM` into functions, so the IR no longer shows the source facts.
    Bodies are read from the unfold equations, as lowering reads them.
  - Judging a library call by its type arguments was wrong: `String.takeWhile`
    and `String.split` are generic over a pattern type, which is a function
    type for an in-place predicate (6 false "function value" in Fixtures).
    Judging by the call's result type, and not looking into the library's
    own types (iterators, searchers), removed them.
  - `while` is not `partial` on Lean 4.36 (`Lean.Loop.forIn` is `repeatM`),
    and a counting `while` loop is provably equal to a terminating recursion
    via `Lean.Loop.forIn_eq_of_monadTail` (docs/spikes/provable-subset/WhileLoop.lean,
    standard axioms). It is out only because lowering refuses `for` over
    `Lean.Loop` ("not supported yet"); `StateM` likewise (`unsupported
    expression`), and `for` over a `Subarray`.
  - Measured: Examples 102 of 102 functions in (none generic, function-taking
    or function-storing: confirms the old text scan's 0, whose 121 total is
    not reproduced); Fixtures 860 of 962 in; the 102 out are function values
    48, `USize` 19, generic user types 17, type parameters 16, a library type
    in a signature 2. None is out as not supported yet, because those
    constructs fail the `@[leanto]` check at build time.
  - Every In row of the page is a function of Fixtures/SubsetIn.lean that gen
    translates in all six languages (tests/subset/run.sh): the page promises
    nothing gen refuses.
- **Maps and sets in link 1's denotation (2026-12-16).** Branch `proofs-transcription`. With maps as values in the evaluator (`Val.map` holds a `Std.HashMap.Raw Key Val`), a Lean `Std.HashMap K V` is encoded as itself relabelled bucket by bucket: each key by `KTy.toKey`, each value by its encoding, the layout (bucket array, positions, size) kept (`Leanto.Denote.relabel`). Every operation of Std's map then commutes with the encoding, once proved for any relabelling that keeps hash and `==` (`KeyMap`; Correctness/Transcription/MapRelabel.lean: `contains`, `get?`, `getD`, `insert`, `erase`, `expand` and its private loop, `foldRev`, hence `toList`/`keys`), and per key type that `toKey` keeps them (MapKeys.lean; this needed `Key`'s `==` written out, see the next entry). Iteration order needs no argument: the evaluator's map is the Lean map's layout. Three things were not identities. (1) The evaluator reads every key in the kind of the keys already stored (`mapKeyIn`, for numeric literals that reach a `UInt8` map as `Nat`); on an encoded map and key it changes nothing (`mapKeyIn_enc`), because every stored key and the incoming one are `toKey`s of one key type and reading one in the kind of another of its type is the identity (`convert_toKey`). (2) The IR lowers `HashSet.insert` to a map `insert` of `()`, which replaces an equal key, where Lean's `HashSet.insert` is `insertIfNew`; on a set with a lawful `==` they are equal maps (`insert_unit`), and every covered key type's `==` is lawful (`lawfulK`), per key type, not for all of `Key`. (3) No lemma about Raw maps failed to hold: insert and erase go through `Raw₀` with the bucket count positive from the Lean map's well-formedness. Covered: keys `Nat`, `Int`, `String`, `Bool`, `Char`, the fixed widths and pairs of them; values any covered type. Not covered: keys of a user type (ORSet's `String × Tag`: `toKeyL` reads a structure through the program's layouts, which the universe does not relate yet), `TreeMap`, and the map primitives that take a lambda or iterate (`fold`, `filter`, `toList`, `union`). Counts: static (upper bound, of 961 exported functions in Fixtures and Examples) 347 → 371 (38.6%) with maps, 431 (44.8%) with the twelve primitives of `denMisc`; measured with `validate`, Examples (10 modules, 138 exported functions) proved with no hypothesis 24 → 36 (Raft 0 → 4, RaftKit 8 → 15, Money 5 → 6). Found outside the task: `Examples.Raft.Node.init` builds a `Node` whose `log : Array Entry := #[]` is lowered to `list_nil`, and the evaluator's `construct` does not coerce fields to their types, so the value holds `.list []` in an Array field; its denotation's encoding is `.array #[]`, so the function cannot be covered until lowering emits an empty array there or `construct` coerces (not fixed here).

- **`Key`'s derived `==` was opaque; a structural one has the same results (2026-12-16).** Branch `proofs-key-beq`. `deriving BEq` on `Key` (Leanto/IR/Value.lean) makes a `partial` function, because `Key` is nested (`obj` holds a `List (String × Key)`): an `opaque` constant, about which nothing can be proved. Link 1's map correspondence (and every backend's map link) needs `==` on keys as a fact: that it is equality, and that it agrees with Lean's `==` on the key's own type. `Key.beq` is the same comparison written out, mutual over the field list as `Key.hash` already was; `LawfulBEq Key` is proved (`Key.beq_refl`, `Key.eq_of_beq`), and `EquivBEq Key` and `LawfulHashable Key` follow from Std's instances. That it gives the derived function's results can only be tested, not proved, since the derived one is opaque: tests/lean/KeyBeq.lean runs both, the derived one on a copy of `Key` that keeps `deriving BEq`, on every pair of 55 keys covering each constructor and `obj` keys nested in pairs and in fields (a wrong expectation fails it). Map behaviour, iteration order included, depends on keys only through `hash` (unchanged) and `==` (same results), so it is unchanged.

- **f = f_ir on Examples: 62 to 93 of 121 by fixing causes, not functions (2026-12-12).** Branch `proofs-transcription-eq`. `leanto validate --verbose` on each Examples module, every function counted once; the table, per function with its reason, is docs/transcription-examples.md. What moved it, largest first:
  - **The printer wrote names the source does not use.** `String.toListImpl` and the deprecated `String.mk` where the source has `String.toList` and `String.ofList` (a primitive's table lists both; the printer now passes over deprecated and `…Impl` functions when another one fits), and `UInt32.add`, `Int.sub`, `Int64.neg` where the source has `+`, `-`, `-x`. These are now notation, each checked to be the very function by `rfl` from the printer's own lists (Correctness/Validate/Infix.lean), and a signed literal is `(5 : Int64)`, not `Int64.ofInt 5`.
  - **Lowering inlines small library functions** (Lower/Inline.lean), so the transcription has `decide ('0' ≤ c) && …` where the source has `Char.isDigit`, often unapplied (`cs.all Char.isDigit`). The validator now finds them (constants of the source, through `f._f` and `f.match_1`, absent from `f_ir`, not a primitive's, an instance, a projection or recursive) and the new last rungs unfold them with `eq_unfold` (which also rewrites an unapplied one), then normalise: `Char` and `UInt32` comparisons as `Nat` ones (where `'0'.toNat` reduces), a `Char.mk` as `Char.ofNat` of its code point, `==` as `decide (· = ·)`.
  - **A `match` with a catch-all arm**, split, gives overlapping cases with hypotheses simp does not use (`∀ c1 c2, x = c1 → … → False`). Splitting the *transcription's* branches first (`symm`, then `split` on the left, closing each case by `simp_all` as soon as it can) lets the source's match reduce by the case's equation instead. `simp_all` needs `+zetaDelta` for the `let`s functional induction puts in the context, and `omega` after a plain `simp at *` closes what `simp_all` loses (it dropped one of two contradictory `Char` bounds).
  - **Library callees, right to left.** A proved `List.beq = List.beq_ir` is used backwards in the normal-form rungs, so the caller's goal speaks of `List.beq`, which simp knows. `fun_induction` was given an instance's dictionary as an argument (List.beq, List.elem never proved) and was tried on functions with no recursion; both fixed.
  - **ByteArray.** The IR has no ByteArray type (an array of `UInt8`), so `fnv1a_ir` took an `Array UInt8` and nothing calling it typechecked; the printer reads ByteArray parameters and results from the Lean signature.
  - **A derived `DecidableEq`'s `decEq`** returns `Decidable`, the IR a `Bool`: `f = f_ir` did not typecheck, and every caller comparing structures with `=` failed. Such a helper is now proved as `decide (f a b) = f_ir a b` by cases on the arguments and used right to left (Examples.Consent 15 to 19 of 19). Only for helpers: an exported function's verdict stays `f = f_ir`.
  - Mutant.lean: 5 new wrong cases for these forms (Fixtures/ValidateNormal.lean), all tested only; peak memory unchanged (3.9 GB per module run, ValidateMore 91 s).
  - Not proved yet: Paxos's six (one root, `pickValue`: two `foldl` lambdas written as different matches; `leanto_align`, Correctness/Validate/Align.lean, pairs such lambdas; not yet used by a rung), Raft's `var` loops (seven functions; next), `Array.isEqv` (erased arguments), `List.takeWhileTR.go` (private), Semver's `mapM` and `return` in a branch.
- **TypeScript: a record field read at its declared kind, proved (2026-12-16).** Branch `proofs-e2e-ts-next`.
  - **Coverage**: Examples/ 89 -> 96 of 273 (Paxos 16, Raft 13, RaftKit 29, Semver 10); Fixtures 595 -> 604 of 1508. No function covered before is lost (compared name by name).
  - **How.** `RepF.cons` now states each field's kind: `fieldKind ty n`, the kind (list, option, array, else `any`) every declared field named `n` agrees on. It depends on the name only, so the proof needs nothing about how it is computed: a construction checks each field at that kind, and a field read gets it (`Rep.recK_inv`). `head`, `tail`, `val` and `tag_` are always `any` (the host forms of lists and options use them).
  - **The older path accepts fewer constructions.** `sim_pure`/`sim_call_covered` (Sim.lean) take a construction only when every field is of kind `any` (`Pure.construct`, `pureB`); `ts_call_rep` does not use that path.
  - **Kind guesses.** A declared option every assignment of which is `some`/`none`/an option field gets kind `opt` (the IR writes an `if` expression as `declare` plus assignments); without it `Fixtures.Trees.Even.ofNat`/`Odd.ofNat` were lost.
- **Ruby speed: listGet 13.5x and posFindStr 8.0x of main's array lists, measured on one host (2026-12-16).** Branch `proofs-e2e-ruby`.
  - The earlier ratios (listGet 16.3, posFindStr 10.0) divided timings from two hosts: re-timed with no code change, pushLoop, strAppend and posFresh ran about 1.6x faster on this one. 50aff2c8 (lists as arrays) and this branch were regenerated and timed here, alternating (docs/perf/README.md): 1.44 over all 58 benchmarks; listGet 13.5, posFindStr 8.0 (5.6 at 16000), posFresh 4.0, runEffects 3.9.
  - listGet walks Lean's `List.get?Internal`, lowered to a `while` loop that called `Rt.nat_sub(x2, 1)` on every cell. `nat_sub` of locals and literals is now printed as its body, `a > b ? a - b : 0` (the tree node and its proof are unchanged: the node is evaluated by `evalPrim`, and the model `rb_nat_sub` states both spellings). Walk micro-benchmark: 53 → 37 ms for 16000 lookups. Commit 2ea3c971's message says "75 -> 47 ms on this machine": the 75 ms was the other host's.
  - listGet is not under 10x. Main indexes an array, O(1); a chain is walked (32 cells on average here), as Lean walks it. The rest of the loop (`head = i_rest.head` before the test, the tail call's `i_rest, x2 = i_rest.tail, n`) costs about 15% more; a hand-written tight walk is about 9x. Below that needs a primitive for `List.get?Internal` (a lowering change, all languages, with its link) or an index cached on the chain; neither is done.
  - With YJIT (`ruby --yjit`) the same walk is about 4x faster, the generated form included (13.7 ms against 52.8 ms); the harness runs without it.

- **Ruby: the map links, and 186 primitives; Examples/ 97 → 125 of 138 (2026-12-16).** Branch `proofs-e2e-ruby`, after main's `Val.map` of a `Std.HashMap.Raw` (3bd92054).
  - `map_empty`, `map_insert`, `map_erase`, `map_get_d`, `map_get`, `map_contains`, `map_union` are linked (Correctness/EndToEnd/RubyMaps.lean). `MRep rk S h m`: the Ruby map's entries `h` (a frozen `Hash` or a `PMap` version, read through the heap: `MDen`) represent the evaluator's `m` on a set `S` of keys: each key of `S` reads the same in both, `m`'s keys are in `S`, the Ruby map's keys are images of `S`'s, and Ruby's `eql?` (a function `rk` of the key a Ruby value mirrors) tells `S`'s keys apart. A link: the runtime function ends, and any run that ends gives the IR's value, a new map representing the IR's, the heap invariant, and every older map still reading as before (`Keeps`).
  - Hypotheses the links take and the end-to-end theorem does not discharge (RubyPrims.lean's header lists them): the evaluator's `Raw` is `WF` (it is built from `∅` by `insert`/`erase`, which keep `WF`; not proved as an invariant of the evaluator); the keys are of one kind (`Closed`: `convertKeyLike` changes none, so `mapKeyIn` converts nothing). The previous entry's question stays open: a literal key the evaluator would re-kind (`300` in a `UInt8` map) is outside these links.
  - `map_union` is the IR's fold of `insertNorm` over the second map's `toList`; with keys of one kind it is `insert`, and a key reads as in the second map, else the first (`fold_insertNorm`; `lookup_toList` from `distinct_keys_toList`). Std's `Raw` lemmas need `EquivBEq`/`LawfulHashable Key`, which the structural `Key.beq` gave.
  - Also linked: `bool_eq`, `nat_shr`, `array_empty`, `list_find` (a prefix of the IR's applications; Java's `jFind_prefix` reused, `rbFind` is `jFind`), `array_modify`, `array_erase_idx_bang`, `list_merge_sort` (the runtime's index loop is `mergeSortM`, as Java's; no size bound, Integers do not overflow) (Correctness/EndToEnd/RubyClosures.lean).
  - Left in Examples/ (13 of 138): Money (3) and Validators' `floatToI32`: Float; Semver (3): `string_split_on` (Ruby's `split` with an escaped `Regexp` against Lean's `String.splitOn`, unproved in every language); ORSet (6): `set_filter`, `set_any`, `set_of_list`, `map_keys`, `map_diff`. Those iterate: the IR goes in `Raw.toList` order, Ruby in insertion order, so a link would need the closure's applications to commute (true of a pure lambda, not stated of the evaluator's `apply`); `map_keys` returns a list in `Raw` order, which Ruby's `keys` does not reproduce, so it cannot be linked as an equality.

- **Ruby: 172 primitives linked; a map key's `BEq` made provable; the runtime's `PMap` proved persistent (2026-12-16).** Branch `proofs-e2e-ruby`.
  - Link table 51 → 172, ranked by the Examples/ functions each unblocks (a scratch script lists, per exported function, the unlinked primitives its reachable bodies evaluate): `list_all/any/filter/filter_map/head_d`, `array_to_list/extract`, `char_le`, `string_lt`, `char_of_nat`, `string_to_list/of_list/intercalate`, `sint64_*` and the conversions between signed widths, `eq` at every width, `enum_eq`, `option_map`, `array_size/get/set/push/foldl/all`, `list_take/dropn/last/erase_idx/range/at/done/get_bang`, `index_zero/add`, `panic_unless`, `char_val`, `string_to_utf8`, `n53_to_nat`, and `UInt8`..`UInt64` `add sub mul div mod and or xor shl shr not eq lt le to_nat of_nat` (Correctness/EndToEnd/Ruby{Seqs,Strings,SInt,Arrays,UInt,Misc}.lean). Examples/ functions whose reachable bodies use only linked primitives: 24 → 97 of 138. Left outside maps: Money's three functions (Float `round`, `to_int64`, `mul`, `div`, `of_scientific`), Validators' `floatToI32`, and Semver's three (`string_split_on`: Ruby's `split` is not modelled as Lean's `splitOn`). 34 need a map primitive.
  - Two statements carry a hypothesis, stated in the link: `enum_eq` holds for constructors whose Ruby Symbols differ when the constructors do (`localId` injective on the type's constructors; the lowering's `checkDistinct` refuses names equal up to case and underscores, checked by hand with a temporary fixture); a `UInt`/`Int` link holds for operands in the width's range.
  - *The `BEq` trap:* `Key` (Leanto/IR/Value.lean) derived `BEq`, and a derived `BEq` on a nested inductive compiles to an opaque `partial` function: `#print instBEqKey.beq` shows `opaque`, so no lemma about the evaluator's `HashMap` lookups was provable, for any backend. `Key.beq` now writes the same comparison out, structural and mutual with `Key.beqFields` as `Key.hash` already was; `Correctness/Eval/KeyBEq.lean` proves it is equality (`LawfulBEq Key`, hence `LawfulHashable Key`). `bin/dev lake build` and the whole `Correctness` library build unchanged.
  - `PMap` (runtime/rb/lib/leanto/runtime.rb): an update changes the newest version's `Hash` in place and leaves the old version undo notes, which `own` replays. `Correctness/Runtime/RubyPMap.lean` models a heap of `Hash` objects and versions (the class quoted; sequential: `Mutex#synchronize` runs its block) and proves *persistence*: `own`, `insert!` and `update!` keep every version reading as the same map, up to lookups (`own_spec`, `insertP_spec`, `updateP_spec`; the key lemmas `restore_set` and `delLoop_spec`/`setLoop_spec`: a change's notes undo it), and the invariant (fresh ids, one owner per `Hash`, a frozen version holds its `Hash`, distinct keys). On top, `map_insert`, `map_erase`, `map_union`, `map_get_d`, `map_get`, `map_contains` are specified (a union reads `b`'s keys from `b`), each ends for some fuel and more fuel gives the same result. Only lookups are claimed: a restored key is re-appended, so an old version's insertion order can differ, and Lean's `HashMap` order differs from Ruby's anyway, so `map_keys`, `map_to_list` and folds stay unlinked.
  - Not yet: the map links themselves (`RubyLink` for `map_*`), which need the relation between a Ruby `Hash` and the evaluator's `Std.HashMap.Raw`: the evaluator's maps carry no `WF` proof, and `mapKeyIn` converts an untyped literal key to the map's width (`300` read in a `UInt8` map is `44`), where Ruby looks the `Integer` up as it is. Whether the lowering can emit such a literal unreduced (a divergence, if so) is not checked: a guess that it does not.

- **TypeScript: `filter`, `find`, `filterMap`, `Option.map`, `all`, `any` of a lambda written in place, proved (2026-12-16).** Branch `proofs-e2e-ts-next`.
  - **Coverage**: Fixtures 581 -> 595 of 1508; Examples/ 85 -> 89 of 273 (Paxos 13, Raft 12, RaftKit 28, Semver 8, Validators 12; the rest unchanged). The Examples gain is small because the handlers in Raft and Paxos also read option and list fields at kind `any` (next item).
  - **How.** The same `hof` node, now for every runtime function that takes an arrow: first operand (`listFilter`, `listFind`, `listFilterMap`, `optionMapT`) or last (`listAll`, `listAny`; `hofArgs` puts it back in place, so the text is unchanged). Each is quoted and transcribed (`filterL` is `Array.prototype.filter` over `elems`, then `sameKind`). One lemma, `post_elems`, covers the IR's loops that read each result (`decideAll`'s `boolOf`, `optOf`).
  - **The IR is the stricter side.** `listAll`/`listAny`/`listFind` stop at the first element that decides; the IR's `decideAll` applies the lambda to every element. Where the IR succeeds every application succeeds, so the runtime's shorter loop gives the same answer (`allCells_bools`). The reverse (the runtime succeeds where the IR faults on a later element) is not a claim this link makes.
  - **Not covered:** the boxed forms (`list_find_boxed`, `option_map_boxed_*`, `filterMapBoxed`), `array_foldl`/`array_all`, block-body lambdas.

- **TypeScript: `List.map` and `List.foldl` of a lambda written in place, proved (2026-12-16).** Branch `proofs-e2e-ts-next`.
  - **Coverage** (functions `ts_call_rep` covers, of 1508): 555 -> 568 with `list_map`, -> 581 with `list_foldl` too. `Fixtures.Validate.total` (a `foldl` of a lambda) is now proved end to end in TypeScript (tests/validate: 5 of 6, as in Rust, Go and Java).
  - **How.** A tree node `hof` (`rt.listMap((x) => e, xs)`, `rt.listFoldl((a, x) => e, init, xs)`; the text is unchanged). The tree evaluator runs the runtime function, quoted with `listOfArray` and transcribed as a loop over the chain (`mapCells`, `foldCells`; the array branch is not modelled), with `e` evaluated in the environment of the call, the parameters bound first. There is no function value: the arrow runs where it is written, and an expression body assigns nothing, so late capture cannot arise in this shape (it will in the general closure value).
  - **The scoping obligation is real in the proof, not in the code.** The IR evaluator binds a closure's parameters *after* the captured environment (`applyValD`: `env ++ bound`, and the transcription proofs rely on that order); JavaScript binds them first. They agree when no binding in scope has a parameter's name. The checker states it with a new kind, `unbound`, given to every lambda parameter of a function; `RepB` now says no binding is of that kind, so `REnvK` gives `lookup x = none` where the lambda is evaluated (`REnvK.lookup_unbound`). A parameter named as anything bound elsewhere in the function, or two lambdas nested with one name, are rejected. `congrAt` (the tree evaluator reads its environment only by name) moves the parameters from last to first.
  - **What is not covered yet** (first blockers among uncovered functions): a lambda with a block body (`list_foldl` 18, `list_map` 9), an element of a list, array or fixed-width type (13: the element has kind `any`, with no typing invariant to give it more), and lambdas elsewhere (136). Not yet attempted: `option_map`, `list_filter`, `list_all`/`list_any` (the arrow is the second operand), `array_foldl`.
  - **Conformance found a harness gap.** With `listMap` modelled, `Tree.full` on drawn arguments (width^depth nodes) ran the container out of memory: the IR stops at its fuel, the tree evaluator's budget bounds depth, not work. A call on which the IR runs out of fuel is now not made on the tree (1 call). Otherwise 2903 calls of 703 functions, 0 differ, node agrees on 1792.
  - **Proof engineering.** Checking the lambda body recurses into an `Expr` under a `Stmt`, which makes Lean generate `chkE`'s equations for a primitive per inner case; `chkE.eq_def` unfolds it. The body is checked in another context, so `chkE_sim` and its mutual theorems recurse on `sizeOf` (well-founded) instead of structurally.
- **Maps are values in the IR evaluator, not handles (2026-12-16).** Branch `proofs-pure-maps`. `Val.map` was a handle into `EvalState.heap` (and `Val.tmap` into `tree`), because `Std.HashMap` carries a well-formedness proof that a nested inductive may not hold. That kept maps out of every value correspondence that is a function (`LeanFn.encA`/`encB`, link 1's `enc`): a map's value depended on the state, and `evalCall` starts with an empty heap. `Std.HashMap.Raw`/`Std.TreeMap.Raw` carry no proof, so `Val.map (m : Std.HashMap.Raw Key Val)` and `Val.tmap (m : Std.TreeMap.Raw Key Val Key.cmp)` elaborate; the state is the fuel alone and the map primitives are pure. Results are unchanged: every map the evaluator makes starts from `∅` and goes through `Raw`'s operations, which, on a well-formed map, run the same `Raw₀` functions as `Std.HashMap`'s (the branch with no buckets, which `Raw` adds, is never taken), so entries and iteration order are Lean's. One gap: `Std.HashMap.Raw.alter`/`modify` take `[EquivBEq Key]` in their signature (`HashMap.alter` does not, and neither function uses it), and `Key`'s `BEq` is derived with no such instance. Rather than prove `EquivBEq` for all of `Key`, `rawAlter`/`rawModify` (Leanto/IR/EvalPrim.lean) call `Raw₀.Const.alter`/`modify`, exactly what `HashMap.alter`/`modify` call, and `Correctness/Eval/RawMap.lean` proves each equal to `HashMap.alter`/`modify` on a `HashMap`'s `Raw` (`rawAlter_eq`, `rawModify_eq`). If the map denotation's lemmas need `EquivBEq`/`LawfulHashable`, they are to be proved per key type the denotation covers, not for `Key`. Proofs that changed: the heap lemmas in Correctness/Eval/Prims.lean (gone; `mapOf`/`tmapOf` are pure) and `shiftS_inj` in Correctness/Passes/TailLoop.lean (a one-field state).

- **Python on the Examples: what blocks them, and a spelling check the checker lacked (2026-12-16).** Branch `proofs-e2e-python`, after the maintainer's scope decision (generic exported and first-class functions out of scope; in-place lambdas, library helpers at concrete types and maps in). Measured with `gen Examples.<M> --to py --validate` and `LEANTO_E2E_LOG`, one batch per module (a batch takes one module): of 141 exported Examples functions, 13 proved end to end and 7 under the transcription hypothesis; the rest stop at transcription 77 (the transcription session's), runtime 29, target 15. The unlinked primitives they use most: `array_size` 42 uses, `char_le` 36, `nat_repr` 36, `panic_unless` 18, `list_all` 13, `string_to_list` 13, `enum_eq` 13, `option_map` 12, `list_append` 11, `map_empty` 11, `array_set` 11, `map_insert` 10. (1) **A gap in what was counted proved**: the printer chooses some primitives' spelling by the kind of sequence it believes an argument is (`len(x)` against `rt.cons_length(x)`, tuple slices against `rt.cons_…`, a bare array against `rt.as_array(x)`), and nothing checked the belief; a spelling for the wrong kind is not the primitive (`len` of a chain raises). The tree's `prim` node now records the kind each spelling assumed and `chkE` requires it; no proved Examples function was lost. (2) **Field reads have no kind**: the IR does not convert a value when it builds a record (`Eval.lean`, `construct`), so an `Array` field can hold an IR list and a list primitive on a field read cannot be checked (`Raft.Cluster.leaders` is `c.elections.reverse`). Fixing it needs the IR to convert at construction, or an invariant on records: a shared change, not made here. (3) Linked this round: `list_foldl` and `list_map` over a lambda (unblocks `Cart.subtotal`), `bool_eq` (with `!=` on bools in `bool_not`'s link), `char_lt`, `char_le`, `char_to_nat`, `option_map`, `list_range`, `string_to_list`, `string_of_list`: 51 in all. (4) **Maps are not linked**: an IR map is a handle into the evaluator's state (`newMap`), and `map_keys` returns Lean's hash-map order, which a link must show the Python runtime reproduces (as TSHashMapIter.lean does for TypeScript); not started, and deferred until branch `proofs-pure-maps` (maps as plain values in the IR, no heap) is on main. `enum_eq` is not linked either: an enum value is its tag string in Python, and nothing proves the printer's tags distinct.
- **Python proved end to end: lists as cons cells, a checker with kinds, the conversions proved (2026-12-12).** Branch `proofs-e2e-python`, TypeScript's shape (docs/end-to-end.md, Python). (1) Generated Python now mirrors the IR: a `List` is a chain of immutable `Cons` cells (`__slots__`), an `Array` a tuple, an `Option` `rt.Some(v)` or `None` at every type; host code keeps tuples and `T | None`, converted at the boundary, and Correctness/Runtime/PyCons.lean proves the boundary conversions (`list_of`, `tuple_of`, `list_of_map`, `tuple_of_map`, the option forms `convFn` writes) inverse to each other. (2) Every body is a `PFn` tree printed from it (Leanto/Backend/PyAst.lean); tests/py-ast parses each printed body back with `ast` and logs the checker's verdict. (3) **A theorem without kinds is false for list recursion**: `sumList`'s `match x | h :: t => ... f t` on a `.rec_ _ "cons"` value whose tail is an array: the IR converts the tail when it binds it at `List`, Python does not. So `chkFn` (PyCheck.lean) types locals with kinds that mean what they say (`KV .lst v` = `v` is an IR list), types a list match's `tail` binder as a list, checks a conversion's operand at a sequence kind (`sq`), and checks calls against the largest set of trees that check (`pyOkSet`, as `tsOkSet`), whose results are of their types' kinds; `py_end_to_end` takes the premise that list/array arguments are lists or arrays, which `py_end_to_end_den` discharges from the encoding (`encs_seq`). (4) **Every conversion the printer writes is proved**: a `coerce` node is printed `rt.list_of`, `tuple`, `rt.as_list` or `rt.as_array`, and `pyCoerceLink` shows each computes `Eval.coerce` on a tuple and on a chain alike, so nothing rests on the printer knowing a kind; `py_end_to_end` concludes it. (5) Theorems: `py_eval_eq_ir`, `py_eval_eq_ir_conv` (Correctness/Target/Py/Check.lean: a checked tree's call equals `evalCall` on the plain IR, value, fault and fuel), `py_end_to_end`, `py_end_to_end_den` (Correctness/EndToEnd/Python.lean), `pyLink_of_linked` (41 primitives: arithmetic, `Bool`, strings, pairs, `list_nil cons length is_empty`, the five option primitives), `pyCoerceLink`; `#print axioms`: `propext`, `Classical.choice`, `Quot.sound` only. (6) **Speed** (docs/costs.md, docs/perf/python-after/): geometric mean 0.96 of the old Python over 58 benchmarks; the cells made `consShared`, `tailHelper`, `dropLoop`, `loopRest`, `parserRest`, `prependLoop` 16 to 70 times faster. Two regressions of 95x were quadratic and are fixed: `kindOf` did not see through `panic_unless`, so an owned array set under a bounds check was rebound with `rt.as_array`, which copied it into a tuple per step. Left: `posFindStr` 30x and `listGet` 17x, the cost of making and walking cells in CPython (about 120 ns a cell; a plain tuple cell only halves it and cannot be told from an array). (7) A host move corrupted build files silently: an `.olean` and `.c.o.export` files held other files' bytes (`invalid header`, then clang's "non UTF-8 data"); checking every artifact's magic bytes found 8, and rebuilding `.lake/build` fixed it. Not done: coverage on Fixtures (to be measured), links for `list_foldl` and the other list primitives.
- **A wrong denotation exhausted memory in the kernel (2026-12-16).** Branch `proofs-transcription`. `lake env lean --run tests/validate/Mutant.lean Fixtures.ValidateMore` was OOM-killed (exit 137, 15.6 GB) once 9741b924 put `Float` in link 1's denotation: its wrong case `half` (`Float.ofScientific 6 true 1` for `… 5 …`) became a kernel check, and the kernel compared the printed side with the denotation unreduced. A literal's denotation is a constant function of the environment `ρ`, which depends on the argument `x`; with an open term among `Float.ofScientific`'s arguments, the kernel does not compare the literals but unfolds Lean 4.36's Float model (`Float.Model`), about 3.8 GB per 20000 heartbeats (Lean's default is 200000). With closed arguments the same check is refused in 2 s. A plain `replaceTargetDefEq` to the reduced goal did not help: its type hint is the old, open goal, so the kernel still compared against it. Fix: `kernel_rfl` beta-reduces both sides and proves `@id (a = b) (Eq.refl a)` at the reduced type; and each denotation check runs under `maxHeartbeats 20000` (`Validate.denHeartbeats`), so a check that still runs away ends as a deterministic timeout and keeps the hypothesis. `tests/validate/run.sh` now reports a Mutant run that dies, with its exit code (it stopped silently under `set -e`). Measured on a 2-CPU machine (peak RSS of `lean`): ValidateMore 145 s+ then killed at 11.7 GB by a watchdog (before), 104 s and 3.9 GB (after), 94 s and 3.9 GB on main 77aa59ad; most of the time is the older f = f_ir automation's elaborator rungs on the wrong Float, bounded at Lean's default heartbeats. The earlier 16-byte `Fixtures/ValidateMore.olean` (an invalid header after a host move) was a real corrupt file, but a later silent stop of tests/validate/run.sh in this session was likely this OOM, not a corrupt `.olean` (a guess: that run was not kept).

- **Link 1 without the hypothesis, second batch: arrays, lambdas, Float, Char; the printer's literals and sets (2026-12-16).** Branch `proofs-transcription`.
  - *Lambdas are denoted where they are used, not as values.* Nearly every
    function argument of a primitive in Fixtures is a syntactic lambda (322
    `list_map`, 146 `list_foldl`, 66 `option_map`, …), and a Lean function
    has no encoding as an IR value (an IR closure carries IR code). So
    `Denote.denHO` gives `List.map (fun x => body)` and the like their
    meaning with the body denoted in `Γ ++ params`, the context the
    evaluator runs a closure in (`applyValD` binds `env ++ bound`; lookup
    takes the first, so a parameter that shadows a captured name would
    mean the captured value, and the kernel check would then reject the
    printed Lean rather than prove something false). `apply_lam` is the one
    lemma about closures; the loops over them are `mapM`/`foldlM` lemmas
    (Correctness/Transcription/Closures.lean). E_step now takes the block
    soundness of all lower depths, which `sound_upto` already had.
  - *A loop's test is printed as a proposition* (`if h : xs.size ≤ i`), so
    the denotation has a branch for `list_done`/`index_lt` that gives the
    same `dite`; Array.foldl/all/any with bounds are the evaluator's
    `drop`/`take` slice (`array_foldl_eq`, `array_any_eq`, `array_all_eq`).
  - *Float and Char need no IEEE-754 fact*: each evaluator arm applies one
    Lean function (`Float.add`, `Float.ofScientific`, `Char.ofNat`, …), and
    the denotation applies the same one.
  - *Maps are not covered, and it is not a matter of adding cases*: the
    evaluator holds a map as a handle into its state (`Val.map h`), so `enc`
    (a function of the value alone) cannot encode one. It needs an encoding
    indexed by the heap, monotone as the heap grows.
  - *`#[]` is `list_nil` in the IR*, and the evaluator converts a list to an
    array only where it is bound (`Eval.coerce`): inside an array the
    evaluator holds `.list []` where Lean has `#[]`. The printer now prints
    literals at their full IR type (`valTextTy`), so these elaborate; the
    denotation rightly refuses them (no `list_nil` at an Array type), so
    they stay under the hypothesis.
  - *The label's test needed a lasting case*: lambdas moved Fixtures.Validate's
    `total` out of the hypothesis. `Fixtures/ValidateHyp.lean` has `pick` (a
    type parameter) and `twiceLocal` (a function-typed local): both are
    outside the denotation by design. TypeScript's checker does not cover a
    function value, so `twiceLocal` stops at link 3 there.
  - Counts (Fixtures, 961 exported): statically inside the denotation 244 →
    256 (Array) → 298 (lambdas) → 302 (Array.all/any/extract) → 347 (Float,
    Char, `array_get`), an upper bound. Really proved with no hypothesis on
    the 17-module subset (222): 102 → 107 (lambdas) → 113 (cursor tests,
    Float, Char). Printed definitions failing to elaborate: 56 of 1278 → 31
    of 1293, none newly failing.

- **Ruby: no conversion is trusted; the semantics binds as Ruby does (2026-12-16).** Branch `proofs-e2e-ruby`, after review: functions labelled proved end to end rested on the step "a conversion denotes the IR's coercion where the tree has one", which `trustOk` checked but no theorem proved. Now `Correctness/Target/Ruby/Sem.lean` binds a parameter, a local and a returned value as they are and runs a conversion node as the runtime function it calls (`Rt.as_list`, `Rt.as_array`, quoted), and `RubyCheck.bindsOk` accepts a tree only where every binding is the IR's: converted by its type's function, or of a value *stable* at the type (`coerce t v = v`). `ruby_eval_eq_ir` is restated and proved over it: an expression bound at `t` gives the IR's value converted at `t`, a statement ends as the IR's with a returned value converted at the result type, in an environment whose locals of `Γ` are stable (Bind.lean: `stableR_sound`, `seqR_sound`; Inv.lean: the IR keeps `Γ` stable). `ruby_lambda_eq_ir` proves a call of a Ruby lambda as Ruby runs it (`runLamR`) is the IR closure the semantics represents it by. Axioms of both: propext, Classical.choice, Quot.sound.
  - *The trap:* in Ruby `()` and the empty list are both `nil`, so `Rt.as_array(nil)` is `[]` while the IR's `coerce` at an array type leaves `()` alone: `as_array` equals `coerce` only of a sequence, and the IR is untyped, so nothing says a local of an `Array` type holds one. The check therefore accepts `as_array` only of an expression whose value is a sequence (`seqR`: a sequence primitive), and otherwise needs the value stable; `as_list` is `coerce` on every value. The same holds of fixed widths: Ruby never wraps a `Nat` at a `UInt` binding, so such a binding needs a value that is not a `Nat` (a fixed-width primitive's result, a local of `Γ`, a call).
  - *What a function needs now to count:* its bindings stable or converted as above, no conversion in a record's field (the IR does not convert fields; the builder still converts there when it cannot prove the field's kind, so the exported value has its host form, and such a function is not counted), lambdas with no `Array` or fixed-width parameter, and the `xs.nil?` form of `list_is_empty` only where `xs` is proved a list (otherwise the runtime call). The builder converts where its kinds say and then keeps a conversion at a binding exactly where `bindsOk` needs one (`fixBinds`); dropping or adding the conversion of a stable value changes nothing at run time.
  - *Reusable:* `bind_congr_inv` (bind congruence where the continuations agree only on what the first action can return) is what lets an equality of runs carry an invariant of the IR's execution; `ir_*_inv` from the TypeScript proofs served unchanged for the IR side.
- **Ruby: proved end to end; generated Ruby mirrors the IR (cons cells, tagged options) (2026-12-12).** Branch `proofs-e2e-ruby`, TypeScript's design ("TypeScript mirrors the IR") applied to Ruby.
  - Values: inside generated code a `List` is a chain of immutable `Rt::Cons` cells (`nil` empty), an `Array` a Ruby `Array`, an `Option` `Rt::NONE` or an `Rt::Some`, nested included: one host form per kind. The IR is lax about kinds (`Eval.coerce` turns a list into an array, and back, at parameters, `let`, `var` and `return`, not at an assignment or a constructor field; `Array.replicate` lowers to `list_replicate`), so the builder converts at those places (`Rt.as_list`/`as_array`), and at a constructor's field where its value is not known to be of the field's kind. The exported wrapper converts to the host forms (`list_in`/`list_out`, `opt_in`/`opt_out`, `boxed_in`/`boxed_out`, per-type helpers; a type whose fields hold lists or options gets a twin class in `LeanImpl`); signatures, codecs and tests/abi are unchanged. `Correctness/Runtime/RubyBoundary.lean` proves the conversions inverse both ways.
  - Proofs: `ruby_eval_eq_ir` (Correctness/Target/Ruby/Check.lean): a tree `chkFn` accepts evaluates exactly as its IR, value, fault and fuel. `rubyLink_of_linked` (Correctness/EndToEnd/RubyPrims.lean): 51 primitives' Ruby spellings return what `evalPrim` returns. `ruby_end_to_end` chains them with link 1. Axioms: propext, Classical.choice, Quot.sound. Trusted: Sem.lean's model (only `nil`/`false` falsy and every condition a boolean; returns and closures as `trustOk` checks them), the `-- model:` clauses, the printer (tests/rb-ast parses every body back). Conversions were trusted at first (the semantics bound through `Eval.coerce`, and `trustOk` checked where the tree converted); since 2026-12-16 they are proved (the entry above).
  - Proving `list_append` found a runtime bug: `list_append(nil, array)` returned the array where the IR gives a list.
  - Perf (docs/perf/rb-ratios-ed1cec5a.tsv, 3 runs against 2 of main-50aff2c8): 1.54x slower over all benchmarks; worst listGet 16.3x (Lean's own walk of up to 64 cells, where an array was indexed), posFindStr 10.0x and posFresh 4.7x (building their strings through cons cells; the search itself is not slower), forLet 3.8x, runEffects 3.5x; consShared 0.29x and prependLoop 0.68x, now linear as Lean. One Ruby object per cell costs about 220 ns on this machine even with GC off (Struct the same, Data twice that), against 35 ns per array push: the price of the cons-cell form. Locals whose kind the checker did not know went through `Rt` dispatch (listGet was 79x, forLet 11x); `kindE` now knows `list_drop` of a list, `array_set`, `panic_unless`, `array_own`. listGet, forLet and forRead grow linearly; 100k-cell lists are built, compared, hashed, printed, frozen and encoded with a 1 MiB VM stack, and non-tail user recursion at that depth raises the named "recursion too deep" error.
- **Fixed-width proofs that run out of memory: three causes, and the shapes that avoid them (2026-12-16).** Branch `proofs-e2e-java`, linking Java's `UInt8`..`UInt64` and `Int64` primitives (Correctness/EndToEnd/JavaUInt*.lean, JavaSInt.lean). The first versions, one theorem per operation with the four widths unfolded (`rcases ... with rfl | rfl | rfl | rfl` then `simp`/`omega`), took more than 15 GB and were killed. Bisecting one theorem at a time found three separate causes: (1) casting `2 ^ 64` from `Nat` to `Int` (`((2 ^ 64 : Nat) : Int)`, which substituting `w = 64` into `2 ^ w` produces): `simp`, `push_cast` and `norm_cast` recurse without bound on it. Keep `2 ^ w` abstract: the masked templates need only `2 ^ w ∣ 2 ^ 64` (`jlong_emod_dvd`), and the 64-bit case can carry `2 ^ w = 18446744073709551616` as a hypothesis instead of substituting `w`. (2) `unfold f` on a goal that becomes `x = jlong x`: its closing `rfl` check unfolds `jlong` and reduces `Nat.add` against `2^63` one step at a time (instant out of memory; `attribute [local irreducible]` did not stop it). `rw [f.eq_1]` does not. (3) Every width's link in one module: split into modules (as the Go session found; `f8daec62` on `proofs-e2e-go-links`). Also, a `ulimit -v` cap makes Lean abort with code 134 well before resident memory runs out (it reserves address space per thread), so it is no measure of a proof's cost; a watchdog on resident size is. With these shapes each module builds in under a minute. Separately, Java's `array_get_d` link had been stated for a `.list` argument only, while the IR's arrays are `.array` values; it now covers both, as Rust's does. Coverage with the 113 links (`gen Fixtures --to java --validate`, `LEANTO_E2E_LOG`): 44 of 984 Fixtures functions proved end to end with no hypothesis, 309 under the transcription hypothesis (was 180 with 44 links), 353 (35.9%) in all; the runtime bucket fell from 296 to 167, now led by `array_size` 5, `float_to_bits` 4, `list_merge_sort` 3 and the float operations. The no-hypothesis count does not move with links: every newly proved function stops at link 1. A second batch (161 primitives) split the link files by family (JavaModels.lean holds the models and shared lemmas; JavaLists, JavaClosures, JavaArrays, JavaSort.lean each one family), so each builds alone in seconds. Every closure-taking primitive is stated as the evaluator's own run, not as a pure comparator or predicate (Go's `DenotesLe`/`DenotesP`): `Rt.mergeSort`'s index loops make the same comparator calls in the same order as `mergeSortM`, so `list_merge_sort` needs no assumption about the closure; the one host bound is `xs.size() + 1`, an `int`, so fewer than `Integer.MAX_VALUE` elements.
- **A fast end-to-end count: where the 1 h 47 went, and a verdict cache (2026-12-16).** Branch `proofs-e2e-fast-count`, from main adda4c82. **Profile** (`Lean.Elab.process` timed around every chunk `Validate.verdictsOf` elaborates, a temporary patch not committed): `--validate` is 92% of `coverage.sh` on Examples/ (lowering 6%, target checks and passes under 2%). Inside it the time is the proof attempts of functions that end "tested only" (`Validate.tactics`: up to seven tactics, each to its heartbeat limit): Examples.Money 78.9 s of 82.3 s in 29 failing elaborations; Validators 50 s of 67 s in 112; successful proofs 2%. Whole Fixtures (non-TypeScript lowering, `leanto validate Fixtures`, 11,924 s here, 2 cores shared with another job): 3,758 theorem elaborations 11,753 s (99%), printed definitions 79 s, `denotedOf` 642 s (5%; but 73% on Paxos, whose functions prove fast). Fixtures.Cases and Fixtures.Replay.All are 6,800 s of 7,914 s of cold jobs. **Cache** (Leanto/E2eCache.lean, `gen --e2e-count <dir>`): verdicts keyed by SHA-256 of the toolchain, the validator's sources (import closure of Validate.lean), every library `.olean`, user theorems and instances, the module's types, and per function its callee closure's printed transcriptions, fold lemmas and source-constant digests. It serves the measurement only and `--e2e-count` writes no code, so `gen --validate`'s labels do not trust it. Over-invalidates; not tracked: macros and notations declared in a user module, and the lemmas of unrelated functions proved earlier in the same module (`verdictsOf` gives a proof every earlier proved equation as a simp lemma; the key names callees only). Checks: `tests/e2e/cache.sh` (callee, theorem added and changed, validator source, Denote.lean each miss; unchanged hits; `--validate` leaves the cache alone) and `tests/e2e/CacheUnit.lean` (SHA-256 vectors, an olean change changes the library fingerprint). **Agreement:** Examples/ (10 modules) and six Fixtures modules, four languages, 1,382 verdicts: uncached (`--no-cache`) and cached identical; Examples sharded by module against `Examples` as one module: 420 of 420 identical; a warm run of all of Fixtures is identical to the cold one. Not compared uncached: the rest of Fixtures (hours). **Times** (this 2-core machine): rerun with nothing changed 116 s (was 1 h 47 on the maintainer's, about 3 h 20 for one language here); 16 modules uncached 263 s, cached 22 s; empty cache, 72 modules, 2 jobs: about 3 h of CPU (interrupted once by a machine move, resumed from the cache). **Numbers** (Fixtures, no hypothesis + under it): TypeScript 218 + 122 = 340 of 984; Rust 197 + 179 = 376 of 961; Go 267 + 253 = 520 of 984; Java 229 + 211 = 440 of 984. Rust's largest gap is runtime 231. Examples/ per module is in docs/end-to-end.md; Cart is the only module proved completely (Rust, Go, Java, with no hypothesis).
- **Fixed-width proofs that run out of memory: three causes, and the shapes that avoid them (2026-12-16).** Branch `proofs-e2e-java`, linking Java's `UInt8`..`UInt64` and `Int64` primitives (Correctness/EndToEnd/JavaUInt*.lean, JavaSInt.lean). The first versions, one theorem per operation with the four widths unfolded (`rcases ... with rfl | rfl | rfl | rfl` then `simp`/`omega`), took more than 15 GB and were killed. Bisecting one theorem at a time found three separate causes: (1) casting `2 ^ 64` from `Nat` to `Int` (`((2 ^ 64 : Nat) : Int)`, which substituting `w = 64` into `2 ^ w` produces): `simp`, `push_cast` and `norm_cast` recurse without bound on it. Keep `2 ^ w` abstract: the masked templates need only `2 ^ w ∣ 2 ^ 64` (`jlong_emod_dvd`), and the 64-bit case can carry `2 ^ w = 18446744073709551616` as a hypothesis instead of substituting `w`. (2) `unfold f` on a goal that becomes `x = jlong x`: its closing `rfl` check unfolds `jlong` and reduces `Nat.add` against `2^63` one step at a time (instant out of memory; `attribute [local irreducible]` did not stop it). `rw [f.eq_1]` does not. (3) Every width's link in one module: split into modules (as the Go session found; `f8daec62` on `proofs-e2e-go-links`). Also, a `ulimit -v` cap makes Lean abort with code 134 well before resident memory runs out (it reserves address space per thread), so it is no measure of a proof's cost; a watchdog on resident size is. With these shapes each module builds in under a minute. Separately, Java's `array_get_d` link had been stated for a `.list` argument only, while the IR's arrays are `.array` values; it now covers both, as Rust's does. Coverage with the 113 links (`gen Fixtures --to java --validate`, `LEANTO_E2E_LOG`): 44 of 984 Fixtures functions proved end to end with no hypothesis, 309 under the transcription hypothesis (was 180 with 44 links), 353 (35.9%) in all; the runtime bucket fell from 296 to 167, now led by `array_size` 5, `float_to_bits` 4, `list_merge_sort` 3 and the float operations. The no-hypothesis count does not move with links: every newly proved function stops at link 1. A second batch (244 primitives, the `double` ones stated as Go's) split the link files by family (JavaModels.lean holds the models and shared lemmas; JavaLists, JavaClosures, JavaArrays, JavaSort.lean each one family), so each builds alone in seconds. Every closure-taking primitive is stated as the evaluator's own run, not as a pure comparator or predicate (Go's `DenotesLe`/`DenotesP`): `Rt.mergeSort`'s index loops make the same comparator calls in the same order as `mergeSortM`, so `list_merge_sort` needs no assumption about the closure; the one host bound is `xs.size() + 1`, an `int`, so fewer than `Integer.MAX_VALUE` elements. The signed widths hit cause (2) of the out-of-memory note in a new form: `show jSintSignExtend (jLongValue n) 8 = jNarrow 8 (jlong n) from rfl` made the kernel recurse for four minutes and fail (`deep recursion`); the same step as `rw` with lemmas proved by `simp` (`jSE8`, `jLongValue.eq_1`) takes milliseconds. Ranking the next links by what Examples/ reaches (`leanto dump-ir --plain Examples.<M>`, each `"op"` against `javaLinkedPrims`) instead of the Fixtures log found 23 non-map primitives the ten modules use; 18 are now linked (266 in all). Still open there: maps and sets (waiting for proofs-pure-maps), `string_split_on` (Lean's `String.splitOn` agrees with Rt's `indexOf` loop on the overlapping-separator cases tried, `"aaab".splitOn "aab" = ["a", ""]`, but the proof goes through `splitOnAux`'s byte positions) and the float conversions `float_to_int32/64`, `float_round`, `float_of_scientific` (Lean's are opaque externs; Go does not link them either). Another kernel recursion: `List.map_congr_left` over a `jlong` element made the kernel unfold `jlong` (lazy delta picks the higher definition); induction on the list with a per-element `rw` does not.
- **Fixed-width proofs that run out of memory: three causes, and the shapes that avoid them (2026-12-16).** Branch `proofs-e2e-java`, linking Java's `UInt8`..`UInt64` and `Int64` primitives (Correctness/EndToEnd/JavaUInt*.lean, JavaSInt.lean). The first versions, one theorem per operation with the four widths unfolded (`rcases ... with rfl | rfl | rfl | rfl` then `simp`/`omega`), took more than 15 GB and were killed. Bisecting one theorem at a time found three separate causes: (1) casting `2 ^ 64` from `Nat` to `Int` (`((2 ^ 64 : Nat) : Int)`, which substituting `w = 64` into `2 ^ w` produces): `simp`, `push_cast` and `norm_cast` recurse without bound on it. Keep `2 ^ w` abstract: the masked templates need only `2 ^ w ∣ 2 ^ 64` (`jlong_emod_dvd`), and the 64-bit case can carry `2 ^ w = 18446744073709551616` as a hypothesis instead of substituting `w`. (2) `unfold f` on a goal that becomes `x = jlong x`: its closing `rfl` check unfolds `jlong` and reduces `Nat.add` against `2^63` one step at a time (instant out of memory; `attribute [local irreducible]` did not stop it). `rw [f.eq_1]` does not. (3) Every width's link in one module: split into modules (as the Go session found; `f8daec62` on `proofs-e2e-go-links`). Also, a `ulimit -v` cap makes Lean abort with code 134 well before resident memory runs out (it reserves address space per thread), so it is no measure of a proof's cost; a watchdog on resident size is. With these shapes each module builds in under a minute. Separately, Java's `array_get_d` link had been stated for a `.list` argument only, while the IR's arrays are `.array` values; it now covers both, as Rust's does. Coverage with the 113 links (`gen Fixtures --to java --validate`, `LEANTO_E2E_LOG`): 44 of 984 Fixtures functions proved end to end with no hypothesis, 309 under the transcription hypothesis (was 180 with 44 links), 353 (35.9%) in all; the runtime bucket fell from 296 to 167, now led by `array_size` 5, `float_to_bits` 4, `list_merge_sort` 3 and the float operations. The no-hypothesis count does not move with links: every newly proved function stops at link 1. A second batch (244 primitives, the `double` ones stated as Go's) split the link files by family (JavaModels.lean holds the models and shared lemmas; JavaLists, JavaClosures, JavaArrays, JavaSort.lean each one family), so each builds alone in seconds. Every closure-taking primitive is stated as the evaluator's own run, not as a pure comparator or predicate (Go's `DenotesLe`/`DenotesP`): `Rt.mergeSort`'s index loops make the same comparator calls in the same order as `mergeSortM`, so `list_merge_sort` needs no assumption about the closure; the one host bound is `xs.size() + 1`, an `int`, so fewer than `Integer.MAX_VALUE` elements. The signed widths hit cause (2) of the out-of-memory note in a new form: `show jSintSignExtend (jLongValue n) 8 = jNarrow 8 (jlong n) from rfl` made the kernel recurse for four minutes and fail (`deep recursion`); the same step as `rw` with lemmas proved by `simp` (`jSE8`, `jLongValue.eq_1`) takes milliseconds. Ranking the next links by what Examples/ reaches (`leanto dump-ir --plain Examples.<M>`, each `"op"` against `javaLinkedPrims`) instead of the Fixtures log found 23 non-map primitives the ten modules use; 18 are now linked (266 in all), and with `Nat53`/`Int53` (23 operations; the literal `kL` is safe because the IR's fold clamps it, Leanto/IR.lean `n53_of_nat` of a literal) and `panic`, `list_replicate`, `array_to_list`, `list_zip_idx`, 293. `list_contains` waits for the map invariants: it compares by `keyEqM`, which goes through the same key normalization. The float conversions were not opaque after all: this toolchain (v4.36.0) defines `Float` as a structure over `Float.Model` (IEEE binary64 bits, with an unpacked form) and `Float.toInt64` as `Int64.ofIntClamp` of `UnpackedFloat.roundToInt`, so `float_to_int8..64` are linked (297) by proving `roundToInt` is truncation of `m · 2^e` and that `Rt.floatToInt`'s three tests are that clamp. Examples/ in Java after the merge with main (19869958) and these links: 36 proved, 32 under the transcription hypothesis, 17 runtime (14 maps and sets; `float_round` 2, `float_of_scientific` 1), 58 transcription. `float_of_scientific` is linked too (298): Lean's `Float.ofScientific` is a definition whose fast path is Java's (`m / 10^e` with `10^e` from an exact table, which the kernel checks by `decide` in about a second) and whose slow path is `Float.Model.ofScientific`, the correctly rounded value `Double.parseDouble` returns. `float_round` stays open: Lean's `Float.round` is an opaque extern (C `round`), as `floor` and `ceil` are, so a link needs a stated hypothesis about Lean's own `Float.round`, and `Rt.floatRound` is built from `Math.floor`, `abs` and `copySign` (the Sterbenz argument in its comment). All three Money functions at runtime reach it (`percentOf` calls `roundCents`). Still open there: maps and sets (waiting for proofs-pure-maps), `string_split_on` (Lean's `String.splitOn` agrees with Rt's `indexOf` loop on the overlapping-separator cases tried, `"aaab".splitOn "aab" = ["a", ""]`, but the proof goes through `splitOnAux`'s byte positions) and the float conversions `float_to_int32/64`, `float_round`, `float_of_scientific` (Lean's are opaque externs; Go does not link them either). Another kernel recursion: `List.map_congr_left` over a `jlong` element made the kernel unfold `jlong` (lazy delta picks the higher definition); induction on the list with a per-element `rw` does not.
- **Go end to end, second and third round of runtime links: 178 -> 362 -> 471 of 984 (2026-12-12).** Branch `proofs-e2e-go-links`. **Count** (`tests/e2e/coverage.sh`'s Go job on Fixtures, 84 minutes, measured 2026-12-16 on the branch tip): **471 of 984 (47.9%)**, split **44 with no hypothesis and 427 under the transcription hypothesis** (main before this round, 362: 44 and 318; the 2026-12-15 starting point, 178 all under it); first failing link of the rest: transcription 439, runtime 49, passes 25 (14 lowering's loops, 8 InPlace, 2 dropUnusedTypeParams, 1 Own). Every function this round freed is in the hypothesis bucket (their types are outside link 1's denotation), so the no-hypothesis count did not move. **Linked** (244 primitives, 34 at the start; `Leanto/EndToEnd/GoPrims.lean`, statements and proofs in `Correctness/EndToEnd/GoPrims.lean`, `GoLink`): `list_map foldl foldr filter find partition all any zip zip_with merge_sort filter_map head last head_d reverse take dropn erase_idx range sum`, `array_push get_d set modify extract size foldl all any filter` (whole array and range spellings), `option_map`, `except_ok/error`, `nat_repr int_repr string_length string_push string_intercalate string_to_utf8 string_singleton`, `char_*`, `int_of_nat neg to_nat nat_abs`, `nat_max min pow shl shr land lor xor`, `uintN` add sub mul div mod eq lt le and or xor shl shr not to_nat of_nat, `sintN` add sub mul div mod eq lt le to_int to_nat of_nat of_int and the 16 `to_sintM`, and 14 IEEE float operations with `to_bits`, `of_bits` and the 8 integer-to-float conversions. **Proved** (Correctness/Runtime/GoStd.lean, new; each function quoted from runtime/go/rt/rt.go in a `/- source:` block and its loop modelled by `goRange`/`goRangeRet`/`goMergeLoop`): `goMapFn_eq`, `goFoldl_eq`, `goFilter_eq`, `goAny_eq`, `goAll_eq`, `goFoldr_eq`, `goPartition_eq`, `goZip_eq`, `goZipWith_eq`, `goFilterMap_eq`, `goMergeSort_eq` (Go's index loop and slicing equal Lean's `mergeSort`: `goMergeLoop_eq`), `goModify_eq`, `goSetA_eq`, `sliceTake/Drop/GetD/EraseIdx/Extract_eq` (via `clampIndex_spec`), `goSumNat_spec`, `goSumInt_spec`, `goRangeNat_spec`, `goStrLength_spec`, `goCharOfNat_spec`, `goNatString_spec`, `goIntString_spec`, `natAnd/Or/Xor_correct`. In GoPrims.lean: every `link_*` theorem (e.g. `link_list_merge_sort`, via `mergeSortM_denotes`: the IR's monadic merge sort is Lean's, given a closure that denotes a comparison on the list's elements, `DenotesLe`), `uops_bits`, the `sint` families, `fden_canon` (the runtime's NaN canonicalisation returns the Lean value, or a NaN when it is one). `goLink_of_linked` still prints only `propext, Classical.choice, Quot.sound`. **Modelled, trusted** (`-- model:` clauses, each citing the Go specification or package): the loops (`goRange` as the `for ... range` clause, `goMergeLoop` as `for cond`), `append`, slicing, `slices.*`, `strings.Join`, `[]byte(s)`, the 64-bit `int` (`GoLen n := n < 2^63`), `uintN`/`intN` wraparound and conversions, `utf8.RuneCountInString`, `strconv.Format*`, `math/big` And/Or/Xor on non-negative operands, and, for floats, that a `float64` is a Lean `Float` (IEEE binary64) and `+ - * / == < <=`, `math.Abs/Sqrt/Floor/Ceil/IsNaN/IsInf/Float64bits/Float64frombits` are the IEEE operations Lean's `Float` computes; `FDen` (equal, or both NaN) because the runtime returns one canonical NaN, and the float links assume `goCanonNaN.isNaN` (a fact about an opaque Lean `Float` that cannot be proved in Lean). **Partial statements:** `list_range`, `nat_pow`, `nat_shl` say "if the runtime returns `r`, it is the value" (a panic is outside), `nat_shr` needs `a.big ≠ none → bigBitLen a.val < 2^63`, array links are stated for `.list`/`.array` arguments of fewer than `2^63` elements. **No primitive whose runtime differs from Lean was found.** **Not linked** (49 functions stop at one): `float_of_scientific` (5), `float_to_int64/32/8` and `float_to_uint*`, `float_of_nat`, `float_of_int`, `float_pow`, `float_round`, `float_min`, `float_max`, `float_is_finite`, `float_to_string` (the runtime's own algorithm against Lean's opaque C implementation: there is no Lean statement to prove it against), the `sint8/16/32/64` shifts, `pow`, `abs`, `neg`, `not`, `and`, `or`, `xor` and `to_uint`, and `i53_*`/`n53_to_i53` (2). **Hash and tree maps are not linked and were not attempted:** no function in the `runtime` bucket has one among its unlinked primitives, and a map link needs the heap-handle representation `Correctness/Runtime/RustMap.lean` has for Rust and Go does not. Checks run: `bin/dev --dev lake build Correctness.EndToEnd.Go` (100 jobs) and `bin/dev lake build` (298 jobs), `bash tests/correctness/run.sh` ("104 file(s), no sorry/axiom; 568 quoted runtime source block(s) current"), `bin/dev bash tests/validate/run.sh` (Go: 4 end to end and 1 under the hypothesis; expected count updated for that, the function under the hypothesis is `Total`, whose lambda is outside the denotation). Not run: `bin/test`, `--stamp` (by instruction), the go lane (it passed on main for the first batch; the second round changes only which functions are labelled, not generated code).
- **Java proved end to end: the tree, its checker's soundness, 44 runtime links (2026-12-12).** Branch `proofs-e2e-java`, Rust's shape (docs/end-to-end.md, Java). (1) Representations: every IR value already had one Java value inside generated code (BigInteger for `Nat` and `Int`, `long` residues for fixed width, immutable `List`, `Optional`, records `Pair`/`Result`, sealed interfaces, lambdas), so the semantics runs IR values and no representation relation was needed; the generated Java is byte-identical to the old printer's (Fixtures, Fixtures.ApiJson). (2) `Leanto/Backend/JavaAst.lean`: the tree keeps the IR's names (the backend's renaming, `restoreNames` then `uniqueLocals`, became a map applied when printing) and its call names (an exported function with argument checks has its tree on `f.unchecked`'s body, named `f`); Java-only shapes are decorations the checker sees through: `cast` (unboxing), `pre` (captured locals copied to effectively final ones; a nested block inherits the copies, a statement's own copies apply to its own expressions only), `ifNot c form` (the old printer wrote `if (!c)` from a `bool_not` node, so the tree keeps `c` and the negation's template), a match's spelling, and a loop-tail `continue` the printer omits (`chkFn` also checks the omitted ones are only those). A primitive is a `Form` template over its argument trees, so argument order and fused spellings (`a.compareTo(b) >= 0` for `!(a < b)`) are trusted spelling, as in Rust. (3) `java_eval_eq_ir` was a near-copy of Rust's proof: the depth-indexed `Sound` induction ports unchanged once `Sem.lean` mirrors `Eval.lean` step for step. (4) Links: `Rt.cons`, `append`, `foldl`, `map` transcribed from Rt.java; `foldl`/`map` are stated as equal runs of the evaluator monad (the closure applied by the evaluator's `apply`), which needed no extra machinery. (5) Parse-back uses javac's own parser (`com.sun.source`, JDK built-in) rather than JavaParser (no new jar in docker/): printed vs fully parenthesised text, parentheses dropped, 1562 of 1562 bodies equal; a regrouped `a + b * c` is caught. (6) `leanto-ir-eval --java-ast`: 1504 functions run as checked Java trees, every vector agrees with Lean. Coverage: 224 of 984 Fixtures functions (22.8%) proved end to end in Java (transcription 439, runtime 296, passes 25, target 0; docs/end-to-end.md). Not done: maps, `TreeMap`, strings beyond `++`/`==`, chars, floats and fixed-width primitives are not linked (their functions are not proved end to end); `known` facts are printed as literals on trust.
- **TypeScript: `List.map` and `List.foldl` of a lambda written in place, proved (2026-12-16).** Branch `proofs-e2e-ts-next`.
  - **Coverage** (functions `ts_call_rep` covers, of 1508): 555 -> 568 with `list_map`, -> 581 with `list_foldl` too. `Fixtures.Validate.total` (a `foldl` of a lambda) is now proved end to end in TypeScript (tests/validate: 5 of 6, as in Rust, Go and Java).
  - **How.** A tree node `hof` (`rt.listMap((x) => e, xs)`, `rt.listFoldl((a, x) => e, init, xs)`; the text is unchanged). The tree evaluator runs the runtime function, quoted with `listOfArray` and transcribed as a loop over the chain (`mapCells`, `foldCells`; the array branch is not modelled), with `e` evaluated in the environment of the call, the parameters bound first. There is no function value: the arrow runs where it is written, and an expression body assigns nothing, so late capture cannot arise in this shape (it will in the general closure value).
  - **The scoping obligation is real in the proof, not in the code.** The IR evaluator binds a closure's parameters *after* the captured environment (`applyValD`: `env ++ bound`, and the transcription proofs rely on that order); JavaScript binds them first. They agree when no binding in scope has a parameter's name. The checker states it with a new kind, `unbound`, given to every lambda parameter of a function; `RepB` now says no binding is of that kind, so `REnvK` gives `lookup x = none` where the lambda is evaluated (`REnvK.lookup_unbound`). A parameter named as anything bound elsewhere in the function, or two lambdas nested with one name, are rejected. `congrAt` (the tree evaluator reads its environment only by name) moves the parameters from last to first.
  - **What is not covered yet** (first blockers among uncovered functions): a lambda with a block body (`list_foldl` 18, `list_map` 9), an element of a list, array or fixed-width type (13: the element has kind `any`, with no typing invariant to give it more), and lambdas elsewhere (136). Not yet attempted: `option_map`, `list_filter`, `list_all`/`list_any` (the arrow is the second operand), `array_foldl`.
  - **Conformance found a harness gap.** With `listMap` modelled, `Tree.full` on drawn arguments (width^depth nodes) ran the container out of memory: the IR stops at its fuel, the tree evaluator's budget bounds depth, not work. A call on which the IR runs out of fuel is now not made on the tree (1 call). Otherwise 2903 calls of 703 functions, 0 differ, node agrees on 1792.
  - **Proof engineering.** Checking the lambda body recurses into an `Expr` under a `Stmt`, which makes Lean generate `chkE`'s equations for a primitive per inner case; `chkE.eq_def` unfolds it. The body is checked in another context, so `chkE_sim` and its mutual theorems recurse on `sizeOf` (well-founded) instead of structurally.

- **Fixed-width proofs that run out of memory: three causes, and the shapes that avoid them (2026-12-16).** Branch `proofs-e2e-java`, linking Java's `UInt8`..`UInt64` and `Int64` primitives (Correctness/EndToEnd/JavaUInt*.lean, JavaSInt.lean). The first versions, one theorem per operation with the four widths unfolded (`rcases ... with rfl | rfl | rfl | rfl` then `simp`/`omega`), took more than 15 GB and were killed. Bisecting one theorem at a time found three separate causes: (1) casting `2 ^ 64` from `Nat` to `Int` (`((2 ^ 64 : Nat) : Int)`, which substituting `w = 64` into `2 ^ w` produces): `simp`, `push_cast` and `norm_cast` recurse without bound on it. Keep `2 ^ w` abstract: the masked templates need only `2 ^ w ∣ 2 ^ 64` (`jlong_emod_dvd`), and the 64-bit case can carry `2 ^ w = 18446744073709551616` as a hypothesis instead of substituting `w`. (2) `unfold f` on a goal that becomes `x = jlong x`: its closing `rfl` check unfolds `jlong` and reduces `Nat.add` against `2^63` one step at a time (instant out of memory; `attribute [local irreducible]` did not stop it). `rw [f.eq_1]` does not. (3) Every width's link in one module: split into modules (as the Go session found; `f8daec62` on `proofs-e2e-go-links`). Also, a `ulimit -v` cap makes Lean abort with code 134 well before resident memory runs out (it reserves address space per thread), so it is no measure of a proof's cost; a watchdog on resident size is. With these shapes each module builds in under a minute. Separately, Java's `array_get_d` link had been stated for a `.list` argument only, while the IR's arrays are `.array` values; it now covers both, as Rust's does. Coverage with the 113 links (`gen Fixtures --to java --validate`, `LEANTO_E2E_LOG`): 44 of 984 Fixtures functions proved end to end with no hypothesis, 309 under the transcription hypothesis (was 180 with 44 links), 353 (35.9%) in all; the runtime bucket fell from 296 to 167, now led by `array_size` 5, `float_to_bits` 4, `list_merge_sort` 3 and the float operations. The no-hypothesis count does not move with links: every newly proved function stops at link 1.
- **Link 1 without the hypothesis: user types and fixed-width integers in the denotation (2026-12-16).** Branch `proofs-transcription`.
  - *The denotation reads a per-program universe of user types* (`Univ`: each type's Lean type, IR encoder, constructors, eliminator, fields). `gen --validate` generates it from the IR's type declarations and the kernel proves `UDefOk` of each type: a constructor builds the record the evaluator's `construct` builds, the eliminator (Lean's `match`) picks the value's constructor's alternative, a structure's value is the record of its fields. `GOk` now includes `UnivOk`, so `evalCall_den` and the end-to-end theorems keep their statements. Left out, with the reason in `validate --verbose`: types with parameters, nested (`Tree` holding `List Tree`) or mutual types, a constructor with an erased field. Why generated and checked, not proved once: the Lean types are the program's, so only the facts about them can be generic; the kernel checks them per program as it checks each `f_ir`.
  - *Fixed-width integers* (`STy.fixed`: `UInt8`..`UInt64`, `Int8`..`Int64`; not `USize`, which the IR does not tell from `UInt64`): arithmetic, bitwise, comparisons, `to_nat`/`of_nat`/`to_int`/`of_int`, signed literals. Correctness/Transcription/Fixed.lean proves each against the evaluator's arm, which runs the same Lean operation on `ofNat (toNat x)` (`= x`). Two traps: a full `simp` on a late arm of the 30-arm string `match` in `sintPrim` overflows the kernel (remove `literalsAs` first by a lemma, then `simp only` reduces the match to one arm); and `simp`'s `toNat_ofNat'` turns `(UInt64.ofNat a).toNat` into `a % 18446744073709551616`, which the kernel then has to unfold `UInt64.ofNat` against (exclude it). `Int16.ofInt (n : Int) = Int16.ofNat n` is not in the library (proved from `BitVec.ofInt_natCast`). The denotation now depends on `Quot.sound` (the fixed-width Lean definitions carry proofs that use it; allowed).
  - *Transcription:* a `declare` whose next mention is an unconditional assignment prints as a `let` there; definitions print callees first (the module order put callers before their loop helpers: Lean then read `intCases.loop3_ir` as a field of the constant `intCases`); a fold lemma's step rewrites `List.foldl_cons` before `simp`, which otherwise folds `xs[i] :: xs.drop (i+1)` back into `xs.drop i`. On `dump-ir --lean Fixtures`: 1238 -> 1272 of 1557 definitions transcribed, 79 -> 56 that do not elaborate (Array/List, HashSet/HashMap, `Vector` positions: the printer's type choices, not yet fixed), 37 -> 8 fold lemmas that do not prove.
  - *Counts.* Static (`denstat.py`-style walk of the plain IR, callees included; an upper bound, transcription and kernel step not checked), of 961 exported Fixtures functions inside the denotation: 57 (5.9%) before, 129 (13.4%) with user types, 244 (25.4%) with fixed-width integers. Measured with `validate` on a 17-module subset (222 functions, before the fixed widths): 41 (18.5%) no-hypothesis, Fixtures.TreeRec 5 -> 15 of 26; then Fixtures.IntN 0 -> 54 of 73 with the fixed widths. A full coverage run (TS, Rust, Go, Java) was not repeated: the 2026-12-15 counts (43 TS, 39 Rust of 961) are the last measured ones.
  - *Not done:* closures/lambdas and loops in the denotation, `Char`, `Map`, `Float`; nested and mutual user types; cross-width conversions and `pow`; the balanced `G` for the recursion-depth failures; the Array/List printing positions.
- **Link 1, the transcription buckets: what the printer and the proof automation now cover (2026-12-15).** Branch `proofs-transcription`, after the 2026-12-12 entry below. Measured on Fixtures' 961 exported functions in the plain IR:
  - Transcribed (`leanto dump-ir --lean Fixtures`): 801 of 961 (83.4%) at 2dea99a5, from 822 printed definitions (exported or not) before this stage. The printer now writes: a `declare` whose branches assign it as a `let` of the branch (also with `let`s between); type parameters, instance arguments and `@` calls (`type_of% @f` as the type, so the binders are the source's); `panic`/`panic_unless` as their value; `enum_eq` as `ctorIdx` equality; `HashMap`/`TreeMap` and their primitives; a primitive's Lean function chosen by the containers of its arguments, with `List.toArray`/`Array.toList` where a value crosses; a `for` loop's helper (`f.loopN`) with its `termination_by`; a Lean `mutual` block for a cycle of the IR that is exactly that block; a match-bound local's container from its field.
  - Proved `f = f_ir`: the whole run before the loop helpers (86 minutes) proved 545 of 961 (56.7%); per module since: Fixtures.TreeRec 14 → 24 of 26 (a mutual block's equations are proved together by its `mutual_induct`, each function's from its conjunct), Fixtures.Trees 8 → 18 of 29, Examples.Raft 5 → 8 of 17, Fixtures.ArrayLoops 0 → 1 of 8 (a loop helper of the plain fold shape is proved to be `List.foldl` of its body, `Transcribe.foldLemma`, and the callers' proofs rewrite with it).
  - The denotation covers more primitives: `string_eq`, `int_of_nat`, `int_to_nat`, `int_nat_abs`, `prod_mk`, and `list_length`, `list_is_empty`, `prod_fst`, `prod_snd`, whose argument types the result does not fix: they are denoted at the types the arguments show (`synTy`, a hint that is part of no proof). Each is proved against the evaluator's arm (`denPrimA_sound`); `#print axioms` unchanged.
  - `validate --verbose` now names, under a proved function that keeps the hypothesis, the first type, form or primitive outside the denotation, and counts the functions proved with no hypothesis.
  - Where the rest stops (static, from the plain IR, the first construct outside the denotation of each exported function): 97 of 961 are covered by the denotation's types and forms today; covering structures and inductives (types, `construct`, `field`, `match`) would make it 237. Fixed-width integers are the first blocker of about 150, `Array` 55, `Float` 46, maps 49, `Char` 29, closures 18.
  - Not transcribable as they are, with the reason: a private declaration (13: its name cannot be written outside its module), a range `for` lowered inline as `var` and `loop` (14, e.g. Examples.Raft.mergeEntries: it needs a `let rec` and `Std.Range` lemmas), `USize` (18: lowered as `uint 64`, indistinguishable from `UInt64` in the IR), erased arguments (10+: a proof or `Inhabited` argument the IR drops), `Tree.render` and `Value.render` (Fixtures.Trees: the source's `attach` is erased, and the printed recursion does not show its termination).

- **TypeScript checker: options matched, conformance exact, and where the lambda gap is (2026-12-16).** Branch `proofs-e2e-ts-next`.
  - **Conformance compared a normalized value.** `tests/target-ts/Conformance.lean` and `conform.mjs` mapped a chain of cons cells and an array to one form (`norm`), from when `Rep` related a list to either. With `Rep` exact that hid one thing: `rec_` drew the IR's lists as arrays, so 62 functions' trees faulted on their own arguments and were not compared (332 calls). Lists are now drawn as chains and results compared as they are; no value differs (node and the tree evaluator agree on all 1708 calls compared). A negative control gives every list result as an array and must be reported. The tree evaluator now runs every translated tree, and a fault in a function `ts_call_rep` covers (the closure `leanto-target-ts coverage` computes) fails the check, since the theorem says the tree returns whenever the IR does; none does. The 41 functions whose trees still fault are outside that set (a checked tree calling one the checker refuses). Not compared: 844 functions whose tree the checker does not accept, 213 whose argument types are not drawn, and 450 results the test cannot encode (records).
  - **A match on an option is checked.** Kind `opt` (a tagged option of an IR option), given to a parameter the body matches on, a `let` of `rt.some`/`rt.none`, or such a variable; `Correctness/Target/TS/OptMatch.lean` `sim_opt_match`. Coverage (functions `ts_call_rep` covers): 541 -> 555 of 1508. The `some` arm binds `val` at kind `any`: a payload's kind needs a fact about the IR value (that it is a list, an option) which nothing states, because the IR evaluator is untyped and the proofs have no typing invariant. A measurement with arm fields at their type's kind (unsound, not committed) gives 563: a typing invariant of the IR (a value bound at type `t` is of `t`'s shape) would add about 8 more and remove `KV`.
  - **Late capture and a lambda parameter named as a captured variable: no bug.** The IR evaluator binds a closure's parameters after its captured environment (`env ++ bound`, first match wins) and captures the whole environment, so a parameter with the name of a variable in scope would read the captured value. Lowering never produces one: a shadowing binder is renamed (`fun x => x + 1` inside `f (x)` is `(x2) => x2 + 1n`), a reassigned `let mut` is a fresh `const`, and a `for` variable is copied into a per-iteration `const` before a closure captures it. Probes (`xs.map (fun x => ..)` under a parameter `x`, nested `fun a => a.map (fun a => ..)`, a closure made before its captured variable is reassigned, closures over a range variable and a list element called after the loop) agree between Lean, the IR evaluator and node. Both remain proof obligations the checker must establish on the tree (no captured variable is assigned; a lambda's parameters are bound nowhere else in the function).
  - **The lambda gap is larger than its first-blocker count, and mostly one shape.** Of the functions not covered, 490 contain a lambda or `apply` (134 is the count whose first blocker is a lambda); 238 use lambdas only as an inline argument of a primitive: `list_map` 135, `list_foldl` 105, `option_map` 31, `list_filter` 22, `list_all` 20, `array_foldl` 14 (functions, overlapping); `apply` 76; a lambda elsewhere (bound, stored, returned) 200. The inline shape needs no host function value: the tree evaluator can run `rt.listMap((x) => e, xs)` as the body over each cell in the current environment (no late capture: the lambda runs where it is written), each such rule matched by a quoted, proved runtime function. The general case needs a closure value in the semantics, higher-order runtime models mutual with `evalE`, a closure relation carrying its body's check, and a depth-indexed invariant like `CallsOK`.
- **TypeScript mirrors the IR: the tree is the only body path, lists are cons cells, options are tagged, `Rep` is exact (2026-12-12).** Branch `ts-mirror-ir` (merged with `proofs-e2e-ts-checker`). The maintainer's decision: generated TypeScript is a mechanical translation of the IR, so link 3 needs no bridging between two representations.
  - **One body path.** `TS.lean`'s old body printer and the rule "the tree's text must equal the old printer's" are gone: every function body is IR -> tree (`TSLower`, `TS.lean`'s `PM` translation) -> text. A form the tree has no node for is refused with a location and a reason (`St.errors`, `refusals`), never printed another way.
  - **Values inside generated code are the IR's.** A `List` is an immutable cons cell (`{tag:"nil"}` / `{tag:"cons", head, tail}`, `runtime.ts` "Lists and options"); a match on a list is `x.tag === "nil"` and field reads (no index cursor; the `for` cursor pass walks the cell itself, `list_drop c 1`); an `Array` is a JS array; an `Option` is `{tag:"none"}` / `{tag:"some", val}` with no `Option (Option a)` special case. Exported functions keep their signatures: `rt.listOfArray` / `rt.arrayOfList` and `rt.optionOfNullable` / `rt.nullableOfOption` convert at the entry point, and their round trips are proved in `Correctness/Runtime/TSCons.lean`.
  - **The IR's kinds were lax; TypeScript now lowers with `seqKinds`.** Lowering peeled `List.toArray`, `Array.toList` and `Array.mk`, so an IR value of type `Array` could be a `.list` and the reverse (`Eval.coerce` flipped kinds at every binding). With one host form per kind that cannot be represented exactly. `lowerAll (seqKinds := true)` (TypeScript only; the other five languages get today's IR) keeps them as `array_to_list`, so an IR value's kind is its type's. `Cli`'s lowering and validation caches are keyed by the flag.
  - **`Rep` is exact.** `Rep.list : RepL ty xs txs → Rep ty (.list xs) (chainOf txs)` and `Rep.array` (a JS array) are the only sequence constructors; options are tagged objects. The checker's kinds gained `lst` and `jarr` (a chain, a JS array), with `opqSeqArgs` saying which operand kinds give a sequence result of a kind.
  - **A user union can look like a chain.** A union whose JSON tags are `nil`/`cons` (Fixtures.CustomList) has the host form of a chain, so `Rep (.list _)` cannot be read back from the host value alone. Restricting `Rep.union` would have narrowed coverage; instead the kind carries a fact about the IR value: `RepK ty k v t := Rep ty v t ∧ KOk k t ∧ KV k v`, `KV .lst v := ∃ xs, v = .list xs`. `ts_call_rep` keeps its form (`K.RepKL ty (K.sigKinds dec) args targs`), which now also says list arguments are IR lists.
  - **Match on a list is checked.** `TSCheck.chkS` accepts `if (x.tag === "nil") {..} else {..}` (or `!==`, or one branch) for a `match` on a variable of kind `lst` (`listShape`, `listBranches`, `chkListArms`: the first `nil` arm, the first `cons` arm with its `head`/`tail` reads, else the default). `Correctness/Target/TS/ListMatch.lean` `sim_list_match` proves it simulates the IR's match; `Check.lean` `chkListArms_sim` and `match_list_inv` wire it into `chkS_sim`. Axioms of `ts_call_rep` and `ts_end_to_end`: propext, Classical.choice, Quot.sound.
  - **Coverage** (`leanto-target-ts coverage Fixtures`, functions `ts_call_rep` covers): 541 of 1504 with the old printer (tree text equal to it); 414 when the tree became the only path; 424 with tagged options; 519 with the exact `Rep` and sequence kinds; 541 with list matches checked and no `rt.asList` where the IR knows the value is a list. End to end (`tests/e2e/coverage.sh`): not measured on the final tree (the run was stopped to land the branch; to be measured after the merge, split into proved with no hypothesis and under the transcription hypothesis).
  - **Lean subtlety.** `split at h` on the checker's `match` over `(sc, mty, dflt, s)` with an overlapping first clause produced proofs the kernel rejected ("application type mismatch" on `chkS.match_N.splitter`); matching on `s` first, each branch disjoint, and `rw [chkS.eq_def]` fixed it.
  - **Not done:** a match on an option is not yet checked (an `opt` kind would do it as for lists); the 134 functions with a local lambda and 23 with `apply` stay outside the checked set; the end-to-end count above.
  - **A list has no index.** `xs[i]?` on a `List` was redirected to `Leanto.Impl.listGet?`, O(1) on an array; on cons cells it would be O(k) by its own loop and cost a conversion. Under `seqKinds` the redirect is off and Lean's own walk (`List.get?Internal`) is lowered: O(k), as Lean. `perf.listGet` (Fixtures/ListLoopPerf.lean) measures it: before the fix TypeScript grew with exponent 2.0 (8.8 s at 16000), after it linearly (45 ms; Lean 7 ms). The `for` cursor pass (`Leanto/IR/ListCursors.lean`) also skipped a list bound by `let` in the loop's block, or read elsewhere (`xs.length` before the loop): such a loop indexed the chain, quadratic. It now walks the cells when the list is not reassigned in the loop (`assignsB`); `perf.forLet` and `perf.forRead` keep it linear (about 1-4 ms at 2000-16000; quadratic before, 3 s at 8000).
  - **Speed** (`node tests/ts/perf.ts tests/perf/benches.tsv`, two runs on each tree, medians, this branch vs origin/main 11a2c515 on the same machine, back to back). Seven patterns went from quadratic to linear: at n = 16000 `consShared` 1.17 s -> 0.66 ms, `prependLoop` 1.08 s -> 1.7 ms, `loopRest` 2.0 s -> 6 ms, `parserRest` 2.0 s -> 6 ms, `tailHelper` 83 -> 0.8 ms, `dropLoop` 84 -> 1.6 ms, and `consRec` (n = 400) 1.18 -> 0.04 ms; `matchRec` 6x faster. Slower, linear on both: `revFlatLoop` 1.9x (a cell per element where main pushed onto an array), `stepLoop` 1.3x, `setLoop` 1.3x, `nestedField` 1.2x, `mutualDeep` 1.2x; `mapGetDInsert` read 1.37x from one outlier run (36 ms; the other run 23 ms against main's 22, and faster at 8000). `tmapInsertRandom`, five runs alternating the trees: n = 2000 branch 1.31-1.83 ms (median 1.56) vs main 1.31-1.34 (1.33); n = 16000 20.0-21.5 ms (20.8) vs 17.8-25.3 (20.8). So it is about 17% slower and noisier at the smallest size and the same at the largest; the 1.72 growth ratio `bin/test --perf` reported once came from a run under load (other jobs running), and it passed when run alone.
- **Fixed-width proofs that run out of memory: three causes, and the shapes that avoid them (2026-12-16).** Branch `proofs-e2e-java`, linking Java's `UInt8`..`UInt64` and `Int64` primitives (Correctness/EndToEnd/JavaUInt*.lean, JavaSInt.lean). The first versions, one theorem per operation with the four widths unfolded (`rcases ... with rfl | rfl | rfl | rfl` then `simp`/`omega`), took more than 15 GB and were killed. Bisecting one theorem at a time found three separate causes: (1) casting `2 ^ 64` from `Nat` to `Int` (`((2 ^ 64 : Nat) : Int)`, which substituting `w = 64` into `2 ^ w` produces): `simp`, `push_cast` and `norm_cast` recurse without bound on it. Keep `2 ^ w` abstract: the masked templates need only `2 ^ w ∣ 2 ^ 64` (`jlong_emod_dvd`), and the 64-bit case can carry `2 ^ w = 18446744073709551616` as a hypothesis instead of substituting `w`. (2) `unfold f` on a goal that becomes `x = jlong x`: its closing `rfl` check unfolds `jlong` and reduces `Nat.add` against `2^63` one step at a time (instant out of memory; `attribute [local irreducible]` did not stop it). `rw [f.eq_1]` does not. (3) Every width's link in one module: split into modules (as the Go session found; `f8daec62` on `proofs-e2e-go-links`). Also, a `ulimit -v` cap makes Lean abort with code 134 well before resident memory runs out (it reserves address space per thread), so it is no measure of a proof's cost; a watchdog on resident size is. With these shapes each module builds in under a minute. Separately, Java's `array_get_d` link had been stated for a `.list` argument only, while the IR's arrays are `.array` values; it now covers both, as Rust's does.
- **Java proved end to end: the tree, its checker's soundness, 53 runtime links (2026-12-12).** Branch `proofs-e2e-java`, Rust's shape (docs/end-to-end.md, Java). (1) Representations: every IR value already had one Java value inside generated code (BigInteger for `Nat` and `Int`, `long` residues for fixed width, immutable `List`, `Optional`, records `Pair`/`Result`, sealed interfaces, lambdas), so the semantics runs IR values and no representation relation was needed; the generated Java is byte-identical to the old printer's (Fixtures, Fixtures.ApiJson). (2) `Leanto/Backend/JavaAst.lean`: the tree keeps the IR's names (the backend's renaming, `restoreNames` then `uniqueLocals`, became a map applied when printing) and its call names (an exported function with argument checks has its tree on `f.unchecked`'s body, named `f`); Java-only shapes are decorations the checker sees through: `cast` (unboxing), `pre` (captured locals copied to effectively final ones; a nested block inherits the copies, a statement's own copies apply to its own expressions only), `ifNot c form` (the old printer wrote `if (!c)` from a `bool_not` node, so the tree keeps `c` and the negation's template), a match's spelling, and a loop-tail `continue` the printer omits (`chkFn` also checks the omitted ones are only those). A primitive is a `Form` template over its argument trees, so argument order and fused spellings (`a.compareTo(b) >= 0` for `!(a < b)`) are trusted spelling, as in Rust. (3) `java_eval_eq_ir` was a near-copy of Rust's proof: the depth-indexed `Sound` induction ports unchanged once `Sem.lean` mirrors `Eval.lean` step for step. (4) Links: `Rt.cons`, `append`, `foldl`, `map` transcribed from Rt.java; `foldl`/`map` are stated as equal runs of the evaluator monad (the closure applied by the evaluator's `apply`), which needed no extra machinery. (5) Parse-back uses javac's own parser (`com.sun.source`, JDK built-in) rather than JavaParser (no new jar in docker/): printed vs fully parenthesised text, parentheses dropped, 1562 of 1562 bodies equal; a regrouped `a + b * c` is caught. (6) `leanto-ir-eval --java-ast`: 1504 functions run as checked Java trees, every vector agrees with Lean. Coverage: 224 of 984 Fixtures functions (22.8%) proved end to end in Java, 44 (4.5%) with no hypothesis and 180 (18.3%) under the transcription hypothesis once link 1's denotation check merged (transcription 439, runtime 296, passes 25, target 0; docs/end-to-end.md). Not done: maps, `TreeMap`, strings beyond `++`/`==`, chars, floats and fixed-width primitives are not linked (their functions are not proved end to end); `known` facts are printed as literals on trust.
- **Link 1 without the hypothesis: the transcription is the IR's denotation, proved once for every program (2026-12-12).** Branch `proofs-transcription`. `TranscriptionFaithful` (Correctness/EndToEnd/Common.lean) was the end-to-end chain's one named hypothesis: nothing related the `f_ir` leanto prints (Leanto/Transcribe.lean) to `evalCall` on the plain IR. Now:
  - Route: a shallow embedding, plus a kernel-checked link per function. `Leanto/Denote.lean` defines `denFn G params ret body`, a computable meaning of the IR for the types `STy` (Nat, Int, Bool, String, Unit, List, Option, pairs) and the forms the printer writes for them: variables, literals, Nat/Int/Bool/String/list primitives, calls, `return`, `let`, `if` on a Bool or a Nat/Int comparison, `match` on a list or an option. `Correctness/Transcription/Sound.lean` proves `evalCall_den` once, by induction on the evaluator's depth index (`E_step`, `B_step`, `C_step`): on a program that agrees with `G` (`GOk`), a call that returns a value returns the encoding of `G`'s function's value. `gen --validate` then proves `FnOk G params ret body sem` per function, with the plain IR as a term (derived `ToExpr`), by `refine ⟨_, rfl, ?_⟩` (the denotation computes) and one unfolding of `f_ir` closed by `kernel_rfl`.
  - Why not the other route: a checker over the elaborated `f_ir` term (`Lean.Expr`) cannot be proved sound inside Lean, because there is no semantics of `Expr` to state it against, so the checker would be trusted code. The denotation is an ordinary Lean function: the per-function link is a theorem the kernel checks, and no new printer or checker is trusted.
  - Proof engineering:
    - The denotation recurses on an explicit depth (`denDepth`). Lean finds no structural recursion over the nested `Expr`/`Stmt`/`Arm` types and falls back to well-founded recursion, which does not reduce by `rfl`.
    - The elaborator's `isDefEq` does not identify the printed `match` with the denotation's, because they are two different matcher auxiliaries; the kernel does. `kernel_rfl` assigns `Eq.refl` without the elaborator and lets the kernel check it when the theorem is added.
    - Primitives are if-chains on `op = .x`: a 296-way `cases op` timed out in `denPrim_sound`.
    - Plain helper definitions (`matchList`, `matchOpt`, `Option.bind`) make the unfolding meet the printed term.
    - `G` is a chain of one definition per function: a single `if` chain over the whole Fixtures program exceeded the elaborator's recursion depth, so the first coverage run denoted nothing.
  - Labels: a function whose links 2 to 4 hold but whose `f_ir` is not shown to be its IR's denotation goes in the bucket `hypothesis`, labelled `proved end to end under the transcription hypothesis (TS)`, and `--require-proved` refuses it. Before this change such a function was labelled proved end to end. Coverage (tests/e2e/coverage.sh, Fixtures): TypeScript 43 of 984 proved end to end with no hypothesis (254 more under it; before this change 297 were labelled proved end to end, all under it), Rust 39 of 961 (104 more under it; before: 143). Of the hypothesis bucket: types the denotation does not cover 214 TS / 92 Rust, forms or calls outside it 35 TS, and 5 TS / 12 Rust where the kernel check hit the elaborator's maximum recursion depth on the long chain of definitions that is `G` (not fixed: a `maxRecDepth` option or a balanced `G` is the next step). Measured 2026-12-15, 84 minutes.
  - Trusted in link 1 for a denoted function: that the IR term `gen` states `FnOk` of is the declaration `p` holds (one value, in one process).
  - Not covered: Float, fixed-width integers, Char, structures and inductives other than List and Option, `Map`, closures and lambdas, loops, and functions that call a function outside `G`.
  - Checks:
    - `bin/dev --dev lake build Correctness.EndToEnd.TS Correctness.EndToEnd.Rust`, with `#guard_msgs` on `#print axioms` of `evalCall_den`, `transcription_faithful`, `ts_end_to_end_den` and `rust_end_to_end_den`: propext, Classical.choice, Quot.sound.
    - `bash tests/correctness/run.sh`.
    - `bin/dev bash tests/validate/run.sh`, which now runs tests/validate/Denote.lean: a wrong IR is rejected by the kernel.
- **Proved end to end, Go: the tree, its checker, `go_end_to_end`; 178 of 984 Fixtures functions (2026-12-12).** Branch `proofs-e2e-go`, Rust's design (docs/end-to-end-go.md has the per-value decisions: only `Nat`/`Int` need a relation, `GoNat.Ok`/`GoInt.Ok`, proved already; everything else mirrors the IR). What was learned:
  - Every Go body is now built as a tree (`Leanto/Backend/GoAst.lean`) and printed from it; the old body printer is gone. The tree is IR-shaped and every primitive node carries its spelling with argument holes (`GoE.hole path`), so one tree gives both the printed text and the IR to check against. A hole is found by structural equality of the argument (`exprEq`), and an argument the spelling does not print is built quietly (no recorded node), so the check sees exactly the IR's arguments. The one construct that was not a translation of the IR was the record update (a copy, then field assignments hoisted before the expression); it is now the composite literal of every field, the IR's constructor. Same cost (a struct copy), and the only change in the generated Go.
  - `chkFn` (GoCheck.lean) and `go_eval_eq_ir` (Correctness/Target/Go/Check.lean) are Rust's, without Rust's `eraseB` (Go has no ownership annotations); most of Rust's lemmas are reused. Go's closures share captured variables where the IR copies them: `capturesOk` refuses a function literal that captures a variable the function assigns, so the semantics' copy model is faithful. No exported Fixtures function fails on it (coverage: no Go `target` gaps).
  - Parse-back (tests/go-ast, go/parser): the canonical form drops parentheses and parenthesises every operator, so precedence mistakes show up; 1562 of 1562 Fixtures bodies agree, and a single flipped operator in the log is caught. Vectors through the trees' semantics: 1504 functions run as trees, every suite agrees (`leanto-ir-eval --go-ast`, in lane go).
  - Link 4 (Correctness/EndToEnd/GoPrims.lean): `==` on `rt.Nat`/`rt.Int` is struct equality; it is value equality only because the representation is canonical (`goNat_ext`, `goInt_ext` from `Ok`). 34 primitives are linked (Rust's 21 plus options, pairs, `len`, `slices.Concat`, string `+`/`==`). Not linked: maps, folds and maps over lists (they call back into user functions), `string_length`, `int_of_nat`.
  - Coverage (`gen Fixtures --to go --validate`, LEANTO_E2E_LOG; tests/e2e/coverage.sh runs it with the other two): 178 of 984 proved end to end; transcription 439 (link 1, as for TypeScript and Rust), runtime 342 (`list_foldl` 20, `nat_repr` 17, `list_map` 15, `string_length` 7, ...), passes 25 (14 lowering's loops, 8 InPlace, 2 dropUnusedTypeParams, 1 Own), target 0. With the first table (21 primitives, as Rust's) it was 154.
  - Perf: the committed `tests/go/gen` predates plain recursion, so it is no baseline; this branch's Go grows as costs.md says against Lean (`tests/perf/compare.py`, Go only; the worse rows are costs.md's). Fuzz (go, 400 cases) agrees.

- **Audit follow-up: output staging, adapters, gate docs and release-tag CI (2026-12-15).** Six items from the production audit. (1) `audit/README.md` now states what lives in `audit/`: reports (`REPORT.md`, excluded from the stamp hash), minimal probes and run scripts, no untracked notes or scratch (`bin/stamp clean` refuses any untracked file under the tracked `audit/` directory, which is why the old `audit/triage.md` had to be moved before every stamp). (2) Java FZ-11's two `tests/fuzz/expected.tsv` lines were stale: both report repros (`deep:15485983152101121377:23` and `bad:14888656227843164861:25`) agree with Lean on main, and 1,500 `deep,bad` cases (seed 11) had 0 divergences; the baseline file is now header-only. (3) `writeOut` (`Leanto/Cli.lean`) now stages every file and the manifest in a fresh `.leanto-stage-<pid>-<n>` directory under `--out`, renames whole files over targets, removes stale files afterwards and replaces the manifest last. A staging failure changes nothing; a rename failure leaves complete files and the old manifest, which a rerun repairs. `tests/genout/run.sh` case 6 makes the target directory read-only after a prior generation and checks the stale file, manifest and absence of a stage dir. (4) `docs/guide.md` "What to gate in CI" and `docs/agents.md`/README spell out `--proofs` vs `--require-spec` (one) vs `=all`, and that `--require-proved` is TypeScript/Rust only today (other languages refuse every function with `backend: no proof ...`). (5) `apps/billing` has a worked database-row adapter: `db/schema.sql` (STRICT SQLite table, scalar columns + canonical JSON for nested `Subscription`/`Invoice`), `host/ts/account_adapter.ts` maps rows through the generated codecs and declares the field->column mapping (TypeScript fails if a new Lean `Account` field is unmapped), `host/ts/sql_schema.ts` reads the DDL subset, `host/ts/schema_check.ts` runs in `apps/billing/run.sh`, and `account_db.ts` is a `node:sqlite` store. Tests cover round trips, schema drift (rename/type/nullability/extra/non-STRICT). Limits: the adapter is hand-written (generation from a Lean declaration is still next), `INTEGER` columns are checked against `Number.MAX_SAFE_INTEGER` with `rt.toNumber` (no silent precision loss), and Node 24 prints an `ExperimentalWarning` for `node:sqlite`. (6) `slow.yml` has a weekly `release-tags` job (`what=release-tags`, optional `version`) that runs `bin/verify-release` on the latest `vX.Y.Z` tag; it passes `*_TRUSTED_PUBLISHING` through and deliberately does not use `--strict` yet because 0.7.3 has no PyPI/RubyGems version (enabled variables still turn a missing version into a failure, and actual install failures always fail). Checks run: `bin/dev sh -c 'cd apps/billing && tsc ... && node host/ts/schema_check.ts && node --test ...'`, `tests/fuzz/fuzz.py` Java cases/seeds, `tests/genout/run.sh`, `bin/changelog`, `bin/bump-version --check`, YAML parse. Full `bin/test --stamp` is the final check.

- **Rust end to end: 143 → 347 of 961 Fixtures functions, 89 more primitives linked (2026-12-12).** Branch `proofs-e2e-rust-links`. `RustLink` (Correctness/EndToEnd/RustPrims.lean) went from 21 primitives to 110 (`rustLinkedPrims`, Leanto/EndToEnd/RustPrims.lean); `rustLink_of_linked` and `rust_end_to_end` still print `propext, Classical.choice, Quot.sound`; `bash tests/correctness/run.sh`: "90 file(s), no sorry/axiom; 484 quoted runtime source block(s) current". **Measured** (the Rust job of `tests/e2e/coverage.sh`, Fixtures, 50 minutes): 347 of 961 proved end to end (before: 143); first failing link of the rest: transcription 416, runtime 160, target 20, passes 18 (the other three unchanged). A count computed from the baseline log (each function's full list of unlinked primitives, by a temporary patch of `rsGaps`, not committed) predicted 347 exactly. Count after each link, in the order proved (each from the baseline log): `prod_mk` 148, `prod_snd` 149, `string_append` 152, `list_map` 162, `list_foldl` 172, `int_of_nat` 178, `int_neg` 182, `nat_max` 188, `char_to_nat` 192, `string_length` 197, `list_length` 202, `option_get_d` 210, `list_head_d` 214, `list_filter` 218, `nat_repr` 234, `nat_min` 236, `int_to_nat` 239, `nat_pow` 243, `string_eq` 246, `string_push` 249, `char_le` 254, `list_all` 258, `option_some` 262, `list_reverse` 263, `list_range` 268, `char_of_nat` 273, `int_nat_abs` 275, `option_is_none` 276, `list_last` 277, `array_push` 282, `array_get_d` 286, `list_sum` 291, the `uint8/16/32/64` operations 292 → 330, `except_ok` 331, `list_take` 333, `list_dropn` 335, `list_erase_idx` 337, `nat_shl` 339, `nat_shr` 342, `array_extract` 345, `option_map` 347 (a primitive absent from the list moved no function alone: its functions also needed a later one).
  - New runtime proof: `Correctness/Runtime/RustFmt.lean`, `Display` of `Nat` and `Int` (the runtime's dispatch over `Small`/`Big`, quoted; the host's `u64`/`i64`/`BigUint`/`BigInt` `Display` is a `-- model:`: the decimal digits). Every other link reuses a runtime function proved earlier (`listMap`, `listFold`, `listFilter`, `listTake`, `Z.ofNat`, `intNeg`, `charOfNat`, `strLength`, `listLength`, `natPow`, ...) or is a host operator with a `-- model:` citing the Rust library or reference (tuples, `Some`/`None`/`Ok`/`Err`, `Option::unwrap_or`/`map`, `Ord::max`/`min`, `String + &str`, `char` and `String` comparison, `wrapping_add/sub/mul`, `checked_div/rem`). The fixed-width IR facts are a private copy of the TypeScript link's (`Correctness/EndToEnd/RustUInt.lean`), so this chain does not import `Correctness/Target/TS/UInt.lean`.
  - How a link with a closure is stated: `Denotes1`/`Denotes2`/`DenotesP` say a host closure `g` agrees with the IR closure wherever the IR's application returns; the link holds for every such `g`. **Trusted/caveat:** if the IR's application of one closure to equal arguments could return two values (it cannot unless fuel runs out, which a fault is, but that needs the fuel monotonicity the plan avoids), no `g` denotes it and the link says nothing; `FnMut` closures are taken as pure, as in RustStd.lean.
  - Host bounds are hypotheses of the link: lengths below `2^63` (`HostLen`: std's allocation limit) for `string_length`, `list_length`, `list_take`, `list_dropn`, `list_erase_idx`, `array_get_d`, `array_extract`; `Huge a` (a `BigUint` below `2^(2^64)`) for `nat_shr`. `nat_pow`, `nat_shl` and `list_range` are linked as partial correctness: the runtime panics for an exponent of `2^32` or more with a base above 1 (`nat_pow`), a shift amount above `usize` (`nat_shl`) and a length of `2^64` or more (`list_range`), where Lean computes a (huge) value; the link covers the values the runtime returns. These are resource limits, not wrong values; none was found to differ from Lean on an input the runtime accepts.
  - Left: `float_*` 53 and `sint8/16/32/64_*` 66 functions (first failing primitive), `list_merge_sort` 3, `array_modify` 2, `array_size` 2, `list_zip_with` 2, `list_find` 2, `string_intercalate` 2 and about 30 more with one or two functions each. Not done: the signed fixed-width family (needs the `sops` facts as `uops_spec` did), `list_merge_sort` (the IR's monadic `mergeSortM` against `listMergeSort`), floats. Not run: `bin/test`, `bin/test --stamp` (by instruction); `bin/test --lang rs` not needed, nothing but `Leanto/EndToEnd/RustPrims.lean`'s list changed outside Correctness/. `unwrap_or_default`, which the backend prints when the default is an empty list, string or map, is the same `option_get_d` link under the model that the default of those types is the empty value.
- **Proved end to end, TypeScript and Rust: the chain composed; 246 of 984 and 143 of 961 Fixtures functions (2026-12-12).** Branch `proofs-e2e-compose` (merged with `plain-recursion-default` and `proofs-e2e-ts-checker`). `Correctness/EndToEnd/TS.lean` `ts_end_to_end` and `Rust.lean` `rust_end_to_end` chain the four links of proposals/proofs-0.8.md for every function a Bool check accepts (`tsE2eOk`, `rsE2eOk`, Leanto/EndToEnd/); `#print axioms`: propext, Classical.choice, Quot.sound; no `ProbeZero`. Statement and hypotheses: docs/end-to-end.md. What was learned:
  - Link 2 needs no pass proof. Both target theorems (`ts_call_rep`, `rust_eval_eq_ir`) hold for *any* program their trees check against, so the check runs the backend's trees (built from the IR after every pass) against the *plain* declarations: a tree that checks means what the plain IR means, whatever the passes did, and a function a pass changed simply fails the check. The program-congruence lemma (replacing functions a call cannot reach) and every whole-pass proof are avoided. Measured cost: 20 functions (TS) and 18 (Rust) whose tree differs from the plain IR because of a pass, mostly the loops lowering makes.
  - Link 1 is two facts: `f = f_ir` (gen --validate, per function) and the named hypothesis `TranscriptionFaithful p f F` (when `evalCall` on the plain IR returns, the value encodes `f_ir`'s): one program, one function, runs that return. It also pins the value encodings `encA`/`encB`.
  - Direction: TypeScript gives "IR returns ⇒ TypeScript returns a representing value" (link 3 is a forward simulation); Rust gives equality of the two evaluations at every fuel.
  - Rust link 4: the Rust semantics evaluates primitives with `evalPrim`, so the runtime proofs had to be connected per primitive: `RustLink op` (Correctness/EndToEnd/RustPrims.lean) says the runtime function (Correctness/Runtime/Rust*.lean over `N`/`Z`) returns what `evalPrim` returns, proved for 21 primitives using TS's `IRInv` inversion lemmas. It is now Rust's largest bucket (364; `prod_mk`, `list_foldl`, `string_append` first). Not done: a runtime-level Rust semantics that calls those functions in place of `evalPrim`.
  - The 40 minutes of `tests/e2e/coverage.sh` are `--validate` of Fixtures (about 960 exported functions plus helpers); a batch now validates once for both languages. Link 1 is the largest bucket in both languages (439 TS, 416 Rust).
  - Pitfall: `Prim`'s derived `BEq` is not lawful, so `List.contains` on primitives cannot be reasoned about; the table uses `any (decide (q = op))`.
- **Rust runtime proofs: str_split_on, str_replace and TreeMap (2026-12-14).** Branch `proofs-e2e-rust-runtime`, after the 2026-12-12 entry on strings and Map. `Correctness/Runtime/RustStrSplit.lean`: `strSplitOn_spec`, `str_split_on` equals `String.splitOn`. Lean's `splitOnAux` (byte offsets, a backtracking match) is simulated by a char-list model of `str::split(&str)` (`spGo`, the host clause); the invariant is "the text so far, the matched prefix of the separator, the rest" (`splitAux`). `Correctness/Runtime/RustStrReplace.lean`: `strReplace_spec`, `str_replace` equals `String.replace`. Lean's `replace` folds the pattern searcher's steps; the proof uses Lean's `IsValidSearchFrom` for a nonempty pattern (`fold_valid`, with `skip` for the rejected stretches) and the iterator's `emptyBefore`/`emptyAt` steps for the empty one (`fold_empty`: the replacement before every character and at the end, as std's `replace` does). `Correctness/Runtime/RustTree.lean`: the Rust `TreeMap` (AVL, `tree_*` and the methods) is transcribed over the node type of the TypeScript model (`TSTreeMap.lean`), each function proved equal to its TypeScript counterpart (or, for `erase`, to have the same in-order entries: Rust rebuilds the path where TypeScript returns the node), so that model's theorems against `Std.TreeMap` carry over. `rBalance_eq` shows no `expect` of `tree_balance` is ever reached. Proved against `Std.TreeMap` (as `toList` equality or the value): insert, erase, get_opt, get_d, contains_key, is_empty, size, filter, filter_keys, all, any, all_keys, any_keys, foldl, foldl_keys, min_key, max_key, key_list, to_list, value_list, of_list, of_keys. Trusted: keys are `Int` (Nat, Int and unsigned keys; `Ord::cmp` is Lean's `compare`); `String`, `char` and `bool` keys are not covered; height and size counters are unbounded naturals. Not proved: the AVL balance invariant (only speed depends on it), `TreeMap`'s `PartialEq`, `Ord`, `Hash`, `Debug` and the JSON codecs, the Deep/Rec machinery, floats. No Rust function was found to differ from Lean on an accepted input.
- **<title> (<YYYY-MM-DD>).**` followed by the finding, with
paths and measurements as they are now. Write the entry when the work
lands, from what the repo shows. When this file passes about 1,500
lines, move the oldest entries, at an entry boundary, verbatim to a new
file in `archive/` covering their period, and update the links above.

- **TypeScript link 3 as a checker: `chkFn` proved sound once; 340 of 1568 Fixtures functions; what the rest needs (2026-12-12).** Branch `proofs-e2e-ts-checker`. Link 3 for TypeScript now has the Rust backend's design: `Leanto/Backend/TSCheck.lean`'s `chkFn` is a Bool check of a function's tree against its IR declaration (structural on the IR: expressions, statements, blocks, switch arms), and `Correctness/Target/TS/Check.lean` proves it once: `ts_call_rep` (for every function of a `Checked` set, an IR result `v` has a tree result representing it, `Rep`), by `chkE_sim`/`chkS_sim`/`chkB_sim`/`chkArms_sim` and `check_calls` (induction on the call depth); `#print axioms`: propext, Classical.choice, Quot.sound. Unlike Rust's (an equality of evaluators), it is a forward simulation, because the host values differ from the IR's. The backend builds the tree beside the old text, checks it and logs the verdict; the printed text is always the old printer's, so generation is byte-identical by construction (`leanto-target-ts compare Fixtures`: 116 files, 420 functions printed from a tree, 0 differ). `leanto-target-ts coverage Fixtures` counts the greatest set of checked functions that call only checked functions.
  - Count: 330 with the checker alone (the same functions the per-construct proof covered), 340 after options (`Rep.optNone`: `none` is `null`; `Rep.optSome`: `some v` is `v`'s value when that is neither `null` nor `undefined`; `option_none` and `option_get_d` as `opq` nodes, `??` a new `BinOp` used only as a written form). `list_is_empty` (`xs.length === 0`) was added to the checker too; the 4 functions it unblocks call uncovered functions.
  - **The rest needs the IR's static types, which the checker does not see.** `Rep` is a relation on values, and the IR evaluator is untyped. (1) `uintN`/`sintN` (152 functions with one in the signature): `Eval.coerce` wraps a `.nat` at a fixed-width binding, which the TypeScript `bigint` does not; that the value is never an out-of-range `.nat` is a typing fact. (2) Loop indexes (`index_zero` 91, `index_lt` 27): an index is a `.nat` in the IR and a `number` in TypeScript, so `Rep` would relate a `.nat` to two host values, and every `bigint` primitive's proof breaks on the `number` one. (3) `option_some` (34): `some x` is written `x`, which is wrong exactly when `x` is itself `null` (an option of an option, written boxed); `HostGood option_some` is false without knowing `x`'s type. (4) A match on an option (`x === null`) was translated and checked, then withdrawn: `ctorOf` gives `"none"` also for a user constructor named `none`, which `x === null` does not take, so it is sound only when no type of the program has a constructor named `none`/`some`; Fixtures has four (`CodecNames`, `Batch14`, `PyOnly`, `UnusedParam`), and the 17 functions it would reach all use `option_some` as well. A way forward that needs no IR typing: a class of *host* values per variable (bigint, bigint in `[0, 2^b)`, `number` below `2^53`, non-null), kept by the checker from declared types and proved on the tree side, with the argument classes a hypothesis of `ts_call_rep`; it changes `REnv` and every statement lemma.
- **TypeScript link 3: kinds of host values, not IR types; `option_some` and unsigned arithmetic covered; 397 of 1568 (2026-12-15).** Branch `proofs-e2e-ts-checker`. The checker now knows, per variable, a *kind* of its host value (`TSCheck.Kind`: `any`; `solid`, never `null`/`undefined`; `ubig b`/`sbig b`, a `bigint` in a width's range), and `chkE` takes the kind its result must have. Kinds come from an unproved pre-pass (`kindsOf`: a parameter's from its type, `paramKindIn`; a `let`'s from its type or its right-hand side) that the checker validates at every binding (`tyKindOk`), so a wrong guess only rejects. `Correctness/Target/TS/KSim.lean` restates the statement simulation over `REnvK`/`RFlowK` (each binding `RepK` at its name's kind, or both unassigned, `RepB`); `Check.lean` proves the new checker sound; `ts_call_rep` now takes arguments of the parameters' kinds (`K.RepKL`, `K.sigKinds`), and `ts_call_rep_any` keeps the old `RepL` form when no parameter needs more. Axioms unchanged.
  - **Why kinds and not the IR's types (the lead's alternative).** The IR's `Expr` carries no types: only parameters, results, `let`/`declare` and `match` do. Indexing `Rep` by IR type needs a typing judgement with inference for every expression form and a preservation proof over the whole untyped evaluator: some 200 primitives, closures, generics (`.var` types), maps. Kinds need only facts about the host values of the forms the checker accepts, proved per form (`evalE_solid`, `hostOf_solid`), and they grow with the subset. What kinds cannot give is a fact about the *IR* value: the IR values written `null`/`undefined` are exactly `none`, `()` and the unassigned marker, so "solid" is decided on the host side. Expressions never yield the unassigned marker (`lookupVar` faults on it), which is why `RepK` has no such case and only bindings do.
  - `option_some` (`some x` written `x`) is checked with `x` at kind `solid`. A parameter is `solid` only when its type has no `null`-written value (`solidTy`) *and* the body passes it to `some` directly: making every such parameter `solid` rejected 48 functions whose callers pass a field read or a pass-through `opq` result (kind `any`). Count: 340 → 351.
  - Unsigned fixed widths (8/16/32/64): `add`, `sub`, `mul` (`BigInt.asUintN(N, a op b)`, a new `gcall` model in `Sem.lean`: ℤ(x) modulo 2^N, ECMA-262 BigInt.asUintN), `div`/`mod` (`rt.natDiv`/`natMod`), `eq`/`lt`/`le`, `to_nat`, `of_nat` are in the checker, operands at kind `ubig N` (`Correctness/Target/TS/UInt.lean`: on in-range operands Lean's `UIntN` operations are arithmetic modulo 2^N, `uops_spec`). The translator still refuses fixed widths (`Ty.safe`), which the per-construct proof's `sim_call` relies on (a `UInt8` parameter given an out-of-range `.nat` wraps in the IR and not in TypeScript); the backend instead lowers a copy of the declaration with `uintN` read as `Nat` (`Lower.eraseFixed`; both are written `bigint`) and the checker compares the tree with the real declaration. Count: 351 → 397. Not yet: `and`/`or`/`xor`/shifts/`not` (30 functions with a `uintN` signature still use one), and `sintN` (72 + 8).
  - Signed fixed widths (8/16/32/64): `add`/`sub`/`mul` (`BigInt.asIntN(N, a op b)`, a second `gcall` model, ECMA-262 BigInt.asIntN, as `HostTS.asIntN`), `div`/`mod` (`BigInt.asIntN(N, rt.sintDiv/sintMod(a, b))`, the runtime functions already quoted and proved in `Correctness/Runtime`), `eq`/`lt`/`le`, `to_int` (identity), `to_nat` (`rt.sintToNat`), `of_nat`/`of_int`, `to_sintM` (`BigInt.asIntN(M, a)`), operands at kind `sbig N` (`Correctness/Target/TS/SInt.lean`: on in-range operands Lean's `IntN` operations are `asIntN` of the integer result, `sops_spec`, from the existing `IntN.int*_div_ts` lemmas). `eraseFixed` reads `intN` as `Int` for lowering. Count: 397 → 448. Not yet: shifts, `neg`, `abs`, `not`, `pow`, `and`/`or`/`xor` (20 functions with an `intN` signature still use one). The expression simulation is one mutual declaration and went past the default heartbeat budget; it runs at 400000.
  - The conformance harness (`tests/target-ts/Conformance.lean`) lowered with plain `lowerFn`, so every function with a fixed-width type had no tree there and counted as a tree fault; it now lowers as the backend does (`eraseFixed`) and draws in-range `uintN`/`intN` arguments: 1486 calls agree between the IR and tree evaluators (was 893), 1623 in node, 0 differ. The 228 calls where the tree evaluator faults are all in functions that call one without a tree (e.g. `isPow2` calls its local `aux`), which `ts_call_rep` does not cover.
  - **Loop indexes are not covered, and the array-length cap alone would not cover them.** The 141 functions with `index_zero` (119 by first reason) are the list cursors of `IR.cursorize`: an index `i` from 0, compared by `list_done p (i + k)` (`i + k >= p.length`), read by `list_at`, and advanced by `i := i + k` only in the branch where `list_done p (i + k - 1)` was false. ECMA-262 caps an array's length at 2^32 - 1, so `i ≤ p.length` would put every index and every `i + k` far below 2^53, where `number` addition is exact. But `i ≤ p.length` is a loop invariant relating two variables, and it is reset when `p` is reassigned (`i := 0` in the same parallel assignment). The checker's kinds are per variable and fixed for the whole function, so they cannot carry it; it needs either a relational kind (`i` an index into `p`, with `REnvK` stating the relation and every assignment to `p` or `i` re-proving it) or facts that depend on the branch. Both change `KSim` throughout. The 32 functions with `index_lt` are not array indexes: they are the Machine pass's `*.rec` depth counters (`depth < 200`, then `depth + 1`), which go away with the plain-recursion branch. Not proved; no model clause added.
  - `Sem.lean`'s `+` on `number` was modelled as exact for every sum, which a binary64 is not above 2^53. No checked construct reaches it (`Rep` relates `Nat`/`Int` only to `bigint`), so no proof depended on it; the model now has no value for a sum of 2^53 or more.
  - Closures, first step: the tree has arrow functions with an expression body (`TExpr.lam`) and calls of a function value (`TExpr.app`), translated from `lambda ps r [return e]` and `apply`, printed and dumped for the parser read-back; the model (`Sem.evalE`) gives them no value yet and the checker rejects them, so nothing new is covered. `lowerFnK` translates functions with a function type in the signature too (the checker, not the translator, decides what is covered; `lowerFn` keeps `Ty.safe` for the per-construct proof). Of the functions with a lambda, 327 have only expression-bodied ones; 58 are blocked by nothing but lambdas, `apply` and calls. With the text compared before the checker's verdict (a scratch run), all 603 translated trees print the old text, the 71 new ones included. What the proof needs: a host function value (`TVal.fn`) and its call in the model; a kind `fn` whose `RepK` is the closure relation (for every depth with the calls covered and every pair of related arguments, the IR application and the tree's call give related results), which needs the program in `RepK`; and two facts the checker must establish and `KSim` carry. (1) JavaScript closures read captured variables when called, and the IR captures values when the closure is made; these agree only if no captured variable is assigned after, which the checker can require of the function. (2) The IR binds a closure's parameters after its captured environment (`env ++ bound`, first match wins), so a parameter whose name is also captured reads the captured value, where JavaScript reads the parameter. A check that parameter names are bound nowhere else in the function, together with an invariant that the environment binds only the function's names, which `REnvK` does not state today.
  - Loop indexes stay out: an index is unbounded in the IR and a `number` (exact below `2^53`) in TypeScript, and `Sem.lean`'s `number` addition is exact, which no faithful kind can repair; it needs a stated size bound.
  - Reported separately, as the lead asked: 83 functions pass the checker but call one that does not ("calls uncovered functions"; they follow as callees are covered); 74 are blocked by `stack_new` (the `Machine` lowering, which goes away with the plain-recursion branch).
  - Also open: closures (lambdas 123, function types in signatures 51, `list_foldl` 60, `list_map` 54) need a closure value in the tree semantics and a `Rep` for function values; 74 functions are blocked by `stack_new` (the Machine pass); 49 have `Float` in the signature (refused by design); 88 by another construct (a match on a structure, a name clash, an update).

- **TypeScript link 3, second pass: every `opq` primitive proved, 330 of 1568 Fixtures functions outright, no host hypothesis (2026-12-14).** Branch `proofs-e2e-ts-backend`, after the merge of 0a4e9651. The `HostGood` hypothesis behind the 20 extra functions of the first pass is **discharged**: `hostGood_*` is proved in `Correctness/Target/TS/Opq.lean` for all 30 primitives of `opqOps` (the 13 of the first pass, then `char_lt`, `char_le`, `string_to_list`, `list_reverse`, `list_head_d`, `list_range`, `string_lt`, `string_split_on`, `string_get`, `string_extract`, `string_of_list`, `string_intercalate`, and `array_get_d`, `array_set`, `list_append`, `list_replicate`, `panic_unless`, `string_contains`, `string_is_valid`, `string_prev`), so `hostGood_opq : OpqOp op → HostGood ty op` and `sim_call_covered` (`sim_call` for every `CoveredFns` function) take no hypothesis about the host; `#print axioms`: propext, Classical.choice, Quot.sound. What stays trusted is only that `hostOf` is what the written TypeScript computes: the `form` of an `opq` node is not read by the proof, and `tests/target-ts` (parse-back and the node conformance run) is the evidence for it. Three primitives were added as nodes (`list_append` as one array literal for a cons chain, `array_set`, `array_get_d`; byte-identical output, `tests/target-ts/run.sh`: 409 functions through a tree, 0 differ, 980 node calls agree) and `char_eq` joined the binary operators (`===` on the one-character strings `Rep` relates to a `Char`). Result by `leanto-target-ts coverage Fixtures`: 330 proved outright (284 at the end of the first pass, 196 before it), 333 translated with every callee translated, so about 3 covered functions are not yet accepted by `pureB` (not identified).
  **The rest, 1238 functions, by the first reason found, and why it is not cheap:** 266 have `uintN`/`sintN`/`Float`/function/string-buffer types in the signature (fixed-width wrap-around and `Float` have no `Rep` and no host model here); 119 build or apply a lambda (a closure value needs a logical relation: `Rep` is defined before `Pure`, so a closure cannot carry the fact that its body is covered; 108 functions have lambda as their only blocker, e.g. every `instBEq` that returns `fun a b => ..`); 91 use the loop index (`index_zero`, `index_add`, `list_at`, `list_done`: 79 need nothing else): the index is a JS `number` and the IR's a `Nat`, and `Rep (.nat n)` is `.big n` only (`inv_nat` is used at 22 places), so a `Rep (.nat n) (.num n)` case breaks those and needs a type-indexed `Rep`; 74 use the Machine pass's stack (`stack_*`, mutated in place); then `list_foldl` (59), `list_map` (51), `map_empty` (31), options (`option_some/none/get_d`, about 70 uses: a null-or-payload value needs the type to say when `null` is `none`). A greedy count over the blockers: lambda alone unlocks 108, then `list_foldl` 31, `list_map` 33; without lambdas, `panic` 69 (the function count includes ones blocked only by calls), `option_get_d` 7, `array_set` 7 (done now), `nat_pow` 6 (needs a `**` operator in `BinOp`), `map_insert` 5.
  **Not done:** all of the above; `nat_pow`; the three covered functions `pureB` refuses.
  **Where I stopped (2026-12-14, on the lead's change of plan to Rust's checker design).** Everything above is committed and pushed. Last verified: `bin/dev --dev lake build Correctness`, `tests/correctness/run.sh` (98 files, no sorry/axiom), `bin/dev lake build` and `tests/target-ts/run.sh` (409 functions through a tree, 0 differ on text, read-back and calls) all passed after the `list_append`/`array_set`/`array_get_d` change. **Not verified:** `bin/gen-diff origin/main` after that last generator change (the run was cut off; the one before it, for the first pass, was byte-identical), and no `bin/test` or stamp. The opq tier (`Host.lean`, `Opq.lean`, `OpqLower.lean`) is independent of the per-construct simulation and can be kept or dropped by the new design.
- **TypeScript link 3: primitives as `opq` nodes; 284 of 1564 Fixtures functions proved outright, 20 more under a stated hypothesis (2026-12-14).** Branch `proofs-e2e-ts-backend`. **Where the count stood** (`leanto-target-ts coverage Fixtures`): 196 proved of 1564. The rest, by the first reason found: 266 have a `uintN`/`sintN`/`Float`/function/string-buffer type in the signature, 92 `list_cons`, 86 a lambda, 85 `index_zero` (the `for`-loop index, a JS `number`), 74 `stack_new` (the Machine pass's stack: the runtime array is last-in-first, the IR list head-first, and it is mutated in place), 77 another construct (an `Option` match, a `match` with a default), 63 translated but calling a function outside the subset, 59 `list_foldl`, 51 `list_map`, 31 `map_empty`, then options (about 70 uses of `option_none/some/get_d`), `array_push`, `list_append`. A function is blocked by several of these at once: over the 1298 untranslated functions the best 25 translator additions would have unlocked about 310 (`leanto-target-ts blockers`).
  **Decision: extend the tree, keep the per-construct proof; do not move TS to Rust's checker design now.** Rust's `chkFn` covers 1214 functions because the Rust tree is IR-shaped (a `prim op form args` node whose meaning is the IR primitive) and each primitive's spelling is trusted and tested. The TS tree is host-shaped (`const`, `switch` on a tag, `while (true)`, `a + b` on `bigint`) and its operators have their own semantics; what it models (a `number` index against a `bigint`, a null-or-payload option, a reversed stack) is what the IR value does not carry. A checker would restate the statement proofs (`Stmt`, `Match`, `Loops`, about 1700 lines) over a second evaluator, and would still need `Rep` indexed by type to say anything about options, indices, stacks and fixed widths, which is the missing piece for most of the unproved functions with either design. What can be done cheaply is the primitives whose spelling does not depend on a type. One new tree node, `opq op args form` (`TSAst.lean`): the operands, and the TypeScript written, which contains them. The printer prints `form`, the parse-back test checks `form` against the parser, and the evaluator gives the node the meaning `hostOf op` (`Correctness/Target/TS/Host.lean`: an executable model per primitive, each marked `-- model:`). `Sim.lean`'s `HostGood ty op` says the model represents the IR primitive; `CallsOK` and `Covered` carry it for the primitives `ok` names, through a marker name `opName op` (so no existing theorem changed shape: `ok` already threads everywhere), and `sim_pure` has one new case, `Pure.opq`. `Char` and `Unit` literals joined the fragment.
  **Proved** (`Correctness/Target/TS/Opq.lean`, `OpqLower.lean`, `Sim.lean`; `#print axioms`: propext, Classical.choice, Quot.sound): `hostGood_*` for `nat_repr`, `int_repr`, `int_neg`, `nat_max`, `nat_min`, `string_length`, `string_utf8_size`, `string_singleton`, `string_push`, `char_of_nat`, `char_to_nat`, `list_cons`, `array_push` (the IR primitive on represented values and the model agree); `sim_call_outright` (`sim_call` for a function whose callees and `opq` primitives are all covered and the primitives in `provenOps`, with no hypothesis about the host); `opqTpl_shape` (what the translator writes for any of the 29 primitives is an `opq` node whose operands are the lowered operands in the parentheses their place needs). **Under a hypothesis** (`sim_call` with `Covered`, whose host field is `HostGood ty op` for each unproved `opq` primitive of the covered bodies): 20 more functions, using `list_head_d` (4), `char_le` (3), `string_intercalate`, `string_to_list` (2 each), and `char_lt`, `list_range`, `list_reverse`, `string_extract`, `string_get`, `string_lt`, `string_of_list`, `string_split_on` (1 each). The hypothesis is named by primitive and not discharged: the model and the runtime function agree by the conformance run, not by a proof about the JS (several of these have a proved runtime function in `Correctness/Runtime/TS*.lean` over a different string model). `HostGood` quantifies over all represented arguments of the right count, and `Rep` is not injective (a `Nat` and an `Int` are both a `bigint`); for the primitives here the IR faults on the reading that does not fit, so the statement is satisfiable, but that is not proved for the assumed ones.
  **Tests** (`tests/target-ts/run.sh`, lane ts): the tree-printed text equals the old text byte for byte (389 of 1564 functions through a tree, 0 files differ); TypeScript's parser reads 389 printed functions back as the trees they were printed from (0 differ, with a negative control); the tree evaluator and the IR evaluator agree on 848 drawn calls and node agrees with the printed code on 944 (0 differ). 172 calls in 30 functions fault in the tree evaluator where the IR does not (a callee outside the subset, or a recursion past the test's depth); they are not compared.
  **Not done.** Lambdas (118 functions): a closure value has no `Rep` without a logical relation. Options, indices, stacks, fixed widths, floats: `Rep` is not type-indexed. `list_append` (25 uses: the old printer flattens a chain by the IR shape of both operands). `char_eq` (a `binOf` entry and an `arms` lemma). The assumed primitives above.
- **Rust runtime proofs: strings and Map iteration, link 4 (2026-12-12).** Branch `proofs-e2e-rust-runtime`. `Correctness/Runtime/RustStr.lean` models a Rust `str` as a Lean `String` and proves, from `rt.rs` transcriptions, that these equal Lean's primitives: `is_char_boundary`/`is_valid`, `get`, `prev`, `extract` (slicing), `find`, `rev_find`, `find_str`, `contains`, `intercalate`, `length`, `chars`, `utf8`, `push`, `utf8_size`. One difference to note, not a bug: the byte test `is_char_boundary` accepts bytes 0xF8..0xFF as starts where Lean's `IsUTF8FirstByte` does not; they agree on valid strings, which never hold those bytes (`enc_lt`). The evaluator refuses an invalid start offset where Rust returns `None`, so the search theorems assume a valid one. `Correctness/Runtime/RustMap.lean` proves `size`, `key_list`, `to_list`, `value_list`, `all`, `any`, `filter`, `inter`, `diff`, `union`, `set_filter/all/any/insert_many` against `Std.HashMap`, with iteration stated up to permutation (Lean's order is unspecified) and the distinct-keys invariant `ND` kept by every Map operation. `value_list` is stated against `h.toList.map Prod.snd`: Lean 4.36 has no lemma tying `HashMap.values` to `toList`. Not proved: `str_replace`, `str_split_on` (no characterising lemmas for Lean's `String.replace`/`splitOn`), the `TreeMap` AVL tree (`rt.rs` ~4040-4300: balance, insert, erase, build), floats and the unsafe Deep/Rec machinery (trusted). No Rust function was found to differ from Lean on an accepted input.
- **Unrecurse: the rewritten loop returns what the recursion returned, for 13 of the 46 rewritten functions (2026-12-12).** M3 of proposals/proofs-0.8.md, on branch `proofs-m3-unrecurse`. `unrecurse_sound` (`Correctness/Passes/UnrecurseMain.lean`) says: if `unrecurse f tys = some f'` and `f` has the covered shape, then whenever a program returns `v` from `f` on arguments `as` at some fuel, any program holding `f'` under `f`'s name (same layouts) returns `v` at some fuel. `unrecurse_sound_of_shapeOk` takes the shape as one computable check, `shapeOk f tys = true`. The proof: the original run is a `Rec` derivation (`rec_of_run`); `preCode` creates the stacks and the depth; `loop_sim` (`UnrecurseSim.lean`, induction on the recursion's depth, inside it on `Rewrites`) runs the loop, with each site pushing a frame (`sr_site`) and each base case unwinding the frames (`unw_copy`); the placeholder renaming is injective on every name the body holds (`rmap_aux`); `ex_den` turns the derivation into an evaluator run. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` only. Assumed, not proved: the arguments are `DD` (fully defined values). Measured by evaluating `shapeOk` on the IR of the 46 functions the pass rewrites in Examples/ and Fixtures/ (a temporary dump, not committed): it holds for digits, triangle, BTree.leftPath, rightPath, zigzag, Peano.ofNat, Chain.down, Chain.sum, Held.down, Held.sum, Tree.path, pushInto and GenericOption.Tree.insert. Not covered, by reason: (a) 12 have a list parameter that is not saved, so the pass also runs `cursorize` (addDigits, alternate, doubleAll, evens, insert, joinWith, maxList, sumList, incr, Perf.double, sumRec, Updates.double); the proof does not model cursorize. (b) groupThousands (parameter `ds : List Char`, saved) and UInt64.pow (parameter `x : UInt64`) have a parameter type on which `coerce` is not the identity; the call binds parameters with `coerce`, the loop assigns them as they are, and the proof assumes the two agree. (c) Cmd.nest has a `declare` (no-`declare` is assumed so every environment value is defined). (d) 18 call other functions or use primitives outside `pureW` (luhnSum, isort, renderList, sizeList, renderPairs, sumPairs, Batch14.takeOne, Printing.takeOne, comparePre, leftSum, sumTo, countSteps, StrPos.walk, walkBack, walkRaw, walkIter, fields, walkSlice); `rec_of_run` needs the body to call only itself. The converse (the loop returns, so the recursion returns the same) is not proved. No case where the pass is wrong was found.
- **IR `&&` and `||` are lazy; and_rule and or_rule are proved without StateFreeBool; the inline and dead-let shapes are guarded, not proved (2026-12-13).** Follow-up to M3 of proposals/proofs-0.8.md, on branch `proofs-m3-lazy-bool`. (1) The IR evaluator (`Leanto/IR/Eval.lean`) evaluated `bool_and` and `bool_or` strictly, so both operands ran. simpBool rewrites `if x then x else r` into `x || r`, so `r` ran even when `x` was true. The arms are now lazy, as Lean's `&&` and `||` are and as the backends' short-circuit operators already were. Fuel monotonicity of the two arms is proved from their operands' (`goodAt_prim_and`, `goodAt_prim_or` in `Correctness/Eval/Fuel.lean`), so they need no `PrimsMono` hypothesis. (2) The case is `Fixtures/LazyBool.lean`: `orElseHead x xs` and `andHead x xs`, where `headBool [] = xs[0]!` panics if it runs. Eight replay cases in `Fixtures/Replay/LazyBool.lean`; `bin/test --lang ir` replays them all and they agree with Lean. (3) `and_rule` and `or_rule` (`Correctness/Passes/Simplify.lean`) are proved from `ProbeZero` (M1's assumption, not discharged here) and a hypothesis that the operand returns a Bool whenever it returns. `StateFreeBool` is gone. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` only. Not proved: the simpBool traversal, and `not_rule` and `ret_const_rule`, which still take `StateFreeBool`. (4) Two hazards, handled by rule-side checks in `Leanto/IR/Simplify.lean`, not proofs. `inlineTemps` moves a read of a name to its use; an `assign` to that name in between would change the value read, so `inlineUnsafe` refuses that `let` (`readMovesPastWrite`). `dropDead` drops a `let` of an assigned name, which then faults at the assign; `useCounts` counts assigned names as used, so it keeps them. No theorem states that either rule preserves evaluation. A first version refused every `let` that reads an assigned name. That changed the generated code of 114 files (for example `const acc3 = s2` in `s2 = s2 + x` loops, which is safe), so the check was narrowed to the position described above. (5) `bin/gen-diff origin/main`: the generated code matches origin/main except for the new fixture: its files, the entries that register it (the replay suite list, the `Inhabited` instance lists in `tests/ir/Fixtures.json`, the eight `replay.json` records), and line numbers in comments that cite `Fixtures/Replay/All.lean`. Nothing that existed changed. `bin/test --lang ir` passes (build and ir lanes). `tests/vectors/SHA256SUMS` was updated for the new `replay.json` by hand, to the hash of the file this tree generates, rather than by `bin/test --update`, which would also have rewritten every other snapshot. Not run: the full `bin/test`, `bin/test --stamp`, `bin/corpus`, `bin/fuzz`.
- **Translation validation coverage: more forms transcribed and proved, proofs-0.8 M2 (2026-12-12).** The typed transcription (`Leanto/Transcribe.lean`) now prints field access `e.f`, structure and inductive construction by field name (every field; a proof field the IR erases refuses the value), `match` on a user inductive or structure (arms bind by position, `_` for the rest), lambdas, applications of function values, function types, array, `Except` and `Nat53`/`Int53` types, char, signed and Float literals, and the user types a signature, constructor or match mentions (read from the Lean environment). Non-exported functions are transcribed and proved too, callees first, so a call of a helper is a call of its proved transcription (`validateModule` and `dump-ir --lean` pass every lowered function; only exported ones get a verdict). A primitive lowering maps from several Lean functions (`list_map`: `List.map`, `List.mapTR`, `Array.map`; `array_size`: `Array.size`, `ByteArray.size`) is resolved by the containers of its variable arguments (parameters and `let`s; `@&` borrow metadata ignored); with no container evidence the first candidate in table order is printed and the proof decides it. The primitives lowering builds without a table entry (`Option.some`/`none`, `List.sum`, `List.contains`) are in `Lower.transcribeOnlyPrims`, which lowering does not read, and `Prims.lean` names them so `primTable` wins where both have one. The Java backend wrote the translation label only into a public entry's doc: an exported function with no entry had none; fixed (inert without `--validate`).

  **Measured** (`leanto validate --verbose`, this tree, before → after; the root is unchanged, the new fixtures are not in it):

  | | before | after |
  |---|---|---|
  | `Fixtures` root, 957 exported: proved | 277 | **545** |
  | printed, not proved | 2 | 50: 24 Lean rejects the printed text, 26 the automation proves nothing |
  | refused by the printer | 678 | 362 |
  | `Examples`, 102 exported: proved | 15 | **41** |
  | printed, not proved | 0 | 14 (9 no proof, 5 Lean rejects) |
  | refused by the printer | 87 | 47 |

  Refusals after, Fixtures (before: form construct 96, form lambda 93, call helper 83, form field 72, prim with no Lean function 61, type array 58, form match 30, type map 27, signature 27, recursion mutual 24, type named 20, callee refused 16, type fn 16, form declare 15, literal char 12, others): callee refused 121 (a helper that is polymorphic or a loop, such as `List.elem`, `Option.bind`), form declare 41 (`for`, `var`, `assign`, `loop`: not transcribed), type map 30 and type tmap 14 (maps: the prims `map_*`/`tmap_*`/`set_*` are in tables the printer does not read yet), recursion mutual 24, prim `map_empty` 17 (a map prim), USize signature 16 (USize is lowered as uint 64), type parameters 11, `panic_unless` 11 (no Lean function), construct 7 (a proof field erased), `map_size` 6, `enum_eq` 6, form var 6, and smaller. Not done: maps, loops, polymorphic helpers, USize, `Fin`/refined types.

  **Printed but not proved, open printer bugs.** The 24 "does not elaborate" are printer exactness problems, labelled tested only: (1) a list literal (`list_cons`/`list_nil`) at array type: the IR does not say whether an array or a list was meant, so a list is printed and Lean rejects it (`Fixtures.Finite`, `Fixtures.PairFold`); (2) refined parameters (`Fin n`, `Vector`) are `Nat`/`Array` in the IR and the signature check does not see the refinement (`Fixtures.Refined`); (3) a container-less first-candidate guess (`prod_mk`: `Prod.mk` or `MProd.mk`, the do-block state) that Lean rejects. Repro: `bin/dev --dev lake exe leanto dump-ir --lean Fixtures.Finite > f.lean`, then `bin/dev --dev lake env lean f.lean`. **Unexplained:** `@[leanto] def mapSize (m : Std.HashMap Nat Nat) : Nat := m.size` in a module is absent from `leanto list` and `validate`, with no error; not investigated.

  **Trust, stated.** The label still names the plain IR. New trusted pieces: the container rule (the IR's variable types are the printer's own; a wrong container is refuted by the proof), the first-candidate guess (same), `transcribeOnlyPrims` (checked against `primTable` by name at run time). No new hint lemma was needed: every new form proved with the existing tactic ladder. `Correctness/` builds and `tests/correctness/run.sh` passes. The Fixtures run now takes about 40 minutes (80 s before this change): every printed helper is proved too, and each failing rung costs its heartbeats.

  **Tests.** `tests/validate/run.sh` (run with `bin/dev bash`): the labels in six languages on `Fixtures/Validate.lean` (five proved, one refused: `bumpUSize`, a USize signature), and `tests/validate/Mutant.lean`, one module per process, 15 cases: each form (field access, construction, `match`, a helper callee, a lambda, `Char`, `Int8`, `Float`, `Except`, `Option`, `List.sum`, `List.contains`, `Array.size`, `Array.foldl`) has one replaced piece of its printed transcription, which must be tested only while the right one is proved. Fixtures: `Fixtures/ValidateForms.lean` (7 functions) and `Fixtures/ValidateMore.lean` (9): all proved. Without `--validate`, generated code is byte-identical to `origin/main`: `bin/gen-diff origin/main` printed "generated code is byte-identical (1193 files)" after the Java change; the later `Transcribe.lean` edits (the prim choice) are read only by `--validate` and `dump-ir --lean`, so that run stands for them too. `bin/dev --dev lake build Fixtures.Validate Fixtures.ValidateForms Fixtures.ValidateMore` and `bin/dev lake build` succeed.

- **TypeScript ordered map: insert, find and erase equal `Std.TreeMap`'s on the in-order sequence (2026-12-12).** `Correctness/Runtime/TSTreeMap.lean` transcribes the `runtime/ts/runtime.ts` TreeMap operations `treeCompare` (bigint branch), `treeH`, `treeSz`, `treeMk`, `treeBalance`, `treeInsert`, `treeEraseMin`, `treeErase`, `treeFind` and `treeBuild` as verbatim source blocks (checked by tests/correctness/run.sh) over a `TNode` inductive that carries the runtime's `height` and `size` fields. Host clauses, stated: H1 bigint `<`/`>`/`===` are the order and equality of the values; H2 `===` on node references (`treeErase`'s `l === n.left`) is Lean's `=`, object identity, and both branches have the same in-order sequence, so the proof does not depend on whether the test fires; H3 `(lo + hi) >> 1` is `/ 2` on the sizes the builder reaches. **Proved** (no sorry, `#print axioms` gives only propext, Classical.choice, Quot.sound; `tIns_ino` and `tFind_eq` give only propext and Quot.sound): `tBal_ino` (rotations keep the in-order sequence whatever the shape), `tIns_ino` (`ino (tIns n k v) = insertKV (ino n) k v` on a sorted tree), `tFind_eq` (`tFind n k = lookupKV (ino n) k`), `tMin_spec` (leftmost entry is the head; `tEraseMin` drops it), `tErase_ino` (`= eraseKV (ino n) k`), the sorted-list lemmas (`insertKV_sorted`, `eraseKV_sorted`, `lookupKV_insertKV`, `lookupKV_eraseKV`), and the Std bridge `std_get_ofList` (for sorted `L`, `(TreeMap.ofList L compare)[a]? = lookupKV L a`, via `getElem?_ofList_of_mem` and `getElem?_ofList_of_contains_eq_false`). Main theorems: `tree_get_std` (`tFind n k = (ofList (ino n) compare)[k]?`), `tree_insert_std` and `tree_erase_std` (the result stays sorted, and its `get?` is Std's `insert`/`erase` `get?`). **Not proved:** `treeBuild` (its in-order sequence), `size` (`tSz` as the length of `ino`), `contains`/`has` as separate functions, the `treeIterator`s, the string branch of `treeCompare` (a separate file, with string offsets), HashMap (the PMap with its undo log), and the `Key` order for types other than bigint. **Bugs:** none found in the TreeMap operations; the one deviation noticed is that the model's `tErase` tests identity with Lean `=` on the whole subtree, which is only the host's `===` by reference, and this is a stated clause (H2), not a verified fact. Checks: `bin/dev --dev lake build Correctness.Runtime.TSTreeMap` succeeded; `bash tests/correctness/run.sh` reported "34 file(s), no sorry/axiom; 195 quoted runtime source block(s) current"; `#print axioms` on the three main theorems (`tree_get_std`, `tree_insert_std`, `tree_erase_std`) and on `tIns_ino`, `tErase_ino` and `tFind_eq` was run from a temporary probe module, then deleted.
- **TypeScript runtime beyond arithmetic, second pass: mergeSort, the rest of the TreeMap API, and the string basics (2026-12-12).** New files: `Correctness/Runtime/TSSort.lean`, `TSTreeMapApi.lean`, `TSString.lean`, `TSStringUtf8.lean`; each runtime function is quoted verbatim in a `/- source:` block (222 blocks now, checked by tests/correctness/run.sh). **Proved** (no sorry; `#print axioms` gives only propext, Quot.sound, and for most also Classical.choice): `mergeSort_correct` (`mergeSort le xs = List.mergeSort xs le` for every `le`, the loops transcribed as `mergeLoop`/`drain`); `tBuild_ino` (`treeBuild`'s in-order sequence is `(es.drop lo).take (hi - lo)`); `SizeOk`, preserved by `tMk`, `tBal`, `tIns`, `tEraseMin`, `tErase`, `tBuild` (`sizeOk_*`), so the `size` getter is the entry count (`size_eq_length`, `tree_size_std`); `walk_ino` (`treeWalk` with its accumulator as the state is a left fold of `ino`), hence `treeMapToList`/`Keys`/`Foldl`/`treeSetFoldl` (`treeMapToList_eq`, `treeMapKeys_eq`, `treeMapFoldl_eq`); the Std bridge `std_toList_ofList` (for a sorted list, `(Std.TreeMap.ofList L compare).toList = L`, via `ordered_keys_toList`, `mem_toList_iff_getElem?_eq_some`, `List.Perm.eq_of_pairwise`), giving `tree_toList_std`, `tree_keys_std`, `tree_foldl_std`, `treeMapGetD_std`, `treeMapHas_std`, `treeMapMinKey_std`, `treeMapMaxKey_std` (`minKey?`/`maxKey?`); `treeMapAll_toList`, `treeMapAny_toList`, `treeSetAll_keys`, `treeSetAny_keys` (against `toList`, which is what the evaluator reads: Std states no lemma for `any`/`all`); `treeMapFilter_std` (sorted, size right, `toList` equals `Std.TreeMap.filter`'s via `toList_filter`) and `treeSetFilter_ino`; `treeMapOf_std` (the insert loop is `Std.TreeMap.ofList`: sorted, size right, `get?` agrees, later pairs replace earlier). Strings: `strLength_correct` (= `String.length`), `charOfNat_correct` (= `Char.ofNat`), `charLt_correct`/`charLe_correct` (= `Char` `<`/`≤`), `stringLt_correct` (= `String.lt`, by `String.lt_iff` and the list order), `strUtf8Size_correct` (= `String.utf8ByteSize`). **Modelled, trusted** (`-- model:`): a JS string is its list of UTF-16 units (`Units`), well formed because the generated code builds every string from Lean `Char`s (`enc`); `codePointAt` (ECMA-262 CodePointAt), the string iterator step, `String.fromCodePoint` (`encCP`); `TextEncoder.encode` as the bytes Lean stores for the string (`utf8Encode`: the claim that the host's UTF-8 encoder and Lean's `String` agree on well-formed text); the `utf8Of` cache as the value it returns (a function of the string). `Array.prototype.slice`, `every`, `some`, `filter` as `take`/`drop`/`all`/`any`/`filter`. A value that is itself `null` in a `TreeMap` is refused by design (docs/design.md §3.3.1), so `treeMapGet` returns `Option V` for the node's value. **Not proved:** the UTF-8 position functions `strIsValid`, `strGet`, `strPrev`, `strExtract`, `strFind`, `strRevFind`, `strFindStr` (they need the first/continuation byte classes of `String.utf8EncodeChar`: Lean's `isUTF8ContinuationByte_getElem_utf8EncodeChar_*` lemmas are private to their module, so the proof has to redo them from the arithmetic definition; an attempt was started and dropped); `splitOn`, `strContains`, `strReplace`, `utf8`; `treeCompare`'s string branch; HashMap (`PMap` and its undo log, `mapInsert` … `mapUnion`, `setOfList`, `hashBig`/`hashStr`/`keyOf`); `valueEquals`/`mapEquals`; the codecs (`stringCodec`, `listCodec`, … and `parseJson`); the `ck*` argument checks (they only throw). `Std.TreeMap.values` has no lemma tying it to `toList`, so `treeMapValues_eq` states `values = (ino n).map snd`, not a Std equation. **No bug found.** A differential spot check of `splitOn` and `replace` on overlapping inputs (`"aab".splitOn "ab"`, `"ababcab".splitOn "abc"`, `"aaa".splitOn "aa"`, `"xxabxxab".splitOn "xab"`, `"abc".replace "" "-"`) in Lean 4.36 gives what `String.prototype.split` and the runtime's `strReplace` give; this is a check by reading, not a proof. Checks: `bin/dev --dev lake build Correctness` and `bash tests/correctness/run.sh` ("38 file(s), no sorry/axiom; 222 quoted runtime source block(s) current").
- **TypeScript runtime: HashMap versions and the map functions (2026-12-14).** New files `Correctness/Runtime/TSHashMap.lean` and `TSHashMapApi.lean`; `PMap.#own`, `PMap.edit` and `mapInsert`, `mapGet`, `mapHas`, `mapGetD`, `mapErase`, `mapAlter`, `mapModify`, `mapInsertMany`, `mapGetBoxed` are quoted verbatim (233 blocks, tests/correctness/run.sh). **Proved** (no sorry; `#print axioms` gives propext, Classical.choice, Quot.sound): over a heap of `PMap` cells (`#data`, `#next`, `#undo`, `#run`, `#readers`), `Own h i m` (a version has entries `m`: it holds its own `Map`, or undoes its notes on the next version's) is functional (`Own.det`); `ownStep_spec` (the walk down the chain and the replay of the notes, `#own`, returns the version's entries and leaves every version's entries as they were); `edit_new` (all four paths of `edit`: a `PMap` being read, an object key needing a `ValueMap`, the line cut, the in-place update with its undo log): the new version has the entries with the updates applied, **every older version keeps its entries**, and every version still has entries; `logOps_undo` (the notes undo the updates). In `TSHashMapApi.lean`, with `Rep m hm` (`m k = hm[k]?`) and a lawful key `==`: `mapInsert_correct`, `mapErase_correct`, `mapInsertMany_correct` (the new version is `hm.insert`/`erase`/`insertMany`), `mapHas_correct`, `mapGet_correct`, `mapGetD_correct` (= `getD`, including the `undefined` value), `mapGetBoxed_correct`, `mapAlter_correct` (= `alter`), `mapModify_correct` (= `modify`). **Modelled, trusted:** a host `Map` as a function `K → Option V` (ECMA-262 `Map.prototype.set/get/has/delete`, SameValueZero). **Assumed, not proved:** `ValueMap` (the `KeyFn` hash index for object keys) implements that function; a host `Map` object is held by at most one `PMap` (the in-place update changes it, so a second holder would see the change); `kf`/`adopt` only index keys; `cut` (the size test) and `needConv` are free booleans (correct whichever way they fall). **Not proved:** `mapEmpty`, `mapOf`, `mapOfList`, `setOfList`, `setInsertMany`, `mapInsertIfNew`, `mapGetIn`, `mapAlterBoxed`, `mapUnion`, `mapInter`, `mapDiff`, `mapFilter`, `mapAll`, `mapAny`, `setEq`, iteration order, `hashBig`/`hashStr`/`keyOf`/`ValueMap` itself, and the UTF-8 position functions `strIsValid`, `strGet`, `strPrev`, `strExtract`, `strFind`, `strRevFind`, `strFindStr` (as before: they need the byte classes of `String.utf8EncodeChar`, whose lemmas are private). **Bugs:** none found. **Build state:** the merge of origin/integration-0.8 is clean, but `lake build Correctness` fails in files this branch does not touch, since `Leanto/IR/Eval.lean` now short-circuits `bool_and`/`bool_or`, so `evalExprD (d+1) env (.prim op args)` is no longer `rfl` for a variable `op`: `Passes/MachineEval.lean` (250, 261, 276), `Passes/UnrecurseLoop.lean` (143, 170, 555, 1419, 1514), `Target/Rust/Check.lean` (169, 418), `Target/TS/Sim.lean` (223). The Runtime modules all build. Checks: `bin/dev --dev lake build Correctness.Runtime.TSHashMapApi`; `bash tests/correctness/run.sh` ("54 file(s), no sorry/axiom; 233 quoted runtime source block(s) current").
- **Unrecurse is total; its fresh-name searches are proved, the pass itself is not (proofs-0.8 M3, 2026-12-12).** `Leanto/Unrecurse.lean` and the helpers it uses in `Leanto/IR.lean` (`mapExprs`, `lambdaRefsExpr`, `offsetsOf`, `advances`, `cursorBlock`, `localsOfBlock`, `renameBlock`, `firstFree`) were `partial def` or used `while` loops; they are now structural (the TailLoop section, the Rust tail-loop pass, is still `partial` and is a different pass). `firstFree taken base fuel k` replaces the `while` in `freshName` (bound `used.size + 1`) and in `cursorize` (bound `used.size + reserved.length + 1`). `bin/gen-diff origin/main` printed "generated code is byte-identical (1193 files)" for this change. **Proved** (`Correctness/Passes/Unrecurse.lean`, `#print axioms` gives only propext, Classical.choice, Quot.sound except `firstFree_spec`, which uses no choice): `firstFree_spec` (the search returns the candidate `candName base j` when the candidates before `j` are taken and `j` is free and in range); `firstFree_is_first`; `candName_injective`; `exists_free_of_blockers` (`L.length` blocked names leave one of the first `L.length + 1` candidates free); `exists_free_candidate`, `fresh_name_exact` (for `freshName`'s bound the search returns the least free candidate, the one the unbounded loop returns, so the bound changes nothing); `cursor_name_exact` (the same for `cursorize`). **Not proved:** that `Leanto.IR.unrecurse` preserves meaning. That statement needs the frame-and-stack invariant of the rewritten loop, the renaming of unwinding copies and `cursorize`, and it is not closed. **Measured** (not a proof): a differential run evaluated the original and the rewritten function with `evalCall` on 17 rewritten functions: 1421 calls, 0 mismatches. The pipeline rewrites 46 functions (types recovered from the IR body; the arm binders have no recorded type, so this is a lower bound on the rewritable shapes); with plain-mode inputs 24 rewrite. 223 self-calling functions in Fixtures are refused, an upper bound on what the pass cannot do (raising the arm-binder default from nat to the real type moves the plain-mode count from 24 to 46). **Two apparent mismatches were an artifact:** running `StrPos.walk` and `walkSlice` alone, as a one-function `Program`, refuses calls to `Char.utf8Size`/`Char.toString` and changes their order; the full-program run gave 324/324 agreement. **Precondition found:** the rewrite is only faithful when the body ends on every path (`ends`). A body that falls through, without a return, loops forever in the rewritten program and faults in the original. The `ends` check in `Leanto/Unrecurse.lean` is the guard. Checks: `bin/dev --dev lake build Correctness.Passes.Unrecurse` succeeded; `bash tests/correctness/run.sh` reported no sorry/axiom. Not run here: `bin/test` (full), `bin/test --stamp`, `bin/corpus`, `bin/fuzz`.
- **Rust runtime: `Nat`, `Int`, `Nat53`/`Int53`, `List` and `Map` proved equal to Lean's, over trusted host models (2026-12-12).** Link 4 of the Rust end-to-end chain (proofs-0.8). `Correctness/Runtime/HostRust.lean` (the trusted `-- model:` clauses: `u64`/`i64` `checked_*`, casts, shifts, num-bigint's `BigUint`/`BigInt`), `Rust.lean` and `RustStd.lean` transcribe `runtime/rs/rt.rs` line by line, each function quoted in a `/- source:` block that `tests/correctness/run.sh` checks (270 blocks current). **Proved** (160 theorems; `#print axioms` on all of them: only `propext`, `Classical.choice`, `Quot.sound`, or fewer): (1) `Nat` (`N.small`/`N.big`, invariant `N.Ok`: `Big` only above `u64::MAX`): `nat_add`, `nat_sub`, `nat_mul`, `nat_div`, `nat_rem`, `nat_shl`, `nat_shr`, `nat_and`, `nat_or`, `nat_xor`, `pow`, `cmp`, `==`, `to_u64`/`to_usize`, `to_u8..to_u64_wrapping`, `to_i8..to_i64_wrapping`: each preserves the invariant and its value is Lean's (`natAdd_spec` ... `natPow_spec`; `none` is the runtime's panic and `natPow_spec`/`natShl_spec` say exactly when). (2) `Int` (`Z.small`/`Z.big`): `int_add`, `int_sub`, `int_mul`, `int_neg`, `int_div`, `int_rem` (the fast path through `checked_div_euclid`/`checked_rem_euclid`, and the big path, truncated division corrected to Euclid, are both `Int.ediv`/`Int.emod`), `cmp`, `==`, `to_nat`, `nat_abs`, `From<Nat>`; `sint_of_int8/16/32/64` equal `Int8.ofInt` ... `Int64.ofInt`; `sint_pow8/16/32/64` equal `Int8.pow` ... `Int64.pow` for every `Nat` exponent (the bit loop of `sint_pow_generic` is matched to the TypeScript square-and-multiply loop, whose BitVec image `Correctness/Runtime/TS.lean` already proves). (3) `Nat53`/`Int53`: `add_n53`, `sub_n53`, `mul_n53`, `div_n53`, `mod_n53`, `add_i53`, `sub_i53`, `mul_i53`, `neg_i53`, `div_i53`, `mod_i53`, `n53_to_i53`, `i53_to_n53`, `n53_of_nat`, `i53_of_int` equal `Leanto.Nat53`/`Int53` (so the division and remainder that Kani could not finish, 2026-12-12, are proved here). (4) `char_of_nat` is `Char.ofNat`. (5) `List` (as Lean's `List`, the `VecDeque`/iterator operations as host clauses): `length`, `cons`, `push`, `pop`, `take_last`, `append`, `reverse`, `map`, `filter`, `filter_map`, `fold`, `foldr`, `any`, `all`, `find`, `partition`, `zip`, `zip_with`, `map_idx`, `zip_idx`, `head`, `last`, `head_d`, `at`, `get_nat`, `get_d`, `take`, `drop`, `skip`, `extract`, `erase_idx`, `erase_idx_bang`, `set`, `modify`, `fold_range`, `any_range`, `all_range`, `filter_range`, `replicate`, `range`, `sum` (`Nat` and `Int`), and `merge_sort` (equal to `List.mergeSort` for every comparison function, not only total preorders). The index-taking ones are proved for lists shorter than `2^63` (`hlen`; a `VecDeque` is at most `isize::MAX` long) and cover a `Nat` index beyond `usize` (`usize::MAX` clamp). (6) `Map` (a `BTreeMap`, modelled as its entries; `Rel m h`: same `m[k]?` as the `Std.HashMap` `h`): `insert`, `insert_if_new`, `erase`, `get_opt`, `get_d`, `at`, `alter` and `modify` (both paths: unshared in place, shared by value), `insert_many`. **Trusted:** `HostRust.lean` and the host clauses at the top of `RustStd.lean` (`checked_*`, `wrapping_mul`, `as` casts, `leading_zeros`, `try_from`, `Ord::min/clamp`, `div_euclid`/`rem_euclid` on `i128`, `VecDeque`, `BTreeMap`, `char::from_u32`, num-bigint's exact operations and truncated `div_rem`, 64-bit `usize`); `FnMut` closures as pure functions; the `Arc` and `ManuallyDrop` ownership machinery (not modelled; values only); a `BigUint` below `2^(2^64)` (`Huge`, used by `nat_shr` with a big count: the runtime answers 0); out-of-memory aborts. `bigAndLowMask` is only valid for masks `2^k - 1` (its one use). **Not proved:** strings (`str_length`, `str_utf8_size`, `str_is_valid`, `str_get`, `str_prev`, `str_extract`, `str_find*`, `str_split_on`, `str_replace`, `str_contains`, `str_intercalate`, `str_chars`, `str_utf8`, `str_push`): they need a bytes-to-characters model of `str` (`is_char_boundary` against `String.Pos.Raw.isValid`) that was not built; `Map` iteration and bulk operations (`size`, `filter`, `all`, `any`, `union`, `inter`, `diff`, `key_list`, `to_list`, `value_list`, the `set_*` forms); `TreeMap` (a hand-written balanced tree, `rt.rs:4045-4300`, ordering and balance); `FromStr`/`parse_decimal`, `Display`, `Hash`, `Ord`/`PartialEq` of `List`/`Map`/`Rec`; the JSON codecs; floats; `List::new`, `panic*`. **Trusted by omission:** the `unsafe` `Deep`/`Rec` machinery (`rt.rs:1043-2120`), `Drop` and the type-erased passes. **No function was found to differ from Lean on an input it accepts.** Two behaviours that are not bugs but are the runtime's limits, stated in the theorems: `Nat::pow` panics for a base above 1 and an exponent of `2^32` or more, `Nat::shl` panics for a count of `2^64` or more (Lean would need more memory than exists either way). Checks: `bin/dev --dev lake build Correctness.Runtime.RustStd` succeeded; `bash tests/correctness/run.sh` reported "35 file(s), no sorry/axiom; 270 quoted runtime source block(s) current". Not run: `bin/test`, `bin/test --stamp` (by instruction).
- **Translation validation in the pipeline: `gen --validate`, measured, proofs-0.8 M2 (2026-12-12).** `leanto gen <Module> --validate` (and `leanto validate [--verbose] <Module>`, which prints the verdicts) proves, for each exported function `f`, `f = f_ir` where `f_ir` is the typed transcription of its plain IR (M0), and writes into the function's doc comment, in every language, `leanto: translation proved (pre-pass IR = source, mechanically checked)` or `leanto: translation tested only (<reason>)` (`Leanto/Validate.lean`, `Leanto/Transcribe.lean` split into `transcribeParts` and `renderModule`). The proof is a ladder of tactics, each tried in a chunk of its own, and a proof counts only if it elaborates without error and `#print axioms` shows propext, Classical.choice and Quot.sound. Callees are proved first and their equations are simp lemmas for their callers. Without the flag the generated code is unchanged (`tests/validate/run.sh`, in the build lane, checks the labels in all six languages on `Fixtures/Validate.lean`: four proved, one refused, none without the flag). **Measured** (`leanto validate`, this tree): over the Fixtures root, 957 exported functions: **277 proved**, 2 printed but not proved (`Fixtures.NestedOption.nestedEq`, `Fixtures.Semantics.strChars`), 678 refused by the printer: form construct 96, form lambda 93, call helper 83, form field 72, a primitive with no Lean function 61 (23 primitives), type array 58, form match 30, type map 27, signature 27 (16 `USize`, 11 type parameters), recursion mutual 24, type named 20, callee refused 16, type fn 16, form declare 15, literal char 12, type bounded 8, literal sint 6, type tmap 4, literal float 4, type except 3, and 3 others (1 each: form var, form apply, a private name). Over Examples, 102 exported: **15 proved**, 87 refused: form field 19, form lambda 16, form construct 12, callee refused 9, literal char 6, call helper 6, prim 6, type array 5, form declare 4, form match 3, type map 1. Baseline on main: `dump-ir --lean Fixtures` printed 290 and refused 667 (the M0 entry says 287; the measured count is 290). The 11 difference is the `USize` refusal below. Validation of the Fixtures root takes about 80 s.

  What the proofs needed (each found by a failing case, `leanto validate --verbose`): (1) `simp_all` with the transcription in its simp set loops on a recursive transcription (triangle): the transcription is unfolded instead, and a failed attempt's logged heartbeat error, which `first` does not discard, is why each rung is its own chunk. (2) A `have` or `let` in the transcription that `simp_all` does not reduce, and an `if` whose other branch a bound refutes (`maxList`, `insert`, `digits`): `dsimp`/`unfold` then split, then `intros; exfalso; omega`. (3) A caller needs its callee's equation (`isort` needs `insert = insert_ir`): proved callees become simp lemmas. (4) `String.append` against `++` and `x.toUInt64 * 3` against `UInt64.mul`: a closing `rfl`. (5) `Int.neg`, `Int.sub` and `Int.negSucc` written as functions: the hint lemmas. `Fixtures.Regress.payload` is proved with the hints in the environment; I did not isolate which hint it needs. **The spike's `addDigits` failure was the recursion depth limit, not a missing lemma**: `maxRecDepth 2000` closes it with `fun_induction` and `simp_all`, so it needed no hint. Hints (`Correctness/Validate/Hints.lean`): `int_neg_eq` and `int_sub_eq` (no axioms), `negSucc_eq` (propext and Quot.sound), and `forIn_array_foldl` (a `for` over an `Array` yielding an accumulator is `Array.foldl`; proved from core's `forIn_pure_yield_eq_foldl`, axioms propext and Quot.sound). `foldl_acc_add` is proved but not a default simp lemma: its right-hand side is a `foldl` of the same shape. **The loop hint is unused**: the printer refuses arrays (58 in Fixtures) and so the index loop of `ArrayLoops.sumArr` (it is a call of a non-exported helper `sumArr.loop1`); the loop shape needs the printer to transcribe array types and loops first, which M2 did not do. Hint files exist only in this repository (`Correctness/`): a host project gets the tactics without them, so its proofs are a subset.

  A wrong transcription is not proved, and the validator found a real printer bug: `USize` lowers to the IR's `uint 64`, the same as `UInt64`, so the printed signature of the twelve `USize` functions of `Fixtures.USizes` (and `UIntFloat.toFloatUSize`) was a `UInt64` one, and the theorem `f = f_ir` did not typecheck. The printer now refuses a signature with `USize` (16 refusals, 11 of them functions that used to print). `tests/validate/Mutant.lean` writes the `-` of `Fixtures.Validate.gap` as `+` in its printed transcription: the right transcription is proved, the wrong one tested only. **Refuted means "not proved" here**: the validator finds no counterexample, so a wrong transcription is tested only because no proof exists, which is what the label says. Not proved, and why: `nestedEq` (nested `Option` matches with `none = val` hypotheses: needs case analysis on the values, not `split`), `strChars` (`String.toList` against `String.toListImpl`, which `rfl` and `simp_all` do not identify), and the 678 refusals, which are the printer's coverage, not the automation's: of the 279 functions it prints, 277 are proved. **What stays trusted** (the label says "translation", for the plain IR, never the generated code): the printer and its primitive table (read at run time from `Lower/Prims.lean`), the backends, the Lean elaborator and the kernel, and the hint files' statements (proved, but the hints are only as good as their statements). The printer checks the arity and `USize`, not the rest of a signature: a type mismatch in a transcription is caught by the proof, not by the printer.

- **Simplify is total, four of its Boolean rewrites are proved, and two rules are unsound under the evaluator (2026-12-12).** M3 of proposals/proofs-0.8.md, first pass. `Leanto/IR.lean` and `Leanto/IR/Simplify.lean`: the helpers were `partial def`, so nothing about them could be proved; they are now structural mutual recursion with the same definitions (`boundIn`, the use counts `countExpr`/`countStmt`/`countBlock`, substitution `substBlockM`, `hasEffect`, `effectLets`, `literalLets`, `dropDead`, `simpBool`). `dropDead` iterates `counts.size + 1` rounds, not until a fixed point. `Correctness/Passes/Simplify.lean` proves `and_rule`, `or_rule`, `not_rule`, `ret_const_rule`: each rewrite of an `if` to a `return` gives the same flow from the same state, with fuel one unit less. The eager operand of `and_rule`/`or_rule` is a hypothesis, `StateFreeBool`, because the evaluator evaluates `bool_and`/`bool_or` arguments strictly. **Counterexample (not fixed):** `if x then return x else return xs[0]` with `xs` empty returns `ok true` for `x = true` before `simpBool` and fails `list_at past the end` after it, because `simpBool` rewrites the `else` into `x || xs[0]`, which evaluates `xs[0]`. Minimal program: one `bool` parameter `x`; the body above; `evalCall` at fuel 1000; run in `.lake/scratch-m3/E3.lean` (deleted). The backends emit short-circuit `&&`/`||`, so the evaluator is stricter than the output. Either the rewrite needs the operand to be state-free and total, or `bool_and`/`bool_or` must be lazy in the evaluator; that is a decision for the owner, not made here. **Dead-let and inline:** an earlier evaluator-level check (not kept) found two more shapes. `inlineTemps` moves a read across an `assign` of the variable it reads; `dropDead` drops a `let` whose name is later assigned, which faults with "assignment to an unbound variable". Use counts ignore assign targets. **Lower's output:** 12 fixture modules (755 functions, `dump-ir --plain`, post-simplify) contain 341 `assign` statements; none targets a `let`-bound name. Seven `let`s read a variable that a later `assign` changes and are read again after it (e.g. `Fixtures.Modify.modifyLoop`, `i2 := i` before `assign i := i + 1`); `simpBool`/`inlineTemps` leave these alone, but no proved precondition yet forbids them. **Not proved:** the dead-let rule, the inline rule, the `simpBool` traversal, `Unrecurse`, `Machine`. **Byte-identical:** `bin/gen-diff origin/main` (origin/main is `150a0d5d`, the commit before the first change here) printed "generated code is byte-identical (1193 files)" and exited 0, so the totalised simplifier leaves generated code unchanged. An earlier `bin/gen-diff main` (exit 1, 184 files) compared local `main`, which is about 150 commits behind this branch, so it measured other milestones and is not evidence about this change. Checks: `bin/dev --dev lake build Correctness` succeeded; `bin/dev lake build Leanto` succeeded; `bash tests/correctness/run.sh` reported "21 file(s), no sorry/axiom; 150 quoted runtime source block(s) current"; `#print axioms` on the four rule theorems gave only `propext`, `Classical.choice`, `Quot.sound`.
- **`--require-spec=all`, and the specs that prove nothing (2026-12-12).** The two additions the 2026-12-11 entry left for a decision. (1) `--require-spec=all`: every spec that mentions a public function must be proved and not vacuous; the error names each spec that is not, with its file and status. Decided: "proved" is strict (`proved under assumptions` fails `all`); a spec that only assumes the function counts as one that mentions it; explorations are not specs and do not count. `one` (the default, and `--require-spec` alone) and `any` are unchanged. (2) Vacuous specs, read from the statement's `Expr` (Leanto/Vacuous.lean, not its text): `True`, a reflexive relation (`=`, `HEq`, `↔`, `≤`, `≥`) with the same term on both sides, and a conclusion that is one of its own hypotheses. A warning in `leanto check`, `gen --proofs` and `contract`; under `all` it is not a proof; under `one` it still is, as before. The check is structural: `f n + 0 = f n` is not flagged, and `f n = g n` for another `g` is not. Run over Specs/, proposals/ and Proofs/ (50 specs): no warning. Fixtures: SpecGateAll (passes every gate), SpecGateTested (`one` passes, `all` names `clampKeeps`), VacuousSpec (three vacuous specs warned and named under `all`, a meaningful `sameValue` not); tests/contract/spec-gate.sh and vacuous.sh, run by the build lane. The contract block is unchanged: a vacuous spec still reads `proved` there, which is true of it; the reason is in the warning and the JSON.
- **Typed transcription of the plain IR, proofs-0.8 M0 (2026-12-12).** `leanto dump-ir --plain` prints the bodies `machinePass` reads (`plainOf`: `State.plain` where a function has loops, the body before `Unrecurse` otherwise), before `Machine`; no generated code changes. `leanto dump-ir --lean` prints, per `@[leanto]` function, a Lean definition `<f>_ir` from that IR (`Leanto/Transcribe.lean`): the primitives' Lean functions come from `Lower/Prims.lean`'s `primTable` (and `constructorPrims`, which lowering builds directly for `List.nil`/`List.cons`), read at run time, so the printer and lowering cannot disagree. A `Decidable` comparison prim prints as the proposition it decides (`nat_eq` is `a = b`, in a value `decide (a = b)`); `Nat` `+ - * / %` print as notation, the same functions. Measured over the whole `Fixtures` root (954 functions): **287 printed, 667 refused**; every printed definition elaborates (checked with a scratch module importing `Fixtures`, not committed). Refusals by reason: type with no spelling yet 141 (array 63, map 27, named with arguments 20, fn 16, bounded 8, tmap 4, except 3), `form construct` 96, `form lambda` 93, `call helper` 83 (a call of a function that is not `@[leanto]`), `form field` 72, `form match` 30 (on a type other than `List`/`Option`), `recursion mutual` 24, `callee refused` 16, `prim <op>` with no Lean function (61 refusals over 23 primitives; `map_empty` 15), `form declare` 15, `literal char` 12, `signature` 11 (erased arguments), `literal sint` 6, `literal float` 4, a private name 1 (the buckets sum to 667). Printing found three bugs of its own, fixed: a private name (`_private.M.0.f`) is not an identifier; a refusal reason that wraps across lines left code behind a comment; and a local name could resolve in the declaration's namespace (`Int64` inside `Examples.Validators`), so prims and types print from `_root_`. Proved (`Correctness/Validate/Deep.lean`, `OneOp.lean`, `#print axioms` checked by `#guard_msgs`): `Fixtures.Deep.sumList`, `triangle`, `evens` equal their `_ir` (`fun_induction` on the source; `triangle_ir` needs one `rw`, not `simp`, since its equation unfolds again; `evens` has three cases and `beq_iff_eq`), and the one-primitive `Fixtures.Float.add`, `Float.pow2` and `Fixtures.Numbers.udiv` (`rfl`). Axioms: `sumList`, `triangle`: `propext, Quot.sound`; `evens`, `Float.pow2`, `Float.add`: plus `Classical.choice`; `udiv`: `propext`. Not proved, and refused by the printer: the spike's `UserInstances.keyEq` (calls a helper), `revCompare` (`form field`), `Collections.lookup` (`map`), `Refined.Range.width` (`field`), `Bounded.Lease.endsAt` (`bounded`); `addDigits` is printed and not proved (the spike's automation did not close it either). `tests/correctness/transcribe.sh` (build lane) regenerates the three committed printed files (`DeepIr`, `FloatIr`, `NumbersIr`) and checks that `--plain` has no stack primitive or loop. Open: the printer needs `constructorPrims` to match the lowering's `List.nil`/`List.cons` cases by hand (a table, not a check); `dump-ir --lean` does not check that a printed definition's Lean type is the source's beyond the explicit-argument count.
- **The inline `uint*`/`sint*` operators and the shifts equal Lean's, over trusted host models (2026-12-13).** The `uintPrim` and `sintPrim` printers in `Leanto/Backend/{Python,Ruby}.lean` are quoted in `/- source:` blocks (the wrap lines and the match arms, exact substrings), and each printed form is modelled over the host operations and proved equal to the Lean operation that `Leanto/IR/EvalPrim.lean` evaluates it with, at widths 8, 16, 32 and 64: unsigned `add sub mul div mod and or xor shl shr not eq lt le of_nat`, signed `add sub mul div mod pow neg abs not and or xor shl shr eq lt le to_nat of_int`. The width-generic `BitVec` facts are in `Correctness/Runtime/FixedWidth.lean` (the sign wrap as `sintWrap`, and the shift and `toInt` lemmas). The new host clauses: H8 (`&`, `|`, `^` on nonnegative `int`s are the `Nat` bitwise operations), H9 (`&`, `|`, `^` on signed `int`s are the `w`-bit two's-complement operations on in-range operands: **trusted**, since Lean 4.36 has no `Int` bitwise operation to derive it from), H10 (`a << k` is `a * 2^k`), H11 (`~a` is `-a - 1`). Shift amounts: the unsigned printer's `b % w` and the signed printer's `rt_sint_shift`; the literal branch `k % w` is shown equal to `rt_sint_shift`. **Not proved:** the `sint<s>_to_sint<t>` wrap, `of_bool`, the signed `of_nat`/`of_uint` printers as separate statements (they print the same wrap as `of_int`), and the unsigned `to_nat` printer (the identity). **Not modelled:** the operand precedence and parenthesization the printer inserts (the printed text is taken to parse as the arithmetic it stands for). This supersedes the "not proved" list of the 2026-12-12 entry for these operators and for `Int8.shiftLeft`/`shiftRight`. Checks: `bin/dev --dev lake build Correctness` succeeded; `bash tests/correctness/run.sh` reported "4 file(s), no sorry/axiom; 58 quoted runtime source block(s) current"; `#print axioms` on the 340 operator theorems in `Correctness/Runtime/Python.lean` and `Ruby.lean` (names `py_`/`rb_`) gave only `propext`, `Classical.choice`, `Quot.sound`. No counterexample found.
- **Python and Ruby runtime arithmetic equals Lean's, over trusted host models (2026-12-12).** `Correctness/Runtime/Python.lean` and `Correctness/Runtime/Ruby.lean` (milestone M4 of proposals/proofs-0.8.md) transcribe the arithmetic core of `runtime/py/leanto_rt/__init__.py` and `runtime/rb/lib/leanto/runtime.rb` line by line, each function quoted in a source block that `tests/correctness/run.sh` checks against the file. The host's operations are trusted `-- model:` definitions: Python `//` and Ruby `/` as `Int.fdiv`, `%` as `Int.fmod`, `&` with a mask `2^k-1` as `x % 2^k` (two's complement), `abs`, and `chr` as the code point. Proved: `nat_sub`, `nat_div`, `nat_mod`, `int_div` (Euclidean, `Int.ediv`), `int_mod` (`Int.emod`), `int_to_nat` (Ruby), `char_of_nat` (`Char.ofNat`), the `Nat53`/`Int53` operations against `Leanto.Bounded`, and the sint helpers: `sint_div` is `Int.tdiv` before the backend wrap, and the wrapped value equals `Int8.div` ... `Int64.div`; `sint_mod` equals `Int.tmod` and `Int8.mod` ... `Int64.mod`; `sint_pow` equals `Int8.pow` ... `Int64.pow`; the shift amount equals `smod` by the width. The wrap `((z + H) & (2H-1)) - H` from `Leanto/Backend/{Python,Ruby}.lean` is `z` modulo `2^bits`, in `[-H, H)`. No counterexample: every checked function equals its Lean primitive on all inputs. **Not proved:** `nat_repr` and `int_repr` (chunked decimal conversion), floats, the JSON codecs, the Ruby `!` validators, and the inline `uint*`/`sint*` operators the backend emits (only the wrap is covered). `Int8.shiftLeft` itself is not proved either: only its shift amount. Axioms of the main theorems: `propext`, `Classical.choice`, `Quot.sound` only.
- **Every primitive is depth-monotone; one restricted hypothesis is left (proofs-0.8 M1, 2026-12-12).** This replaces the `PrimsMono` hypothesis of the entry below. `evalPrim_good` (Correctness/Eval/PrimsEvalPrim.lean) proves that `evalPrim` is `GoodAt` in the depth index of its closure calls, given only the closure component of the induction invariant (`Inv`). The 296 arms of `Leanto/IR/EvalPrim.lean` are proved in `Correctness/Eval/PrimsArms1–5.lean` (232 top-level constructors, 41 float, 23 tmap, one shape each), the fixed-width `uint`/`sint` helpers in `PrimsFixed.lean`, and the dispatch over `Prim` in `PrimsDispatch.lean` (`evalPrimArms_good`). The helper lemmas are in `PrimsTac.lean` (forIn, `mapIdx` go loop, searches, merges, folds, `mapM`). Generator: `docs/spikes/primsmono/gen_arms.py`. The probe in `evalPrim`'s handler (`probeLoop`, arities 0..6 on `.undef` placeholders) is proved `GoodAt` (`goodAt_probeLoop`, `goodAt_tryCatch`, `evalPrim_eq` by `rfl`). **Still a hypothesis: `ProbeZero`** (PrimsEvalPrim.lean): on placeholder argument lists, `evalPrimArms (applyValD 0)` does not fail with the out-of-fuel fault. Every higher-order arm checks its data arguments before it calls a closure, and a placeholder fails those checks, so no closure runs. That is argued from reading the arms, **not proved per arm**; a tactic sketch that closes two arms (`list_map`, `map_insert`) by `simp` and `throw` lemmas did not scale yet to all 296 arms over lengths 0..6. The statement quantifies over all lengths, which is stronger than the probe needs. Fuel.lean's `fuel_mono_state`, `callRun_mono` and `evalCall_mono` now take `ProbeZero` as their only extra argument, and no longer take `PrimsMono`. Axioms of `evalCall_mono`, `fuel_mono_state`, `evalPrim_good`, `evalPrimArms_good`, `goodAt_probe`, `goodAt_tryCatch`, `probeArity_run`: propext, Classical.choice, Quot.sound. Checks: `bin/dev --dev lake build Correctness` succeeded; `bash tests/correctness/run.sh` reported "30 file(s), no sorry/axiom; 150 quoted runtime source block(s) current". Not run: `bin/test`, `bin/dev lake build` for leanto itself (the change is in the dev package only).
- **The IR evaluator is total by a depth index; fuel monotonicity is proved modulo the primitives (2026-12-12).** M1 of proposals/proofs-0.8.md. `Leanto/IR/Eval.lean`, `EvalPrim.lean` and `Value.lean` have no `partial def`. Evaluation takes a depth index `d` and recurses on it structurally (`| 0 => depthExhausted`), with the same `tick` points, so fuel accounting and fault kinds are unchanged. `depthBound p fuel = (fuel+1) * (p.nodes + 8)`; `Program.nodes` (set by `Program.ofModules`) is a computable node count, because `sizeOf` on `FnDecl` has no compiled code. The claim that the depth index never binds before fuel runs out is an informal argument (stack depth at most (ticks+1) times syntactic depth), **not formally proved**. `bin/test --lang ir` passes; the ir lane took 8 s (7 s before), the replay agrees on all cases. Correctness/Eval/Fuel.lean proves `fuel_mono_state` and `evalCall_mono` (a run not out of fuel gives the same value, fault and heap at more fuel), by induction on the depth index, **conditional on `PrimsMono`**: every primitive in `evalPrim` (296 arms in EvalPrim.lean) is monotone in its closure calls. `PrimsMono` is a hypothesis, not an axiom; the evaluator's own arms are proved without it. Axioms of the two statements: propext, Classical.choice, Quot.sound. Not done: the `example`s computing fixture functions; proving `PrimsMono`.
- **Kani proves the Rust runtime's Nat53/Int53 add, sub, mul, negation and conversions; division and remainder are open (2026-12-12).** `tests/kani/` verifies the islands at `runtime/rs/rt.rs:2382–2473` with Kani 0.68.0 (CBMC 6.11.0), by including `rt.rs` by path, so the published crate is unchanged. Measured here (aarch64 Linux, `rust:slim-trixie`, not yet run on the CI runner): `tests/kani/run.sh 1800`, the proved list, 19 of 19 `VERIFICATION:- SUCCESSFUL` (`max53_is_two_to_the_53_minus_1`; `in_range::` and `any_input::` `nat53_{add,sub,mul}`, `int53_{add,sub,mul,neg}`, `conv_n53_to_i53`, `conv_i53_to_n53`); and again on the committed tree (after the last edit of the harness file): 19 of 19. Each spec is Lean's meaning; the `in_range` family assumes only the type's bound, `any_input` covers every `u64`/`i64` (the runtime saturates past the bound). Division and remainder (`Nat`/`Int` `/` and `%`, Euclidean; 10 harnesses in `open.txt`) have **no verdict**: a 30-minute budget ended with none finished (`run.sh` exits 0 then, by design: a timeout is reported, not a failure, and the summary says "not finished in the budget"), and the log shows only `any_input::int53_mod` ever started. Earlier single-harness attempts did not finish either: CaDiCaL (Kani's default) over 25 minutes on `any_input::int53_mod`; kissat about 15 minutes and Z3 4.13.3 about 17 minutes on `in_range::nat53_div`; a forward form (`a = b·q + r` on the implementation's outputs) over 25 minutes. The cause is the arithmetic: a symbolic division checked against a multiplier-based witness, at 53–128 bits, is beyond bit-blasting in CI time. Route options are in `tests/kani/README.md` ("Open"); the choice is open. Mutation check: a one-line bug (`add_i53` off by one; `mul_n53` without saturation) on a copy of `rt.rs` gives `VERIFICATION:- FAILED` on `any_input::int53_add` and `in_range::nat53_mul`, so the passing results are not vacuous. **No arithmetic bug found** in the islands. Notes for the next person: `cargo kani --harness X` is a substring filter (use `--exact`: `nat53_div` also matches `nat53_divmod_identity`); `rust:slim-trixie` has no `curl`, which `cargo kani setup` needs; a `CARGO_HOME` moved away from the image's breaks rustup's lookup, so `cargo install --root` keeps the image's cargo. Not run: the `kani` job on GitHub (ubuntu-24.04, x86_64); actionlint 1.7.7 adds no findings for `slow.yml`; `tests/workflows/check_release_gates.py` passes.
- **0.7.3, the first release by `bin/patch-release` (2026-12-12): three stops, nothing published early.** (1) preflight's Maven check read an empty version: `mvn -v` starts with an ANSI bold code even when piped (reproduced on Ubuntu 24.04); it now runs `mvn -B -v` and matches the version anywhere. (2) The `watch` step stopped on HTTP 403: `gh run watch` polls every 3 s by default and spent the 5,000-an-hour API quota shared with other tools; it now polls once a minute. (3) On a rerun of the failed jobs, the `generated` job passed where it had failed with `leanto batch Fixtures: error: missing key: 'version'` (the string is in no leanto source); then preflight's `mvn package` hung 5 minutes on a Maven Central plugin download and failed, and passed on a rerun. The Maven build now has a 60 s request timeout and three tries. **Open, not understood:** the `generated` failure. The same tree generated fine locally and on the rerun; the job restores main's Lake cache (`.lake/build`, `dev/.lake`), and a guess is that concurrent Lake processes (`leanto batch` beside the vectors' `lake env lean --run`) read a package manifest mid-rewrite. Not reproduced. `verify` then failed only on `--strict` counting the PyPI and RubyGems skips (both registries are off): every install printed 0.7.3, and the step now runs without `--strict`.
- **The cause of the missing trees: on macOS, the build lane ran twice (2026-12-12).** `bin/test` took `build` out of the parallel lane list with `sed 's/\bbuild\b//'`, and macOS's sed has no `\b`: the word stayed, so after the build lane's own run a second build ran beside the other lanes and regenerated `$S/gen` under them. Every local run on a Mac since parallel lanes did this (the summary lists `build` twice); CI's GNU sed removed it. It explains the java lane's `gen/javatv` failures below, and 0.7.3's stamp run failed the same way in the rs lane (`gen/plainrs/Cargo.toml: No such file or directory`, the tree read right after need_dir passed). `bin/test` now filters the words in shell (`without_build`). The java lane's own generation of `Fixtures.JavaTypeVars` (below) stays: harmless, and one fewer tree shared across lanes.
- **The java lane's missing `gen/javatv`, again (2026-12-12): the java lane now generates its own input.** A search of every lane, helper and generator found no writer or remover of `$S/gen` after the build lane, and `run.sh build` is synchronous, so no lane starts before it ends: the cause is not in the test code, as far as the search goes. The likeliest explanation, not proven: the scratch directory is a bind mount into several containers, and on macOS Docker Desktop's file sharing (the scratch sits under `/var/folders`, a symlink) a second container can see a directory the first one created late: `need_dir` (a stat) passes and the `find` fails. That fits the timing, the failure at 0 s seen before (2026-12-10 above), and never reproducing on Linux. `tests/lanes/java.sh` now generates `Fixtures.JavaTypeVars` in its own container and reads it there, so the java lane no longer reads another container's output for it. The other lanes still read the build lane's trees across containers; a missing one fails by `need_dir`, naming its producer. If the failure returns with the java lane's own tree, the cause is outside the test code (for example, something removing the scratch directory).
- **A regeneration took every vector away first (2026-12-12).** `gen_run` deleted `tests/vectors/*.json` before rewriting them, so during a regeneration (minutes after a version bump) a lane reading one (the rs lane reads `semver.json`) could find it missing. The vectors are now written one at a time, each renamed over the old file, and a vector whose `.lean` is gone is removed last. `tests/genrun/run.sh` ("vectorfresh") fails on the old `gen.sh` and passes on the new one.
- **Untracked files and the stamp (2026-12-12).** `bin/stamp clean` refused any untracked file, so a notes file at the top of a checkout blocked `bin/test --stamp`. A lane can only read what git tracks (`tests/links/check.py` and `bin/bump-version` read `git ls-files`; the crate-name check globs only `tests/rs`), and the lakefiles name only tracked roots. So an untracked file at a top-level name git does not track cannot change a lane's result, and one inside a tracked directory can. `clean` now allows the first and refuses the second (`tests/stamp/run.sh`). Ignored files are still not checked, as before: the generated trees are regenerated, and `sync_tree` removes what they no longer hold.
- **The release created the GitHub release before its registry checks (2026-12-12).** `publish` ran first, and the npm, PyPI, RubyGems and crates.io checks came after it, so 0.7.0's crate, refused by crates.io, left a release with the registries empty. The crates job's own dry-run also needed the release's `SHA256SUMS`, which only existed after `publish`. The release now assembles the files and their sums first (`assemble`), checks them all (`preflight`, no upload), and only then releases the checked artifact (`publish`); the registry jobs follow, unchanged. `tests/workflows/check_release_gates.py` pins the order.
- **Why a release took 17 minutes on Linux x64 (2026-12-12).** Measured on the 0.7.2 run: the x64 job spent 6 minutes building the dev image, 2 on `bin/release`, and 6.5 on `bin/gen` for the release's generated-tree attachment; arm64 spent 4 on the image. The image never came from the cache (no layer `CACHED`): release.yml read and wrote the scope `dev-<runner>`, but a tag's run reads only its own and the default branch's caches, and nothing on main saved that scope, so each release's save was never read again. The same image build in slow.yml's nightly run on main takes 28 s (11 cached layers, default scope). release.yml now reads main's caches (x64: slow.yml's build job; arm64: a new `image-arm` job in slow.yml, nightly and with `what=release`) and saves none, and `bin/gen` runs in its own `generated` job beside the builds. Expected: about 4 minutes for the x64 job, the critical path set by `generated` (image, Lake from cache, `bin/gen`) at about 8. Not measured yet: the first release after this lands, and the arm cache needs one slow.yml run on main to exist.

- **Rust moved a parameter while a borrow of its field was still an argument (2026-12-12).** Reported from host code: `&i.others - leaving_of(i)` and `&i.cfg.min_hosts - warm_up_of(i)` failed with E0505, in 0.7.0 and 0.7.1 (the backend before the by-value default wrote `leaving_of(i.clone())`). `movable` (Leanto/Backend/Rust.lean) lets the last read of a variable move it when the earlier reads are clones that have finished or borrows under a `finPrims` primitive (a comparison, a size, arithmetic): `fin`, documented as "over before anything to its right runs". That holds for reads after the primitive, not for its own other operand: `Sub::sub(&i.others, leaving_of(i))` keeps the borrow alive until the call. Each read now records the `finPrims` around it (`finIn`), and a borrowed read counts as finished only if the move is outside its innermost one. The nested shape `&i.others - &i.others_on_demand - leaving_of(i)` still moves (the inner subtraction finishes its borrows first) and compiles. A comparison had the same fault (`i.others < leaving_of(i)`), not in the report. Fixtures/BorrowMove.lean, with a replay suite (Fixtures/Replay/BorrowMove.lean): the rs lane fails on the old backend with the reported E0505. Not changed: a call repeated in the Lean source (`warmUpOf i` twice in `wantWarm`) is called twice, as Lean's source says; the backend before 0.7 bound it once. The rule is coarser than Rust's: under the same primitive, a borrow an inner call has already finished still keeps the move a clone. Across every fixture and app (`bin/gen-diff`), that adds one clone: `set_go(List::replicate(&n, Nat::from(0)), n.clone())` in Fixtures/Perf.lean's `setLoop`, a `Nat`, outside the loop. Telling those apart would need every inner primitive's result to be owned, which is not checked.

- **JitPack's Maven changed under 0.7.0 (2026-12-12).** `bin/verify-release 0.7.0` failed at JitPack: "The plugin org.apache.maven.plugins:maven-compiler-plugin:3.13.0 requires Maven version 3.6.3". The pom and `jitpack.yml` were byte-identical to v0.6.0's, whose build had passed, so JitPack's default Maven went back below 3.6.3 (with `jdk: openjdk21`). JitPack builds from the files at the tag and caches a failure, so 0.7.0 cannot be repaired. `jitpack.yml` now installs Maven 3.9.9 with `sdk` in `before_install`; a commit pushed to a throwaway branch built there (`.jar` and `.pom` served, Maven 3.9.9 in its log) before 0.7.1 was tagged. Nothing checked JitPack before a tag: docs/releasing.md now asks for a commit build first.

- **0.7.0's crate was refused by crates.io for its category (2026-12-12).** The first real upload (release run 48921872041): the trusted-publishing token exchange worked, then `PUT /api/v1/crates/new` answered HTTP 400 "The following category slugs are not currently supported on crates.io: development-tools::code-generators". No offline check knew crates.io's categories: `cargo publish --dry-run` does not validate them, `bin/crates-upload --dry-run` did not, and the packaging test's stub answers every upload with empty `invalid_categories`. The GitHub release and npm had already published, and the `.crate` bytes are bound to the release's SHA256SUMS, so a rerun fails the same way: crates.io gets the crate at the next version. The category is now `development-tools`, and `--dry-run` checks against crates.io's 104 slugs (pinned from `GET /api/v1/category_slugs`); it refuses the released 0.7.0 `.crate` by name, where the 0.7.0 script passed it.

- **What `--require-spec` lets through: one proved spec, of any strength; the block's cap hid the weakest specs (2026-12-11).** Item 2 of the 0.7 audit triage, run on a scratch fixture. A function's status is the strongest of its result-position specs (`FnContract.status`), and `--require-spec` (`Contract.lacking`) passes it when that status is proved or proved under assumptions: as documented, so a function with five proved specs and one tested-only spec reads `proved` and passes. Two things the docs did not say: (1) the doc block shows five lines, strongest first, then `and 1 more (`leanto contract`)`, so the tested-only spec was exactly the line hidden; no snapshot had more than five lines. The line now counts the statuses it leaves out (Fixtures/ContractCap.lean, tests/contract/cap.sh; fails on the old renderer). (2) `∀ n, f n = f n` (proof `rfl`) is a result-position proved spec, so `f` passes the gate with a statement that constrains nothing; the gate checks how a spec is established, not its strength. The guide now says both. Not changed, left for a decision: a mode that requires every spec of a function to be proved (`--require-spec=all`), and any check that a proof depends on the function's definition.

- **`gen` overwrote files it had not written; a failed write left the tree half-updated (2026-12-11).** From a triage of the 0.7 audit, run on real output in a scratch directory. `writeOut` (Leanto/Cli.lean) wrote any path that was missing or a regular file, without asking whether `.leanto-files` listed it, so a user's own file at a generated path (a first `gen --to py` into a package with its own `__init__.py`, `ruff.toml` or `py.typed`; a host file named like a new module) was replaced with exit 0, against its doc comment and docs/guide.md ("leaves files it did not write alone"). It also removed stale files before checking the targets, so a target that was a directory threw after the removal: the tree lost the stale file, had none of the new ones and kept the old manifest (the next run repaired it). Every target is now checked first; a file not in the manifest that differs from what would be written stops the run, naming each one, and nothing changes. A byte-identical file is accepted, and the manifest has existed since v0.1.0, so a tree an earlier release wrote regenerates as before. tests/genout/run.sh: three of its five cases fail on the old code, the two by-design cases (an edit to a listed file is overwritten; a stale listed file is removed) pass on both. Behaving as documented and left alone: editing a generated file and regenerating loses the edit. Not changed: a write that fails for an I/O reason (disk full) still leaves the tree part-written until the next run; files are not written through a temporary file and a rename.

- **The examples, lib and classes tests' expected values now come from Lean (2026-12-11).** About 330 expected values of translated functions were typed by hand, nearly all in three test files ported to six languages (examples: Examples/Cart.lean and Fixtures/Spike.lean; lib: Fixtures/Lib.lean with Spike's `pairProducts`/`lastOr`; classes: Fixtures/Classes.lean), against "Never hand-write an expected value" (the TS examples file still said its values were hand-written until conformance vectors replaced them). Each distinct call is now a `case%` in a replayed suite: `Fixtures/Replay/Cart.lean` (9), `Spike.lean` (22), `Lib.lean` (17), `Classes.lean` (14, with an `Enc Ordering`), `Updates.lean` (7, the loops the TS and Rust timing tests ran) and `Aliasing.lean` (2, `holdRun`/`holdStep`). Lean agreed with every hand-typed value it replaced. The lane `ir` reads every replayed case through the Core IR evaluator and fails on any it cannot read, which shaped the cases: polymorphic functions are called through monomorphic helpers in the suite (`firstOrStr`, `swapNat`, `countEqStr`), `safeHead`'s proof is built in a helper (`safeHeadOr`), and tests/ir/Eval.lean now also finds names in the suite's own module, reads a union constructor with fields (`.circle 2`) and a structure-typed constant (`PosNat.one`), and mirrors four more `Enc` instances (`Pair`, `Order`, `Hold`, `Ordering`). Sizes are 1,000, not the tests' 10^6 and 50,000: interpreted, `sumAcc` on 10^6 elements took over 120 s and `insertAll 50000` was killed (exit 137), where the whole lane took 8 s. The scale stays in host tests that check no value: `sumAcc`/`lastOr` on a host-built 10^6-element list in each language's examples test (stack depth), and the TS and Rust timing bounds at 50,000. The lib tests are deleted; the examples tests keep only that and Python's and Ruby's `Tier` constructors; the classes tests keep only a `BEq` dictionary that host code builds for `countEq`. tests/host's Shop values (849, 722) are `#guard`ed in tests/host/Shop/Cart.lean, so `lake build` checks them. Left as is: tests/py/semantics_test.py's tree summary (50,000, 50,000) on a tree host code builds 50,000 levels deep (the count is the number of nodes it built). Running `bin/test` from a linked worktree: the build lane's link check (`ls-files`) and the runtimes lane fail with exit 128, as the worktree's metadata directory is outside what the dev container mounts.

- **An independent review of 0.7's features: eight ways a guarantee was overstated (2026-12-11).** Five reviewers, each given the code and a question but not the author's conclusions (contracts; explore records; API JSON; release and packaging; recorders, vectors and the cost lint). Fixed, each with a test shown to fail on the old code: (1) Contract position: `let p := (f n = m); p → Q`, `(fun q => q → Q) (f n = m)`, `if f n = 0 then …` and `OutImplies (f n = m) Q` with the helper outside `--proofs` all printed `f` as constrained ("proved"); `ite` leaked twice, through its condition and through its `Decidable` instance argument, which is why instance arguments count as hypotheses too (Fixtures/ContractPositions.lean, tests/contract/positions.sh; the old scanner printed "proved" for all four). (2) Kits: `f.le NetKit.strict`, `NetKit.quiet f`, a `let`-bound bound and `f.le spec = false` were all listed as excluding only `misdelivery`; the old code checked only names under `K.Faults`, while its docs said the namespace `K`. (3) A coarse `Hashable` (`hash s.id`) made a fingerprinted run report "holds, every reachable state" where `--exact` finds the violation (Fixtures/ContractExploreGuard.lean `coarse`); `--record` now always runs exact. (4) `--top 0` recorded "explored … every reachable state" for a step never taken, and `--check` passed it. (5) The contract-time freshness check hashed sources but not the build, and the build check was per file; Lake's trace records imports only as an aggregate hash, so leanto asks Lake (`lake build --no-build` exits 3 when a module or an import needs rebuilding; measured: 0 after `touch`, 3 after a one-line edit). That also needs the search path in `explore --check` and `gen --check`, which had none (`findOLean` failed: every record read "not built"). (6) All six recorders wrote the response before calling `resume`, so a throwing `resume` left a trace replay accepted (exit 0); the TS and Ruby tests fail on the old runtimes. (7) Ruby's recorder held the host's strings (`buf << "XYZ"` rewrote the recorded input). (8) Lean's `Except` decoders (canonical and API) accepted both keys, against docs/design.md §3.5 and all six languages; no vector had covered it. Also fixed: `integerOf` computed `10^e` (`0e-30000000000` panicked with `Nat.pow exponent is too big`; a nonzero mantissa with at most `e` digits is not a multiple of `10^e`); TS and Java sent `HashSet String` to the canonical codec (an exclusion from before `.map k .unit` existed); Java's tree-order path was `$[1].levels`. Reviewed and found sound: the crates upload (bytes, success decision, gating, token scope), proof-status checks (`sorry` and axioms are transitive), the cost lint (read-only). Left as documented limits (docs/limitations.md): API error wording for pairs, maps, sets, byte offsets, truncation and malformed JSON; API nesting limits (TS throws `RangeError` at about 2,500 levels); `HashMap String Unit` vs `HashSet String`; narrow `leanto vectors` draws; `tested only` meaning only the attribute; Javadoc escaping; a late `publish` failure leaving crates.io without the version.

- **The 0.7 follow-ups: five contract gaps, two wordings every runtime had wrong, and the crates upload (2026-12-11).** Each fixed with a test shown to fail on the old code. (1) Kits: `Under K.Faults.none p`, a kit-specific helper given its bound as an argument, left `Faults.none` in the conclusion position, so the kit was listed with `Faults.spec`'s exclusions (the old code printed `viaArgNone` with "excludes misdelivery"); the kit scan now inlines helpers as `Leanto.Contract.scan` does. (2) A refined parameter type past 120 columns: `ppExpr` wrapped it and the continuation lines lost their comment marker (three bare lines in Rust for `wide`); `blocks.sh` now fails on any block line without its marker. (3) `explore --check <dir>` skipped every file that did not decode, so a record cut short passed; now only JSON without `"kind": "leanto-explore-record"` is skipped, and records are written by rename. (4) `gen --check` skipped files with no fresh block, so a block left in a file that no longer gets one, or in a file no longer written (`.leanto-files`), was never compared. (5) Unit in API JSON: all six runtimes said `expected null (Unit)` and `expected null or {"some": ...}`, where Lean's decoders (canonical and API) say `expected null` and `expected an object {"some": ...}`; no vector covered a rejected `Unit` or boxed option, so the canonical text was wrong since the codecs were written. In API mode the `Unit` codec was the canonical one, so a number there was named in host style; TS, Go, Java and Rust now have an API `Unit` codec (`apiWrap(unit, "null")`). Pinned by eight new ApiCodecs vectors, two of them strings, which reach the canonical decoders through the API ones. (6) Java's `apiNumberText` parsed and printed the exponent as a `BigInteger`: 0.5 s at 200k digits, 11 s at 1M (quadratic); exponents over 18 digits are now done on the text (a differential run against the old code: 0 differences in 300,000 inputs; 1M digits under 10 ms). Ruby, the other language the earlier audit named, measured linear here (0.1 s for 1M digits through `api_parse_json` and `describe`; Ruby 3.x's bignum conversion), so it was not changed. (7) `bin/crates-upload` reported a 200 with `errors` as published and died on a rerun's "already exists" (a dropped connection raised a traceback); it now decides by the version's checksum on crates.io. (8) The explorer's fingerprint set stored fingerprint 0 as 1 (0 marks an empty slot), so a bare `Nat` model's states 0 and 1 were one: `Fixtures/ExploreFingerprint.lean` (0 → 1 → 2 → 3, invariant "never 2") was reported `OK … 1 states, all reachable states explored`, as state 1 was never expanded. Fingerprint 0 is now a flag beside the table; the model fails after 2 steps with fingerprints and with `--exact` (tests/explore/run.sh). This closes the open item in the entry below and in the M2 entry. Not covered by a test: a million-digit timing (too slow for Lean's vector generation in every lane); the Java path is checked by the differential run only.

- **Contracts before 0.7: three ways a contract said more than the proofs, and two tests that could not fail (2026-12-11).** A review of M0–M3 by reading, then a fixture for each. (1) Kits: any constant of a kit's namespace counted as using it, but the exclusions shown are always `Faults.spec`'s, so `f.le Faults.none`, `f.le { spec with loss := false }` or an extra `f.loss = false` were listed as excluding only `misdelivery` while the proof assumed more; now only `K.Faults`, `K.Faults.spec` and `K.Faults.le` give a resolved kit (Fixtures/ContractKits.lean `strict*`). The first cut also flagged Raft's own kit: `EnvReachable f` is an inductive predicate whose constructors *read* `f.loss` etc. to define the environment, so uses inside constructors are not a bound; the limit is a bound written as an inductive predicate, which is missed. (2) Position was syntactic: a helper's body was scanned apart from its arguments, so `Implies (f n = m) Q` and `¬ (f n = m ∧ …)` gave `f` a result where `f n = m → Q` gives "assumes"; helpers are now read beta-reduced with their arguments (budget 20000 expansions per statement, then the old reading) and `Not`'s argument is a hypothesis (Fixtures/Contract.lean `viaImplies`, `viaNot`). Note the split itself is about where `f` is written, not what the spec implies. (3) `explore --record` explored the imported `.olean` but hashed the sources on disk: edit, skip `lake build`, record, and the record read as current. It now compares each source with the hash Lake's `.trace` recorded for the build (`Hash.ofText`, reimplemented as `mixHash 1723 (hash s.crlfToLf)`; the trace's `inputs` hold `[path, hash]` with the path as Lake saw it) and refuses on a mismatch or an unreadable trace. Tests: `records.sh`'s `contract --check` and `gen --check` stale cases failed for other reasons (a JSON that differs once the record is dropped; an `--out` never created), so they passed with the staleness check removed. Shown by mutation: with `staleRecords` returning false, and separately with the build check returning `none`, the old script passes and the new one fails. Not changed, documented: a record is unsigned, and editing its verdicts is not detected. Also found: 45ac60ce (M3 docs) had emptied this file and grown proposals/rpc-interface.md to 26 MB, by a replace whose search text was empty (the new paragraph between every character); both restored, but the M3 entry that commit meant to add here is lost. Open, for the release: the explorer's fingerprint-0 merge (the entry below) can make a held property cover one state fewer than it says, and contracts now print "explored within bounds" from those runs.

- **Explored models in the contract: a record counts only for the source it ran against (2026-12-11).** `leanto explore --record` writes the verdict, states and completeness of every property with leanto's version and an FNV-1a hash of each project source file the model's module imports (transitively; files under the project root, not Lean/Std/Init/Lake/Leanto); `contract --records` lists only a current record's *held* invariant and transition properties. Built on Examples.Explore.Paxos (`--nodes 2 --proposers 1`: 118 states, every reachable state; `Node.init` and `step` are "explored within bounds", `nextSeed` is `none`) and Fixtures.ContractExplore (a violated invariant, an unrecorded model and a stale copy of the source list nothing). Two things to know. (1) The attach rule is every mention in the model's declaration through its own module's definitions, not only the `step` field: `spec stepFn` is a helper whose step arrives as an argument, so the field cannot be isolated. A `partial` helper is an opaque constant and is not seen, so a model that reaches `f` only through one attaches nothing (the safe direction). (2) Bug found in the explorer, not fixed (outside this change): the 64-bit fingerprint set stores `fp = 0` as 1 (`FpSet.insert`), so two states with fingerprints 0 and 1 are one. A state type whose `Hashable` is the identity, such as a bare `Nat`, merges 0 and 1: `Spec Nat Unit` with `init := [0]`, `step s _ := s + 1` reports "1 states, depth 0" without `--exact` and 4 states with it. States of a structure (mixed hashes) are not affected in practice (about 2/2^64 per pair); the fixture uses a structure for that reason. Repro: `lake exe leanto explore Fixtures.ContractExplore counter` with `Count` replaced by `Nat`.

- **The java lane's missing `gen/javatv` is back, and it is not `gen_run` (2026-12-10).** On one machine (macOS, Docker Desktop, scratch under `/var/folders`) three `bin/test --stamp` runs in a row failed the java lane at 0 s with `find: …/gen/javatv: No such file or directory`, while `bin/test --update`, a plain `bin/test` and `bin/test --lang java` on the same commits passed. `gen_run` verified the tree in each failing run (its output check is now loud and the genrun self-test passed), and in the java lane `need_dir "$S/gen/javatv"` passed two lines before the `find` that failed, so the tree existed and then could not be read. A plain run with an `ls "$S/gen"` at the end of the build lane and at the start of the java lane listed `javatv` both times and passed, which suggests the failure depends on timing. No lane script removes `$S/gen` or a relative `gen` from inside `$S` (checked: every `rm -rf` under tests/, apps/, bin/). Not explained. A guess: the bind mount of the host scratch into a second container shortly after the first wrote it. Worth trying: the scratch on a Docker volume instead of a host bind mount, or a retry of the first `find`. Update 2026-12-11: on the same machine, 3 of 5 `bin/test --stamp` runs failed this way (java each time; once also rs, with `gen/plainposrs` missing at `cd`), so it is not java-specific: any tree the build lane wrote can be unreadable from the lane container. The same tree passed under `bin/test --stamp -j 3` (215 s instead of 155 s), consistent with the timing guess, not a proof of it.

- **A block-list cannot say an instance is the default one (2026-12-10).** The custom-instance fix (99500775) recognised a custom instance by its marks: a user constant, `BEq.mk`, `Max.mk`. An instance built only from library constants has none: `@beqOfOrd String (Ord.on inferInstance lower)` and `@maxOfLe Nat ⟨fun x y => y ≤ x⟩ _` passed in three places (the list primitives, `builtinMinMax?`, and a `BEq`-dictionary shortcut in `tryLowerPureApp`, which also rebuilt such a dictionary as `fun a b => a == b`), and builtin map keys had the same check in `nonValueBEq?`. The test is now positive: definitional equality, at reducible-and-instances transparency, with what `synthInstance` gives, and no non-library constant on either side. Being wrong in that direction only loses a primitive. Two side findings: `String.toLower` has no primitive (as a function value it lowers into `String.Pos.set`, `@[extern]`, and is refused), and Lean eta-reduces `fun s => s.toLower` to it.

- **crates.io must get the packed `.crate` bytes, not a re-packaging; the
  Rust package form needs 0.7.0 (2026-12-10).** The release `crates` job
  unpacked the release `.crate` and ran `cargo publish` on the folder.
  Measured in the dev image: unpacking `leanto-runtime-0.6.0.crate`
  (sha256 `b882f278...`) and running `cargo package` on it again gave
  sha256 `7f13644f...` - `.cargo_vcs_info.json` was dropped and
  `Cargo.toml.orig` was replaced by the normalized `Cargo.toml` (comments
  and layout lost). crates.io would have held bytes `dist/SHA256SUMS`
  does not name, failing `bin/verify-release --strict` after an
  irreversible upload. `bin/crates-upload` (stdlib Python) now PUTs the
  packed bytes themselves to `PUT /api/v1/crates/new` (u32-LE JSON
  metadata length + metadata - the fields cargo's client sends, read
  from the `.crate`'s normalized `Cargo.toml` plus the readme contents -
  + u32-LE crate length + the `.crate`), refusing any sha256 that
  differs from the released `SHA256SUMS` line before any request;
  `--dry-run` validates the body with no network. Tested offline against
  a stub server in lane `rs` (framing, exact bytes, metadata vs
  `cargo metadata`); no real upload was attempted. Separately, the tag
  `v0.6.0` predates the `leanto-rt` -> `leanto-runtime` rename: its
  `runtime/rs/Cargo.toml` still names `leanto-rt` (lib `leanto_rt`), so
  Rust generated in 0.6.0 with `--runtime package` (naming
  `leanto-runtime` at that tag) cannot resolve. README and docs/guide.md
  now say so plainly: the form needs a release containing the rename,
  from 0.7.0 on; no version was bumped here.
- **Audit small follow-ups: dead checks and honest exits (2026-12-10).** `tests/conformance/run.sh` grepped for `need Leanto.EncodeJson` where `Cli.lean` says `needs …`, so the timeout-blame check could never fail (verified on a scratch err file: old grep misses, fixed grep fires); its bounds check grepped the whole vectors file, so an `idNat` edge masked a broken `genUIntN` — it now asserts each identity function's own edges. `sync_tree` was called as `sync_tree … || failed=true`, which suppresses `set -e` inside it, so a half-failed `cp` was ignored; every step now checks its own status (`tests/genrun/run.sh` pins it). `bin/verify-release` hashed PyPI's files then let pip re-fetch them unchecked; it now installs the checked files themselves (under their real names, which pip parses for wheels). `describeExit` called any code above 128 a signal death, but Lean's `wait` returns a bare `UInt32` — verified `exit 200` → 200 and `kill -9 $$` → 137, indistinguishable from `exit 137` — so it now reports a plain exit, naming a killing only where the timeout path itself killed. The hard corpus never built its refused modules: each of the five now records `refusedReasons` in `programs.json`, `bin/corpus` builds it, requires failure, and checks every reason (`corpus/refused-check.py`); all five still refuse as recorded, none now translates. Two Consent specs shared the label `(o)`; relabelled uniquely in file order (`(n)`, `(o, workflow)`, `(p)`) with all cross-references updated, statements unchanged.

- **Two old audit bugs: list primitives ignored custom instances, and `Float.round` double-rounded just below a half (2026-12-10).** `List.contains`/`List.elem`/`Array.contains` on a builtin element type lowered to the `list_contains`/`list_elem` primitives, which compare structurally in every backend and in the IR evaluator, dropping the `BEq` argument; a case-insensitive `BEq String` (or parity `BEq Nat`) therefore answered as structural equality (`Fixtures/CustomList`). `List.max?`/`min?`/`erase` already used their instance, and `Max.max` on `Nat` already refused a user-module instance, but an anonymous `Max.mk …` was still read as `nat_max`. The typed primitives are now taken only when the instance argument is a plain builtin (`builtinInst?` in `Leanto/Lower/Basic.lean`: no free variable, no user-module constant, no anonymous constructor); otherwise the generic definition is lowered and calls the dictionary, which is also what a polymorphic `[BEq α]` parameter needs. `floor(x + 0.5)` in the TypeScript, Python, Go and Java runtimes rounded `0.49999999999999994` to `1` (`x + 0.5` is exactly `1` there); they now compare the exact fractional part `|x| - floor(|x|)` with `0.5` (Sterbenz-exact below `2^52`), matching C's `round`. Ruby (`Float#round`) and Rust (`f64::round`) were already correct, and `Leanto/IR/EvalPrim.lean` already delegates to Lean's `Float.round`, so neither needed a change; `Fixtures/Replay/FloatRound` pins the boundary in all six languages and through the IR evaluator. Not fixed, same pattern, outside the audit's list scope: `Std.TreeMap`/`TreeSet` operations drop their `Ord` comparator and order by the builtin key kind, so a custom `Ord` for a builtin key type would be ignored there too.

- **API JSON numbers: Lean's text on every API error path, not only the object codec (2026-12-11).** Follow-up to 232010efd/733c19427, each point verified first: TypeScript's canonical `describe` no longer recognises an `ApiNumber`, so a number inside an API structure read `expected …, got an object`; TS printed `12345678901234568000000` for `12345678901234567890123` and Python `1.2345678901234568e+22` (both parsed the literal to a double / through a float), Ruby printed `0` for `0e-11` (Lean: `0.e-1`, from `JsonNumber.toString` on `⟨0, 11⟩`); Rust capped a long exponent at `2^100` and printed the cap (`1e-999…` with 5000 nines); Python raised a raw `ValueError` from `int()` on that exponent (the 4300-digit limit), not a `DecodeError`. Fixes, all in the API-only runtime sections so every canonical prefix is unchanged (`bin/gen-diff main` touches only the six `apigen` trees): TS `parseApiJson` keeps a literal whenever Lean's text differs from its double's, and generated API codecs use `apiDecodeObject`/`apiDecodeEnum`/`apiDecodeTag` and `api*Codec` wrappers that refuse a number in Lean's words; Python `api_parse_json` reads integers as `_ApiInt` (text-carrying) and `_describe` is rebound in the API section, as Ruby already did (Ruby now also names an `Integer` exactly, and a whole zero whose Lean text is not `0` stays an `ApiFloat`); Go/Java/Rust gain `Api*` wrappers the generators emit in API mode, Rust's exponent is adjusted as a decimal string (Go's `addSmall` port) instead of capped. Python's `_api_number_text` likewise never `int()`s a long exponent. New vectors in `tests/vectors/ApiCodecs.lean` (big integer and `0e-11` in the object codec, a structure, its string/Nat/enum/tag/list/pair fields, and a 5000-digit exponent) fail before and pass after in all six; Go/Java/Rust test harnesses gained the missing `mixed` decode case the new vectors exposed. Residual: a number a host hands a decoder already parsed (a plain `int`/`float` in Python, a `Float` in Ruby) keeps the canonical JS naming — only literals read by `api_parse_json` (the `ApiCodec.decode(text)` path) are exact; TypeScript converts host numbers through `String(v)` as the object codec already did. Two backend files gained the `include_str` rebuild comment Java's already had: lake does not track it, and a stale embedded runtime silently shipped the old Python `int()` conversion.

- **Cost lint: the sweep found only deliberate quadratics (2026-12-10).** `leanto gen` now warns on Lean source that is itself superlinear (`Leanto/CostLint.lean`, costs.md "Cost lint"): append-at-end in a loop/fold/recursion, a varying list index, a per-iteration rescan, a copying array update after `Leanto/Own.lean`, and constant-shrink double recursion. It runs on the lowered IR and again on the post-Own IR for the copy pattern (Rust exempt), never mutates the IR, warns by default, `--cost-lint=error` fails before writing, and `@[leanto_cost_lint "<reason>"]` opts a declaration out with a required reason. Sweeping this repo (`gen --to ts` over `Fixtures`, every `Examples.*`, `Billing`, `Refund`, `Examples.Consent` and the standalone fixture modules) gave 34 hits in Fixtures+Examples and 2 in billing: every one deliberate (the aliasing/shared/benchmark/fuzz fixtures, replayed at small `n`) or bounded (`Examples.Money` digits, `Billing.groupDigits`, `Billing.Account.renew`'s fuel, `Raft.mergeEntries` truncation), now each carrying its reason at the declaration; Apps and the remaining modules are clean. Precision mattered more than recall: a string only appended to is linear (builder/rope) and does not warn, map `alter`/`modify` warns only when its function updates an array value, and the first rounds' false positives (interpolated small strings in `StrPos`, let-bound locals mistaken for captured variables) are gone. Design note: proposals/cost-lint.md (removed 2026-12-18; in git history).

- **The hard corpus could not run, and its numbers were stale (2026-12-10).** `bin/corpus --set hard` died in its build step: `lake build CorpusHard` fails on the five intentionally refused modules, so nothing was measured and `corpus/hard/REPORT.md` kept Ruby at 155 with 28 harness failures after the harness was fixed. The build step now builds the manifest's non-refused modules one by one (a real failure still stops the run) and drops stale refused oleans. Full rerun: lowered 201/221, Ruby 183/221. Corpus vector JSON is computed at run time and not committed, like `tests/vectors/*.json`; slow.yml runs the hard corpus weekly. The markdown link checker ignored `#fragments`; it now applies GitHub's slug rules. `bin/verify-release` skipped a missing PyPI version even with trusted publishing enabled and never compared PyPI files with SHA256SUMS; both fixed, tested against a local index.

- **API JSON error text for numbers, and a canonical TypeScript leak (2026-12-10).** Error messages that name a number now use Lean's text in all six languages (`1e-400` is `0.0000000001e-390`; TypeScript had printed hundreds of zeros, Ruby dropped the sign of `-0.5`, Java refused `0e-3000000000`). The `4.5` vector passed on the old code, so it was replaced by vectors that fail before the fix. Commit 733c19427 had added 24 lines to every canonical TypeScript runtime; they moved to the API-only section and the canonical prefix is byte-identical again. Ruby's installed json is 2.9.1, where `allow_duplicate_key: true` is accepted silently and duplicates already keep the last value, so the 2.13 warning and 3.0 refusal were not reproduced. Limitation: Lean's number text is applied on the API object-codec path; a number reaching a canonical codec's error inside an API structure in Go, Java, Rust, TypeScript or Python may still print host-style text.

- **Consent: the verdict must answer this link; expiry while waiting is the host's (2026-12-10).** `signedLinkNeedsVerdict` is proved in its sharp form: a non-low execute follows only a `linkVerdict true` answering this request's own `verifyLink` (same id and digest). A vector pins execution to full action equality (amount 1000 to 999, digest kept: refused). `actionDone true` while executing is a proved spec. `bindingToDigest` is now `bindingToAction`. No tick expiry while verifying or executing: expiring mid-execution would misreport a possibly completed action, so the host driver owns liveness. The unreachable `.verifying _, _` arm stays for totality on corrupt persisted states.

- **Recorder checks compared re-encodings, which hid byte differences (2026-12-10).** The TypeScript, Ruby and Python refund checks compared recorder text with `JSON.stringify`/`JSON.generate`/`json.dumps` of the parsed Lean trace; mutating `pay_1` to `pay_\u0031` (and adding a space) still passed. They compare with Lean's raw line byte for byte now, as Go, Java and Rust did. `Fixtures/Recorder.lean` (escapes including non-BMP, Int and Float, Option and Unit responses) replays through all six generated recorders byte-for-byte; no recorder bug was found.

- **`leanto vectors` never drew integer edges, and a dying Lean program was blamed on codecs (2026-12-10).** `genNat`/`genInt`/`genUInt*` drew small or uniform values, so 2^53+-1 and 2^64-1 essentially never occurred, unlike `genIntN`. A bounds bucket now covers Nat (including 2^64), Int (negated) and UIntN; `dist` is 2, so committed vector files and replay tests were regenerated. When the program died or hung on a huge draw (`sumTo` building `List.range n`) the CLI reported a missing `Leanto.EncodeJson`; vectors and eval now run under `--timeout` (default 120 s) and report the real exit or signal with the function and draw index. The replay test is written to `--out`, not the `--ts` tree.

- **The checking tools failed on work they did not do (2026-12-10).** The `ir` lane counted refused and unread cases as passes (lowering `Nat.min` to `.uint 8 "zzz"` gave 273 refused and exit 0) and `list_contains` answered `false` for elements with no key. Refused, unread and unevaluated primitives now exit 1 (the clean run has none); the 18 deep and recursive cases run under `bin/test --full` and the nightly instead of redesigning the evaluator's list environment. `corpus/eval.mjs` counted error and no-Lean-results rows as passes; they are bad now. The primitive reader missed constructors two on a line or with arguments and counted literal-only printer arms as printed; it cross-checks Lean's `Prim.all` names and requires a general arm (exempt: `n53_lit`, `i53_lit`, `consume_arg`).

- **The Java lane's `gen/javatv` flake: `gen_run` trusted exit codes (2026-12-10).** `gen_run` believed the exit codes `leanto batch` printed and never checked a job wrote its output tree, and relied on pipefail for xargs' status, so a job could report 0 without producing output and surface later in the java lane. The original trigger was not reproduced; under a 2 GB memory cap real batches abort inside Lean and were already loud, consistent with memory pressure from concurrent 1.6 GB batches on a 2-core, 4 GB machine (a guess). `gen_run` now verifies outputs and names the failed job, and lanes that read build-lane trees name the producer of a missing input (`tests/genrun/run.sh`). A separate bug it found: the reflink path of `bin/gen-diff` failed in a fresh worktree (fixed).

- **`leanto vectors` restates an invariant's check as `decide (prop)` (2026-12-10).** The lowering's `T.<field>_ok` exists only in leanto's own process, not in the compiled host module, so the vector program cannot call it. It states each invariant as `decide` of the proposition's text (`Invariant.prop`) and draws a value by rejection, up to 100 tries. The lowering has already decided that proposition, so a case where the text elaborates differently from the original would show up as a compile error or a different decision. No fixture does this. The TypeScript replay is the cross-check.

- **A Float NaN's bits in vectors: no platform difference found, x86 untested (2026-12-10).** The question was whether Lean's hardware NaN bits (aarch64 default NaN is positive, x86 negative) would reach a committed `.jsonl` and fail replay elsewhere. On aarch64, `(0.0/0.0).toBits`, `(-(0.0/0.0)).toBits` and `(Float.ofBits 0xfff8000000000000).toBits` all print 9221120237041090560, which is `0x7ff8000000000000`, so `toBits` returns the canonical NaN here even for a negated NaN. The x86 case was not run; the CI run of the vectors check on an x86 runner will show it.

- **A helper that fails to lower never reaches a backend (2026-12-10).** `lowerAll` collects each function's error and still returns the caller with a call to the missing helper, but `Cli.lowerModule` returns `none` if any error exists, and `gen`, `dump-ir` and `vectors` return 1 before anything is emitted (`Cli.lean:123, 126, 211, 593`). Checked with a `for` over a `Std.HashMap` in a helper and a caller of it, in the same module, across modules, an untagged helper and a private helper: error text on stderr, exit 1, no files. The two test checkers that call `lowerAll` directly (`tests/ir/Corpus.lean`, `tests/ir/Eval.lean`) guard on errors the same way. Pruning callers of a failed helper inside `lowerAll` would protect a future direct caller; nothing needs it today.

- **The primitive-symbol check found two `toFloat` bugs (2026-12-10).**
  `tests/prims/check.py` found the Ruby and Python runtimes defined
  `float_from_u8`..`u64` while the lowering emits
  `float_from_uint8`..`uint64`, so `UInt8`/`16`/`32`/`64`/`USize.toFloat`
  raised `NoMethodError` (Ruby) and `AttributeError` (Python); no fixture
  used it. Fixed by renaming. The new `Fixtures/UIntFloat.lean` found a
  second bug: Java's `Rt.floatFromUint64` took a `BigInteger` while
  generated Java passes a `long`, so `UInt64.toFloat` did not compile;
  fixed in the runtime.
- **Refund checked in all six languages; recorders everywhere
  (2026-12-10).** Workflows were checked in all six languages: generate,
  compile and replay Lean's 51 vectors in all. Java's name clash
  (2026-12-04) was already fixed 2026-12-06. The Rust `single_match`
  shape was not reproduced on Refund (`clippy -D warnings` clean), but
  the original shape was not tried. Java, Go and Rust now have
  byte-exact conformance checks (`apps/refund/check/*`). Until
  2026-12-10 only TypeScript generated a recorder; now all six do
  (proposals/recorders.md).
- **The typed `Prim`: sub-inductives, dead Rust entries, missing cost
  rows (2026-12-10).** In `Leanto/IR/Prim.lean`: Lean caps an inductive
  at 244 constructors, so `float_*` and `tmap_*` are the sub-inductives
  `FloatPrim` and `TmapPrim`; the `uint`/`sint` families carry their
  width. The Rust `finPrims` list had bare `"eq"`, `"lt"`, `"le"`
  entries that could never match a whole op name; removed, output
  unchanged (`bin/gen-diff` byte-identical, 925 files).
  `tests/perf/check_costs.py` found four Python-only runtime names with
  no `docs/costs.md` row (`map_list`, `option_map_by_f`, `set_owned`,
  `strbuf_add`), now documented; eight compiler-internal marker ops are
  exempt in `check_costs.py`'s `INTERNAL`.
- **The Core IR evaluator agrees with Lean (2026-12-10).** Lane `ir`
  (`Leanto/IR/Eval*.lean`, proposals/ir-eval.md): 9,244 of 9,244
  replayed cases and 963 VERINA function-input cases agree with Lean,
  0 disagree. Notes: `Prims.lean` maps `List.toArray` to `array_to_list`
  (the name reads backwards for a list argument); the lowering uses
  list primitives on arrays too, so the IR's declared types alone
  separate lists from arrays; the IR does not record a literal's type
  for fixed-width primitives (`uint32_sub (lit 65) (lit 97)`); the Lean
  runtime prints PANIC traces when generating vectors for deliberate
  out-of-range cases (expected).
- **`leanto vectors`: two process facts (2026-12-10).** `lean --run`
  writes a program's warnings to stdout, so a vector program must
  disable linters. A second `importModules` in one process fails unless
  `batchRef` is set, as `leanto batch` does (proposals/vectors.md).
- **`workflow()` wraps different entry points (2026-12-10).**
  TypeScript's wraps the checked `start`/`resume`; Python's, Go's and
  Java's wrap the unchecked ones (verified in Go: the recorder still
  refuses what `Start` refuses, with a different message). Changing it
  would change the generated API; left as is.
- **PyPI: the name is free, nothing published (2026-12-10).**
  `leanto-runtime` was free on PyPI on 2026-12-10.
  `bin/verify-release --strict` fails on the PyPI skip until the first
  PyPI release (the same as npm). Nothing has been published.
- **`bin/test` writes `.verified` without `--stamp` (2026-12-10).**
  A clean all-lane pass writes `.verified` even without `--stamp`
  (documented in its header), so an agent that runs it for a check
  restores the file afterwards (`git checkout -- .verified`).

- **The repository did not check out cleanly on macOS (2026-12-09).** Four
  tracked paths differed only in case: `Fixtures/PyClash/HTTPUtil.lean` and
  `HttpUtil.lean`, and audit probes in `audit/go`, `audit/py` and `audit/rs`.
  On a case-insensitive file system git writes both to one file, so a fresh
  clone showed four files as modified, and `bin/test --stamp`, which refuses
  a dirty tree, could not stamp it. Fixtures/ModuleClash.lean had already met
  this and tested the case-only clash on module names alone; PyClash and the
  probes had not. The second module of each pair is now `Http_Util` /
  `Http_Server`: Python and Rust snake-case it to the same file, so the
  refusal they test still happens. Go lower-cases without snake-casing, so
  an underscore twin does not clash there; its probe (`Probe.Casea`,
  `CaseClash`) is removed. test.yml now fails a push whose tracked paths
  differ only in case (`git ls-files | sort -f | uniq -di`).

- **A README edit no longer invalidates the stamp (2026-12-09).** `bin/stamp
  tree` hashed all of HEAD but `.verified`, so any commit, a one-word doc fix
  included, made the 30-minute stamp stale and the per-push `test` check red
  until `bin/test --stamp` ran again. Over this release that cost several
  restarts: a README rewrite, a docs correction about what leanto reads, and
  a logo would each have needed one. The hash now also leaves out the prose
  no lane reads (`bin/stamp excluded`: the top-level documents, `docs/*.md`,
  `changes/*.md`, `docs/logo*.svg`). What stays in, and why: `docs/costs.md`
  (tests/perf/check_costs.py, costs.py and compare.py parse it), `templates/`
  (`leanto init` embeds its `.md` files), and everything under `tests/`. The
  documents that machines read (CHANGELOG, the version pins in README and the
  guides, the fragments) are checked on every push without a build
  (`bin/changelog`, `bin/bump-version --check`), so excluding them from the
  hash costs no check. `tests/stamp/run.sh`, run by test.yml, edits each kind
  of file in a throwaway worktree and asserts which edits move the hash. The
  cost: every stamp made before this change names a hash computed the old
  way, so the first stamp after it is a full run again. The trust model
  (CONTRIBUTING.md) is unchanged: a stamp is a claim by whoever ran the
  tests, and the nightly full run is the backstop.

- **`--leanto-path` writes a path relative to the lakefile (2026-12-09).**
  The checkout path was written verbatim, so a project set up from a local
  checkout built only where that absolute path existed. Lake resolves a
  relative `path = "…"` in `[[require]]` from the lakefile's own directory,
  whatever the working directory: checked with a two-package probe outside
  the repository (`app/logic` requiring `../../dep`; `lake update`, `lake
  build Logic`, and `lake -d app/logic build Logic` from the parent all
  succeed, and `Logic` evaluates `Dep`'s definition). So init writes the
  relative path (`../../leanto` for a checkout beside the project), and warns
  from both `leanto init` and init.sh about any absolute path in a lakefile
  (for example one an earlier run wrote). A lakefile that already requires
  leanto is never rewritten. On POSIX every checkout can be expressed
  relative to the lakefile, so an absolute path is written only by hand or
  by an older run. init.sh also resolved a relative `--leanto-path` against
  `logic/` rather than the directory the user ran it in; it is absolute
  before `leanto init` runs now. Tests: `tests/init/path.sh`. Not verified:
  Windows drive letters (no relative form across drives), and a checkout
  that reaches the host through a symlink in one component only (both paths
  are resolved physically before the relative one is computed).

- **Constants are functions in all six languages, computed at each call
  (2026-12-09).** Generated `Fixtures.Lib`'s `three : Nat := adder 1 2`:
  TypeScript `export function three(): bigint`, Python `def three() -> int`,
  Go `func Three() rt.Nat`, Java `public static BigInteger three()`, Rust
  `pub fn three() -> Nat`, and Ruby a `module_function` method `three` (called
  `Fixtures::Lib.three`, no parentheses). Each body rebuilds the value with
  the call to `adder` on every call. Ruby memoizes a zero-argument definition
  only when host code does not call it (`Leanto/Backend/Ruby.lean`, `memo`),
  so no host-callable constant is cached in any language. The committed ABI
  snapshots (`tests/abi/`) have no constant, so this was read from generated
  code. The call forms are in [guide.md](guide.md).

- **Types with no constructors generated invalid code (2026-12-09).**
  `@[leanto] inductive Never : Type where` (and `Empty`, `PEmpty`, or a
  type that only appears inside another one: `Option Never` in a field,
  `List Empty`, `Except Empty Nat`) was lowered as an enum with no
  constructors, since `irCtors.all (·.fields.isEmpty)` holds vacuously. The
  outputs were invalid in every language: TypeScript `export type Never =
  ;`, Python `Literal[]`, Java, Go and Rust empty declarations that do not
  parse or compile, and an empty RBS enum for Ruby. Nothing caught it: no
  fixture used an empty type, and the snapshots and tests check only what
  the fixtures contain. Fixed in lowering, not in one backend: `ensureType`
  refuses any inductive with no constructors, with a located error naming
  it and what to use instead (`Unit`, or a type with a constructor). Every
  way it is reached is refused at the `@[leanto]` line that reaches it
  (`Fixtures/UnsupportedEmpty.lean`, `tests/errors/UnsupportedEmpty.txt`). A
  declared empty type that no exported function reaches still lowers to
  nothing, as before. `bin/gen-diff 7117b1bbe` is byte-identical: no
  existing module used an empty type.

- **Ordered maps grow as log n in all six languages, as costs.md says
  (2026-12-09).** Eight benchmarks now time `Std.TreeMap` (Fixtures/
  OrderedMapPerf.lean; tests/perf/benches.tsv, n = 2,000 to 16,000): builds
  by n inserts in sorted, reverse and pseudo-random key order
  (`tmapInsert*`), `getD` and `contains` on 2n keys, half absent (`tmapGet`,
  `tmapContains`), n erases in order (`tmapErase`), and one `toList` and one
  `foldl` pass (`tmapToList`, `tmapFold`). Each includes its build, which is
  O(n log n), so the exponents are a little above 1: compare.py fits 1.05 to
  1.28 in every language (Lean 1.12 to 1.15) and judged all eight "same", so
  no `tmap_*` cell changed. Seconds per call at n = 16,000 (Lean is
  interpreted, `lake env lean --run`, so only its growth compares):

  | benchmark | Lean | TS | Ruby | Python | Java | Go | Rust |
  |---|---|---|---|---|---|---|---|
  | `tmapInsertSorted` | 0.169 | 0.0065 | 0.285 | 0.179 | 0.0025 | 0.0174 | 0.0142 |
  | `tmapInsertReverse` | 0.154 | 0.0064 | 0.319 | 0.175 | 0.0029 | 0.0175 | 0.0140 |
  | `tmapInsertRandom` | 0.121 | 0.0082 | 0.310 | 0.177 | 0.0044 | 0.0185 | 0.0145 |
  | `tmapGet` | 0.261 | 0.0147 | 0.520 | 0.207 | 0.0061 | 0.0217 | 0.0156 |
  | `tmapContains` | 0.255 | 0.0148 | 0.506 | 0.203 | 0.0061 | 0.0218 | 0.0153 |
  | `tmapErase` | 0.259 | 0.0134 | 0.480 | 0.295 | 0.0050 | 0.0288 | 0.0242 |
  | `tmapToList` | 0.172 | 0.0088 | 0.287 | 0.184 | 0.0029 | 0.0187 | 0.0144 |
  | `tmapFold` | 0.173 | 0.0103 | 0.296 | 0.188 | 0.0033 | 0.0184 | 0.0145 |

  Not measured: `tmap_min_key`/`tmap_max_key`, `tmap_of_list` (its build uses
  `insert`, not `ofList`), `filter`/`all`/`any`, `size`/`isEmpty`, `empty`.
  The new names are replayed in tests/vectors/Cases.lean, which
  check_costs.py requires of every benchmark; that changed `cases.json`'s
  line in tests/vectors/SHA256SUMS (the checksum of Lean's output moved).
- **0.5.0's npm job failed on a path, and the package was published by
  hand (2026-12-09).** `release.yml` ran `npm publish "dist/leanto-runtime-
  0.5.0.tgz"`. npm reads a spec without a leading `./` that is not an
  existing registry name as a GitHub `owner/repo` shorthand, so it ran `git
  ls-remote ssh://git@github.com/dist/leanto-runtime-0.5.0.tgz.git` and died
  with "Permission denied (publickey)" (exit 128) before authenticating
  at all. So Trusted Publishing was never exercised, and what it does when
  the Trusted Publisher connection is missing or wrong is still unknown.
  Reproduced locally with `npm publish --dry-run` against the released
  tarball: the bare path fails identically, `./dist/...` reaches a normal
  publish. Every other job (the three binaries, `publish`, the Go tag)
  succeeded, so the GitHub release and `runtime/go/v0.5.0` were live and only
  npm was missing; generated code requires the runtime of exactly its own
  version, so a project using the `@leanto/runtime` package could not
  install 0.5.0 meanwhile (the release tarball URL worked). Fixed by
  publishing the release's own tarball by hand (SHA256 checked against the
  release's `SHA256SUMS`; `npm publish ./dist/leanto-runtime-0.5.0.tgz
  --access public` with a token, no `--provenance`, which needs the OIDC
  token only CI has). npm showed it about 3 minutes after the command
  printed `+ @leanto/runtime@0.5.0` (a per-version GET returned 404 until
  then; `npm view` and a fresh install agreed once it appeared). A clean
  `npm install @leanto/runtime@0.5.0` prints `VERSION 0.5.0`.
  Consequences: (1) 0.5.0 has no provenance attestation, and neither has
  0.4.0 (its registry record has no `dist.attestations`), so the docs'
  "published with provenance at every release since 0.4.0" was never true
  and is reworded; (2) `release.yml` now publishes `"./$tgz"`; (3) the
  `release` rehearsal job in `slow.yml` runs the same `npm publish` form as a
  `--dry-run` (without auth or provenance), so a path or packaging error
  fails the weekly rehearsal, not the release. How the preflight missed it:
  the npm job was read for its auth, not run; nothing ran the publish
  command's shape until the tag. The next release is the first real test of
  Trusted Publishing.

- **Rust's `Float.sqrt` of a negative number gave the x86-64 default NaN,
  not Lean's NaN: the NaN check around `sqrt` was optimised away (2026-12-08).**
  The fuzzer's `floatProbe` failed on x86-64 CI only: `sqrt` of a negative
  input came out as 0xfff8000000000000, Lean's answer is 0x7ff8000000000000.
  `sqrtsd` of a negative number returns the "default NaN", whose sign bit is
  set on x86-64. The runtime normalised it with `canon`, which tested
  `r.is_nan()` and returned the constant. For `sqrt`, rustc 1.99 (LLVM, at
  opt-level 1 and 3) removed that branch: the x86-64 assembly of
  `fixtures::rt::float_sqrt` was a bare `sqrtsd %xmm0,%xmm0; retq`, and the
  fuzz driver's `float_probe` stored that result straight into its `sqrt`
  field. A constant argument was not affected (`case% sqrt (-1.0)` passes:
  the compiler folds it), which is why the replayed cases passed. The other
  Rust `canon` sites kept their NaN test in the x86-64 asm (`add`, `sub`,
  `mul`, `div`, `neg`, `abs`, `floor`, `ceil`, `round`, `pow`, and `min`/`max`
  by their own branches); the same minimal `canon` shape compiled to a bare
  `fsqrt` on aarch64 too, but there the default NaN is positive, so
  it did not show. Only x86-64 CI sees it, and the fuzz lane is where.
  The fix: `canon` tests the bits (`(bits & 0x7fff…) > 0x7ff0…`), an
  integer compare the optimiser keeps (checked in the x86-64 and aarch64 asm
  at opt-level 1 and 3). Regression: `Fixtures/Replay/Float.lean` (literal
  cases, all six languages) and `tests/rs/tests/float_nan.rs` (runtime values
  read from `tests/vectors/floatnan.json`, Lean's results). Audit: Go's
  `floatCanon` keeps its NaN branch on amd64 (`SQRTSD`, `UCOMISD` with
  `JPC`, then the constant); Java's `canonNaN`, TypeScript's `canon`, Python's
  `_canon` and Ruby's `canon` are NaN checks returning a constant
  (`Double.NaN`, `math.nan`, `Float::NAN` all have bits 0x7ff8…), and their
  `toBits` encodings are raw, so each relies on its operations' check; no
  change, as CI's other five languages passed the same fuzz cases on x86-64.
- **The release path is rehearsable, and `v0.4.0`'s Java runtime cannot be
  installed from JitPack (2026-12-08).** `bin/verify-release <version>`
  installs a published release in every language, from its tag (docs/releasing.md,
  step 8); `slow.yml`'s `release` job runs `bin/release` on a fresh runner
  with no tag and checks what it packs; `verify-release.yml` runs the
  install after a release, by hand. Run against 0.4.0 in the dev image
  (`bin/dev bin/verify-release 0.4.0 --strict`): the binary (checksum,
  `leanto --version`), TypeScript (the tarball and `@leanto/runtime` on npm),
  Go (`runtime/go/v0.4.0`), Rust, Python, Ruby and the Lake host project all
  print `0.4.0`. Java failed: JitPack has no `leanto-v0.4.0.pom`, because its
  build of `v0.4.0` failed: `maven-compiler-plugin` 3.1, the default JitPack
  resolves, targets source 5, which JDK 21 rejects. That is a defect of the
  0.4.0 pom, not of the install. Commit 4d930fbcc (after 0.4.0) pins the
  plugin, so `main` should build on JitPack's JDK 21; not confirmed on
  JitPack here (no tag, and no Maven in the dev image). A failed JitPack
  build is cached, so 0.4.0's Java runtime will not install from JitPack;
  the fix needs a new tag, not a moved one. Open: the docs give the install
  coordinates `com.github.jordw:leanto:v<v>`, while the pom says
  `com.github.jordw.leanto:leanto-runtime` (an older entry in this file
  records that JitPack's module form); which one JitPack serves for a built
  tag is not yet tested, since 0.4.0 never built.
  Also: the dev image sets `GOPROXY=off` and `GOFLAGS=-mod=mod`, so a Go
  install inside it needs the defaults restored (`verify-release` does).
- **Two breaking changes to Rust host code passed every test (2026-12-08).**
  0.4.0 made `&T`/`&str` borrowing of read-only parameters the default, and
  the next minor version made it opt-in again. Each changed what host code
  calls, and nothing flagged either: the tests regenerate their own host code,
  so they followed the change silently, and only a diff of generated code
  (`bin/gen-diff`) showed it. `tests/abi/` now snapshots the public API that
  generated code shows host code (four modules, six languages, Rust by value
  and with `--borrow-params`), compared by the build lane, so such a change is
  a reviewed diff. The snapshot is read from generated code, not the Core IR,
  because the backend chooses the Rust ABI. Its extraction uses each
  language's printer where one is exact (`tsc --declaration`, `javac
  -Xprint`, the RBS the generator writes) and small printers elsewhere. Three
  things the first draft got wrong: `javac -Xprint` wraps long declarations
  onto continuation lines; `tsc`'s declarations keep docstrings that cite
  Lean's line numbers, so an edit above a function changed its snapshot until
  comments were removed; and the RBS the generator writes has no parameter
  names, so a renamed Ruby parameter did not show until the names came from
  Ruby's `Method#parameters` on the loaded module. Not covered: the runtimes, the `Lean` helper modules
  (`lean`, `Lean`), and any module beyond the four. Open: the generated Rust
  crate exposes `pub mod lean` and `pub mod rt` (`src/lib.rs`), so those are
  public to host code though outside the snapshot; whether that is intended is
  a question for the Rust backend.
- **Ordered maps (`Std.TreeMap`, `Std.TreeSet`): implemented (2026-12-08).**
  The design above, built in all six languages (docs/design.md §3.3.1):
  `Ty.tmap`, `tmap_*` primitives (Leanto/Lower/Prims.lean `orderedPrims`,
  `lowerOrderedPrim`), a persistent AVL tree per runtime (`treeMapOf`,
  `TreeMap` in Java, `rt::TreeMap` in Rust, `rt.TreeMap` in Go, …), and the
  key-ordered JSON with strictly increasing keys on decode (Lean's
  `EncodeJson`/`DecodeJson` too). Things learned on the way:
  - `Std.TreeMap` has no default `Ord` for pairs (`Ord (Nat × Nat)` fails
    to synthesize), and a user's `TreeMap (Nat × Nat) V` without an explicit
    comparator is a Lean elaboration error, not a leanto one; a `#guard_msgs`
    for pair keys must give `lexOrd.compare`.
  - The comparator is an `autoParam (α → α → Ordering) _` in an explicit
    `ofList cmp` argument, not a bare function type: the skip test must strip
    `autoParam` (Expr.lean `lowerOrderedPrim`).
  - Lowering reached the library definitions of `TreeMap.size` and friends
    (`unsupported type β k`, from `DTreeMap`'s dependent value type): every
    operation is a primitive, and a `for` loop over a map lowers to a loop over
    `toList` (Do.lean `classifyCollection`).
  - `m[k]!` lowers to `Std.TreeMap.get!`, which is not a primitive: rejected in
    v1 (its panic text is Lean's library text, which leanto would have to copy).
  - Lean's `TreeMap` values that are `Option` or `Unit` share a `null` with
    the absent key in TypeScript, Python and Ruby, so they are refused.
  - Rust: `clippy::redundant_clone` in the runtime's own tree code counts
    against tests/rs/redundant-clones (two `left.clone().expect(…)`: a move).
  - Java: `TreeMap.get` returns `V` or `null`, and a Lean `Option` is
    `Optional`, so `tmap_get`/`min_key`/`max_key` wrap `Optional.ofNullable`.
  Open: `==` (`TreeMap.beq`), `union`/`inter`/`diff`, `alter`/`modify`,
  `insertIfNew`, `insertMany`, `toArray`, `keysArray`, `get!`, pair/option/list
  keys (each needs its Lean order tested before a host copies it), and
  performance: the tree is O(log n) per update as Lean is, but its constants
  are not measured yet (`tests/perf`, `Fixtures/Perf.lean`, not added).

- **Ordered maps (`Std.TreeMap`, `Std.TreeSet`): design (2026-12-08).**
  The fix for the iteration-order gap in docs/limitations.md. Checked in Lean
  4.36 (`lean` in the dev image, scratch files outside the repository):
  `TreeMap α β cmp` takes its comparator as a parameter of the type, and the
  default is `@compare K inst` (`TreeMap String Nat` is
  `TreeMap String Nat (@compare String String.instOrd)`), so a comparator
  is checkable from the type. Core has `Ord` for `Nat`, `Int`, `String`,
  `Char`, `Bool` and `UIntN` (`instOrdNat`, `String.instOrd`, `instOrdChar`,
  `instOrdBool`, `UInt8.instOrd`, …), `Option` and `List`, but no `Ord` for
  pairs (`Ord (Nat × String)` fails to synthesize), so a pair key needs an
  explicit comparator; v1 rejects those. Orders observed by `#eval`:
  `compare "" "a"` is `lt`; `compare "é" "z"` is `gt`; `compare "😀" ""`
  is `gt` (code points: U+1F600 above U+E000, where UTF-16 says the
  reverse); `compare "ab" "a"` is `gt`; `compare (-3 : Int) 2` is `lt`;
  `compare false true` is `lt`; `compare (some 1) none` is `gt`;
  `compare [1,2] [1,2,3]` is `lt`; `ofList` keeps the last of two equal
  keys; `TreeMap` `==` compares contents. The library has `TreeMap.forIn`,
  `foldl`, `keys`, `values`, `keysArray`, `minKey?`/`maxKey?`,
  `minEntry?`/`maxEntry?`, but no `TreeMap.fold`, `min?`, `max?`, and no
  `TreeSet.keys`; `m[k]?`, `m[k]!` and `k ∈ m` elaborate. Lowering today
  reaches the library definitions (`unsupported type β k`, from
  `DTreeMap`'s dependent value type), so every operation must be a
  primitive. The design is docs/design.md §3.3.1: a persistent AVL tree in
  all six runtimes (O(log n) per update, shared or not, as in Lean),
  primitives `tmap_*`, JSON as key-ordered pairs with strictly increasing
  keys checked on decode. Open: `==` for non-scalar values, pairs and
  options as keys (both need their orders tested first), and whether Lean's
  `TreeMap` iteration order matches `compare` on every host for `UInt64`
  values above 2^63 (Java's `long`; tested in the fixture).

- **`bin/dev`'s Lake cache volume broke CI and the release, and was not
  needed: removed (2026-12-08).** Since 7eaad9fcb, `bin/dev` mounted a
  named volume over `/work/.lake` and `/work/dev/.lake`, so Lake's output
  went to the volume, not the checkout. Everything inside one container
  still agreed (so `bin/test --stamp` passed), but every step that reads
  `.lake` from the host broke: `slow.yml`'s build job failed packing its
  artifact (`tar: .lake/vectors.key: Cannot stat`, run 48113635715) and
  its lanes would have unpacked into a directory the volume then hid; and
  `bin/release` checked `--version` on the volume's binary (0.5.0) but
  copied the checkout's (a stale 0.4.0 here), so a local release would have
  packed 0.4.0 under the name 0.5.0, and the release workflow's fresh
  runner would have failed at the `cp`. The volume's premise, that the
  session disk loses `.lake` when the machine sleeps or restarts, did not
  hold here: the checkout's own 17G `.lake` survived every sleep and was
  carried into new sessions from their clean point. The volume only kept a
  second (and third: one per checkout path, plus the original shared one)
  copy, about 31G on a disk at 89%. `bin/dev` is back to its 0.4.0 form;
  `bin/release` now checks that the binary it packs is byte-identical to
  the one Lake built (`cmp`, in the container) and still reports the
  version after `strip`. Not reproduced: whatever cold rebuild motivated
  the volume.

- **Java's `==` on a boxed `Double` is reference equality: a collection's
  `BEq` on `Float` must unbox (2026-12-08).** `float_eq` in the Java
  backend printed `a == b` straight from `expr`, so inside a generic
  `BEq` lambda — printed with the boxed element type (`new Lean.BEq<>
  ((Double a, Double b) -> a == b)`) — `==` compared references, not
  values. Every Java `Double` is a fresh reference, so `[0.0].contains
  (-0.0)` was `false` (Lean: `true`), `[0.0, 0.0].count (-0.0)` was `0`
  (Lean: `2`), `[-0.0, 1.0].erase 0.0` left the `-0.0` (Lean: `[1.0]`),
  `[0.0, -0.0, nan, nan].eraseDups` kept both zeros (Lean: `[0.0, nan,
  nan]`), and `[nan] == [nan]` was `true` (Lean: `false`). Every #eval
  above is Lean's, and TS/Python matched Lean where Java did not. No
  fixture had a `Float` inside a collection (the Float suite compares
  scalars, whose operands are primitive `double`s), so the bug never
  surfaced. The fix is the same pattern the IntN/UInt comparisons use,
  `unboxed a "double" .float`: a primitive operand stays bare, a boxed
  one prints `(double) a`, and `(double) a == (double) b` is a value
  comparison. Nice confirmation: the java lane's Error Prone *rejects*
  the buggy output (`[BoxedPrimitiveEquality]`), because its `Objects.
  equals` suggestion would be wrong for `Float` anyway (NaN). New
  regression: `Fixtures/FloatColl` + `Fixtures/Replay/FloatColl`
  (List/Array/Option `==`, `contains`, `count`, `erase`, `eraseDups` on
  `0.0`/`-0.0`/`NaN` and a one-value-two-boxes pair, `third`/`twoSixths`),
  plus a `Float`-in-a-list shape in the fuzz probe (`FloatOut` gains
  `listEq`/`contains`/`count`/`erase`/`dups`). The java lane failed the
  new replay (compile, in the generated code) before the one-line fix and
  passes after.

- **Docker named volumes are machine-global: `bin/dev`'s cache volume is
  now keyed by the checkout path (2026-12-08).** `bin/dev` persisted the
  Lake build output in one named volume, `leanto-lake-build`, for every
  checkout on the machine, so a clone or a `bin/gen-diff <rev>` worktree
  saw the canonical checkout's `.lake` mounted over their own: the
  worktree's copied `.lake` (bin/gen-diff copies it so only what differs
  rebuilds) was shadowed, concurrent checkouts thrashed one cache, and a
  marker written into the volume was visible from an unrelated worktree.
  Worse for correctness, not just isolation: the compiled `leanto` in the
  shared volume embeds the runtimes via `include_str`, so a `bin/gen-diff
  557b20b6a` run generated a tree carrying the *current* checkout's
  `runtime.ts` bytes (its `floatPow`) — the worktree's generation silently
  used the canonical checkout's build, not the revision's. A cache volume
  must therefore be keyed by checkout path: `bin/dev` now names it
  `leanto-lake-build-<cksum of the checkout path>` (an exact
  `LEANTO_DEV_CACHE_VOLUME` still names a deliberate shared cache, and
  empty still disables it). The first build after the change uses a new,
  empty volume (a cold build). The old volumes are left in place.
  A new named volume starts root-owned (nothing in the image seeds its
  mount point), and the build runs as the host user, so the first cold
  build died with "Permission denied" on `/work/.lake`; `bin/dev` now
  creates a missing volume itself and gives it to the host user once.

- **VERINA corpus rerun after the Float fix: 167/170 lowered, 164/164
  runnable tasks behaviour-correct (2026-12-08).** `bin/corpus` at commit
  f9ac63179 (2 cores, default `--jobs 2`, no lean `--run` aborts on this
  7-GiB machine): **167/170 lowered (98.2%)**, the harness can build and
  run 164, and all 164 reproduce Lean in every language (0 behaviour
  mismatches, 963 test cases). That reconciles the docs, which had drifted
  (corpus/REPORT.md said 164 lowered / 161 correct from b53203d8 and
  "Float is not supported", while README said 162 and docs/limitations.md
  said 166/170): the mapsinks change already added verina_advanced_29
  (162/162 runnable), and the Float task work landed verina_basic_25
  (`sumAndAverage`) and verina_basic_63 (`has_close_elements`), the last
  two Float-blocked tasks — both now lower and pass in all six languages,
  with their Lean-computed vectors committed for the first time
  (`corpus/vectors/verina_basic_25.json`, `verina_basic_63.json`, Floats
  as their IEEE-754 bits). The commit that let them through is 2b7ac10f8
  ("Corpus: the two Float tasks lower…", cherry-picked from calm-fox
  ae4b48674): it added the missing `Corpus.Enc Float` instance (the
  vectors' previous error was `synthInstanceFailed` — Lean could not
  encode a `Float` result) and the harness' Float-bits decode, but
  deliberately left results.json and the two vector jsons for "a fresh
  corpus regeneration"; this run is that regeneration. Only 3 tasks stay
  unlowered, all order-dependent table output: verina_advanced_35,
  verina_advanced_55, verina_basic_22 (`toList`/folds of
  `Std.HashMap`/`HashSet`). The report's per-language numbers (164 / 0 / 6
  skip) are the same in every language; the skips are the 3
  lowered-but-not-runnable (verina_advanced_10, verina_basic_70,
  verina_basic_104: no Lean results because the vectors cannot encode a
  function or a user structure) plus the same 3 counted in each
  language's "not run". Also updated the number-quoting docs (README
  "162 programs", docs/limitations.md "166 of 170", the mapsinks
  changelog fragment) to 164/167.

- **`Float.pow`'s `±1` special values were wrong in two runtimes, fixed;
  and `pow`'s portability caveat documented (2026-12-08).** Lean's
  `Float.pow` is its C runtime's `pow`, whose special values are
  `pow 1 nan = 1`, `pow (-1) nan = NaN`, `pow (±1) (±inf) = 1` (each
  `#eval`ed before being committed). TypeScript's and Java's wrappers had
  one over-broad special case: `(x == ±1 && (y == ±inf || nan)) -> 1`, so
  `pow (-1) nan` returned `1` instead of `NaN` (`Math.pow(-1, NaN)` and
  `Math.pow(-1.0, Double.NaN)` already return `NaN`, so falling through is
  the fix). The special case is now `x = 1` with a non-finite `y`
  (JS/Java's `Math.pow(1, NaN)` is `NaN` where C gives `1`), plus
  `x = -1` with a `±Inf` `y`. Cases `pow (-1.0) nan`, `pow (-1.0) inf`,
  `pow (-1.0) (-inf)` added to `Fixtures/Replay/Float.lean`; Go, Python,
  Ruby and Rust never had the bug (they leave `pow` to the host: Go's
  `math.Pow` and the other runtimes' libm `powf`/`**`/`math.pow`). To say
  the other runtimes need no change I checked each one's special values, and
  none special-cases `x = -1`.
  **The pow caveat, stated where users see it.** `pow` follows the host's
  `pow` (libm where there is one) and is *not* bit-identical across
  platforms: Go's `math.Pow` is its own software implementation that
  disagrees with glibc's libm at the last ulp on ~0.15% of random inputs (3
  of 2000 at seed 12; the other five languages call libm and agreed on
  10,000 cases). So "edge for edge" in the user docs now says exactly that:
  `Float`'s edges (NaN, ±Inf, ±0, ties-to-even rounding, division by zero,
  `toString`, truncation) are reproduced, and `pow`'s reproducible cases
  (special values, negative base with non-integral exponent, overflow
  boundary, ±0/±Inf signs) are pinned by the replay suite, but `pow`'s low
  bits can differ between hosts. `pow` stays supported; it is not rejected.
  This corrects an earlier claim in this log (the pow note under the Float
  spike) only in the sense that the *docs* overclaimed: the design never
  promised bit-exact `pow`, and the probe keeps it out of scope.

- **Dogfooding Float and IntN in Examples, 2026-12-08.** The user-facing
  examples now prove the Float / signed fixed-width features in realistic
  money and validator code, so the features are validated where a host would
  actually use them, not just in `Fixtures/Replay`. `Examples/Money` added a
  whole-cent `roundCents` (a Float → `Int64`), currency conversion at a
  `Float` rate, a percentage (interest/discount) path, a wrapping `Int64`
  cents ledger, and truncating period splits; `Examples/Validators` added
  fixed-width integer fields: `fitsI8/16/32` fits-checks, signed decimal
  `parseI8/16/32` that reject on overflow, `floatToI32`, and the 8-bit
  length/checksum bytes of a frame. Two semantics were worth `#eval`ing
  rather than assuming:
  1. **`Float.round` is C's `round`, ties half-away-from-zero, NOT banker's
     (ties-to-even).** `#eval Float.round 2.5 = 3`, `round 124.5 = 125`,
     `round (-123.5) = -124`. A developer reaching for "round to the nearest
     cent" and expecting banker's rounding is wrong; the docstring on
     `roundCents` says this explicitly (the `apps/billing` app implements
     banker's rounding by hand when it needs it).
  2. **`Float.toString` (C `%f`, 6 decimals) does not round-trip a `Float`**
     — `5e-324` prints `0.000000` and `1e300` cannot be reconstructed from
     its `%f` string — so the conformance vectors carry each Float's IEEE-754
     *bits* (as decimal, §3.5) and each language test rebuilds the double
     through its runtime's `floatFromBits`/`float_of_bits`/`FloatOfBits`/
     `f64_from_bits`/`floatFromBits`. Without that, a test that feeds the
     printed value back would compare `round(0.0)` (0) with Lean's
     `round(5e-324)` (also 0) and pass only by luck.
  The `Int8/16/32` fits-check is the narrow-then-widen round trip
  (`v.toInt8.toInt64 == v`): truncating then sign-extending recovers `v` only
  when it never left the range (`(128 : Int64).toInt8.toInt64 = -128`,
  `(-129)… = 127`, `Int64.min… = 0`), so it is exactly an overflow guard and
  replaces an explicit bounds test. `ledgerBalance` demonstrates Int64
  wrapping (`Int64.maxValue + 1 = Int64.minValue`) and `splitCharge` /
  `chargeRemainder` the IntN truncating `/ %` (`-7 / 2 = -3`, `-7 % 2 = -1`)
  as a real period-split, not a fixture case. Expected values all come from
  Lean's own runs (tests/vectors/Money.lean, tests/vectors/Validators.lean),
  replayed in all six languages; the Rust lane additionally generates
  `Examples.Money` and `Examples.Validators` under both the by-value default
  and `--borrow-params` and lints both, proving the examples hold under
  either readonly-parameter ABI.

- **Rust read-only-parameter borrowing made opt-in, 2026-12-08.** The Rust
  backend borrowed read-only parameters (`&T`; `&str` for `String`, per
  `borrowedParams`, Backend/Rust.lean) by default — a generated-ABI change a
  downstream host written for the by-value convention finds breaking, and the
  decision was neither toggleable nor visible in the IR. Now `leanto gen
  --to rs` emits every parameter by value (leanto's own calling convention,
  the exact by-value ABI), and `--borrow-params` opts into borrowing; the
  decision is a single `generate` flag (`borrow`), global, and carried in
  `Ctx.borrowed`/`refParams`/`refLocals`. The repository's own Rust tests and
  host code opt in, so `bin/gen-diff main` is byte-identical (888 files); the
  rs lane pins both forms (tests/lanes/rs.sh + Fixtures/BorrowRegress.lean):
  the by-value default has no `&`-parameters, `--borrow-params` adds them, and
  both compile and lint clean. **A defensive guard for the borrow-vs-move
  class (Rust `E0505`, a borrow that outlives a move of the same value):** a
  borrowed parameter is `pinned` in `fnDecl`'s `liveBlock`, both `&T`
  (`refLocals`, already pinned) and `&str` (`refParams`, newly), so `movable`
  never emits a move for one. Read-only params are never moved anyway (the
  analysis's whole point), so the guard is byte-neutral; I could not reproduce
  the downstream `RwPolicy.Pool.wantWarm` E0505 — every candidate shape I
  built (a mutating receiver and a move in one tuple, an in-place update then
  a move, `&str` reuse behind `&`, a closure capture with a value-position
  inner read, a loop rebuilding a borrowed param) compiled cleanly, because
  the generator emits a clone on the earlier occurrence and moves only the
  last, in-place receiver borrows are call-scoped, and `&T`/`&str` param reads
  are always cloned rather than moved. The downstream module is not in this
  tree, so the fix here is the class-level guard plus the regression fixture,
  not a proof that `wantWarm` itself now compiles.

- **Signed fixed-width integers (`Int8`..`Int64`, `ISize`), 2026-12-08.**
  Added as a first-class `Ty.sint bits` alongside `UIntN`, deriving each
  semantics from Lean by `#eval` rather than trusting the source docs
  (`Int8.mod 4 0 = 4`, the dividend, per `#eval`; `Int8.div 5 0 = 0`). The
  `/` `%` are `BitVec.sdiv`/`srem`, i.e. **truncating** (C), NOT the
  Euclidean `Int.ediv`/`emod`: `-7 / 2 = -3`, `-7 % 2 = -1` — a reader of
  the Float work's §3.4 bullet on `Int` could wrongly assume the same.
  `min / -1` wraps to `min` (with the dividend `0` for `%`). Shifts move by
  the RHS's
  `b.smod bits` interpreted as a `Nat` then modulo `bits`: for `Int8`,
  `1 <<< (-1)` = `1 <<< 7` = `-128`. `IntN.toNat` is `toNatClampNeg` (negs
  -> 0; there is no `Int8.toNat` in the toolchain). The toolchain really
  ships `Int8..Int64` **and `ISize`** (over `USize`, 64-bit here).
  `Float.toIntN` saturates (truncate toward zero, `NaN`->0, clamp to the
  range), so unlike `UIntN`'s wrap it needs guards at Int64: Java's existing
  `floatToInt` used `1L << 63` for `bits 64`, which overflows to `Long.MIN`
  and clamped everything (now fixable only because the conversion was
  rejected before). Rust's `checked_rem` is `None` for `min % -1` too, not
  just `% 0`. Two host lint traps: Ruby and Python bind `+` tighter than
  `&`, so the width-wrap operand needs parens, and Error Prone rejects the
  inline `(long)(byte)(x)` casts on a simple operand (use a runtime
  `sintSignExtend`). Verified by the replayed `Fixtures/Replay/IntN` suite
  (240 cases across the six languages) and `bin/fuzz --kinds sint` (6400
  cases x 6: 0 divergences).
- **The Float review fixes, found by differential testing (2026-12-08).** An
  independent review of the Float work (a sibling's fork) found five real
  divergences from Lean, all confirmed by `#eval` on this machine:
  1. **Lean canonicalises every NaN** to 0x7ff8000000000000, including at
     `Float.ofBits` — `(Float.toBits (Float.ofBits 0xFFF8000000000001))` is
     0x7ff8… . The runtimes canonicalised only add/sub/mul/div/neg (and
     min/max in rb/py/rs), so a payload from JSON or `ofBits` leaked through
     `sqrt`/`floor`/`round`/`abs`/`toBits` (and min/max in ts/go/java) in all
     six languages. Fix: canonicalise at decode (the codecs, matching Lean's
     `DecodeJson`, which goes through `Float.ofBits`), in `float_of_bits`,
     and in the wrappers of sqrt/floor/ceil/round/abs/min/max/pow (the hosts'
     `Math.*` methods keep an operand's payload on some platforms).
  2. **`Float.pow` of a negative base with a non-integral exponent** is NaN
     in Lean; Python's `math.pow` raises ValueError and Ruby's `**` raises
     RangeError (a Complex). Python's raise set is a negative *finite* base
     with a non-integral exponent (`math.pow(-Inf, 0.5)` is +Inf, `-0.0` is
     handled by the `x == 0 ∧ y < 0` guard — which was also wrong for
     `-0.0` with a non-integral negative `y`, giving -Inf where C gives
     +Inf); Ruby raises for a negative base with any non-integral or NaN
     exponent, so Ruby's wrapper pre-computes the C answers (`±0`/`±Inf` by
     the exponent's sign when `x = -Inf`; NaN otherwise) and rescues any
     other RangeError as NaN.
  3. **Ruby's `float_of_nat`/`float_of_int` boundary**: the wrapper returned
     `∞` for `n > Float::MAX`, but Lean's correctly rounded conversion gives
     `Float::MAX` up to the midpoint `2^1024 - 2^970` (ties to even); Ruby's
     own `Integer#to_f` is correct there and warns only past `2^1024`. The
     guard's only remaining job is avoiding the Ruby 3.4 “Integer out of
     Float range” warning at the true overflow.
  4. **`Float.toInt8`..`toInt64` lowered silently** to a foreign struct
     `{toUInt16: UInt16}` (this toolchain's `Int8`.. are structures over
     `UInt8`..): TypeScript did not compile, Python/Ruby ran with a plain
     int. They are rejected with a located error, and the `Int8`..`Int64`/
     `ISize` types too (like `Float32`).
  5. **The shared `Common.constPrimTy` had no float rows**, so Rust's
     `primTy` typed `float_eq`/`float_to_string`/`float_to_uint*`/
     `float_to_bits` as `.float` (the `t0` fallback) — the exact drift the
     one-table design exists to rule out. All float prims now classify.
  The fuzz protocol's Float inputs were raw `Float` values built by
  `Float.ofBits`, which canonicalised a NaN before the input was recorded, so
  the whole suite was blind to payloads; the probe now carries the raw
  `UInt64` bits and builds the Floats itself, and the replay suite covers the
  ​`0xFFF8000000000001` payload family (`bits` of every op on it = canonical).
  **`pow` was added to the differential probe and then removed**: Lean's
  `Float.pow` is its C runtime's `pow` (libm), and Go's `math.Pow` is its own
  software implementation that disagrees with libm at the last ulp on ~0.15%
  of random inputs (3 of 2000 at seed 12 — the other five languages call
  libm and matched at 10,000 cases, 0 divergences). No host can be bit-locked
  to glibc's pow, so bit-exact `pow` is out of the probe's scope (as in the
  original design); its reproducible semantics (NaN for negative base and
  non-integral exponent, ±0/±Inf signs, the overflow boundary) stay in the
  replay suite.

- **One primitive-result-type classification for Go and Rust (2026-12-07).**
  `Leanto/Backend/Common.lean` now owns the *arg-dependent* primitive-result
  rules too, not just the constant ones (`constPrimTy`): `primRule` maps each
  op (`list_foldl`, `list_zip*`, `prod_fst/snd`, `map_*`, `option_*`, `panic`,
  `&keep`/`&try`/`&lam`, and the Go-only `go_value`/`go_err`/`array_to_list*`,
  plus the always-`none` `list_nil` group) to a `PrimRule` (arg/elem/fn-ret/
  option/list/prod/map shapes, with the ≤-arity fallbacks — `list_cons`'s
  untyped `[]` tail, `list_append`'s, `option_get_d`'s empty default,
  `list_head_d`'s, the foldl family), and one `primRuleTy` interprets it. Each
  backend only supplies its argument typing (Go's pure `synth`; Rust's
  `typeOf`, run over every argument up front and looked up by position —
  `typeOf` has no state effects, so eager is safe). A pure refactor:
  byte-identical (`bin/gen-diff 9046a3106`), `bin/test --lang go,rs` passes.
  **Trap**: `&lam`'s lambda is argument *1* (argument 0 is the capture-prefix
  string literal), and Rust's `list_cons` falls back to `list` of the head's
  type when the tail is an untyped `[]`; both were easy to get wrong when
  folding the tables into one, and both change generated output.
- **`toList` under `contains`/`elem` was not order-free for non-value elements (2026-12-07).**
  The `verina_advanced_29` claim was almost true: `freq.toList.any` lowers (its
  collection is a plain-prim sink), but `m.toList.contains`/`List.elem` over a
  pair or structure element did not — `List.contains`/`List.elem` have a typed
  primitive only for `Nat`/`Int`/`String`/`Char`/`Bool` elements, and for a tuple
  they fell back to the compiled Lean definition (`call List.elem`), whose
  `applyConst` lowered the collection normally and so hit the `Std.HashMap.toList`
  rejection even though membership is order-blind. The order-blind sink analysis
  (`orderBlindSinks`) already named the collection's argument position; the generic
  call path now runs `orderFreeSinkPos?` and lowers that argument as an order-free
  `iterOps` primitive (`map_to_list`, `map_keys`, …) before falling back to the
  compiled definition. The `verina_advanced_35/55`, `verina_basic_22` rejections
  stay: their `toList` results reach `find?`, `foldl`, `filter`-to-a-list and
  `mergeSort`-to-an-array, whose values do observe order. `mapSinks`
  (`Fixtures/Collections.lean`) replays `any`/`all`/`length`/`contains` over
  `HashMap.toList` (pairs) in all six languages; corpus: `verina_advanced_29`
  lowers and reproduces Lean in all six (162/162 runnable behaviour-correct, up
  from 161). Bonus: the Rust redundant-clone ratchet had silently drifted
  72 → 36 since the frontend cutover (a plain run only reports "fewer than max");
  `bin/test --update` recorded it.

- **`Float` (IEEE-754 binary64) supported end to end (2026-12-07).** One of
  the two remaining corpus gaps (verina_basic_25, verina_basic_63). IR has a
  `.float` type and `float_*` primitives (Leanto/Lower/Prims.lean); a `Float`
  in JSON is its bits as `"0x"` + 16 hex digits (docs/design.md §3.5), so
  values round-trip exactly in every language. What the differential tests
  against Lean's VM (a `FloatProbe` fuzz kind over random bit patterns:
  40,000+ cases × 6 languages, zero divergence) pinned down:
  - **`Float.toString` is C `%f`** (six decimals of the exact binary value,
    ties to even; `NaN`/`inf`/`-inf`/`-0.000000`), so `toFixed`/`%f`/Java's
    `Formatter`/etc. were not usable: the runtimes compute the exact decimal
    expansion (a value is `M·5^6·2^(E+6)`, an integer or `N/2^d`, both exact
    in the host's big integer; Rust uses `i128` plus decimal digit doubling).
  - **A NaN result is Lean's one canonical NaN** (`0x7ff8…`): every host
    flips or keeps the sign depending on the operation (`-NaN`, `nan / -0`),
    so the arithmetic runs through canonicalizing runtime wrappers
    (`floatAdd`..`floatDiv`, `floatNeg`).
  - **`Float.round` is C `round`** (half away from zero) and `|x| ≥ 2^52`
    returns `x` itself (`|x| + 0.5` rounds a ulp up); Ruby's `Float#round`
    returns an `Integer` (loses `-0.0`), Python's `/` and `math.pow` raise
    where C returns `±Inf`/`NaN`, Rust's `f64::min`/`max` ignore `NaN`,
    Java's `Math.pow(1, NaN)` is `NaN`, Go's `fmt %f` prints `+Inf`, and
    Ruby/Python/Java/Go/Rust conversions to `Float` of huge integers raise or
    warn where Lean gives `±Inf`.
  - **`Float.ofScientific`** (literals reach it through `OfScientific`/
    `OfNat`/`Float.ofNat`) lowers as a runtime primitive: the fast path
    (`m < 2^53 ∧ e ≤ 22`) is Lean's own arithmetic; the slow path
    (`m ≥ 2^53` or `e > 22`) is a correctly rounded decimal parse, which is
    what Lean's `Float.Model.ofScientific` specifies; the replay cases pin
    the slow path on `5e-324`, `1e300`, `2.5` and friends.
  - `Float.toInt8..toInt64` lower as primitives but their `IntN` result
    types are not an IR type yet (a located error; the signed fixed-width
    types would be the next step).
- **Replaced LCNF frontend with public `Lean.Meta`/`Expr` lowering (2026-12-07).**
  `Leanto/Lcnf.lean` and the old `Leanto/Lower/` (which depended on
  `Lean.Compiler.LCNF`, `toDecl`, early passes, and `stored` LCNF fallbacks)
  have been replaced by a zero-LCNF frontend in `Leanto/Lower.lean` and
  `Leanto/Lower/{Prims,Basic,Do,Expr,Driver,Inline}.lean` using only public
  `Lean.Meta` and kernel `Expr` APIs (`Meta.getUnfoldEqnFor?`, matcher
  unfolding to `T.casesOn`/non-recursive `T.rec`, direct `Id`/`Except`/`Option`
  `ForIn`/`ForIn'` lowering over `Array`/`List`/`Vector`/`ByteArray` and
  `Std.Legacy.Range`/`Std.Rco`..`Std.Ric`). Key outcomes measured before
  cutover:
  - **Zero `Lean.Compiler.LCNF` imports** anywhere in `Leanto/`. Also closed
    two trust-boundary holes from the old frontend (`taintOf` now catches user
    custom axioms directly and `@[implemented_by]` no longer trusts any `_`-prefixed
    name unconditionally).
  - **VERINA corpus (`bin/corpus`, 170 tasks × 6 languages)**: 165/170 lowered
    (+1 over LCNF's 164/170: `verina_advanced_29` now safely lowers because
    `freq.toList.any` stays unspecialized as an order-blind sink), **162/162
    runnable tasks pass** in all 6 languages (0 failures across 954 cases/lang),
    5/5 remaining rejections are the documented intentional rejections (3
    order-dependent `HashMap`/`HashSet.toList`, 2 `Float`).
  - **Performance & generated-code quality (`bin/test --perf` + 20-module diff)**:
    0 regressions across all 47 × 6 = 282 scaling benchmarks; Rust is now O(1)
    instead of O(n) on `perf.tailHelper` and `perf.parserRest` (`docs/costs.md`
    updated); Rust `clippy::redundant_clone` dropped from 72 to 62; `Own` now
    proves `Examples.Paxos.Cluster.tick` consumes `c`; `HashMap.alter` inside
    `for` loops (`Fixtures/Unsupported.lean:alterLoop`) now lowers cleanly;
    6-language batch compile/gen wall-clock is 1.00× LCNF (26.79s vs 26.71s).
  - Removed obsolete LCNF-only CLI/test artifacts (`leanto dump-lcnf`,
    `tests/replay/check-early.sh`). Updated 4 Rust integration test files
    (`copy_traits`, `raft`, `codec`, `deep_values`) where cleaner IR lets
    `borrowedParams` infer `&T` on 6 functions, and updated
    `tests/rb/booking_names_test.rb` from LCNF's `:rev_flat_loop_for_in_prime_loop2`
    to `:rev_flat_loop_loop1`.

- **CI: the "fuzz hang" was a stalled download; per-push CI is now a
  stamp check (2026-12-06).** Run 47683482500, attempt 1: lane fuzz was
  cancelled at its 30-minute timeout, but the fuzz code never ran. Its step
  times (`gh api .../attempts/1/jobs`): the dev image (build-push-action
  from the GHA cache) 714 s, against 28-51 s in the other twelve jobs; then
  `actions/download-artifact` of the 682 MB `lake-build` artifact started at
  18:30:00, logged "Starting download" and nothing more for 1074 s until
  the cancel. On attempt 2 the same job took 3 minutes (fuzz 105 s). So it
  was a runner/network stall with no step timeout, not a fuzz case. The
  harness still had real gaps: one 600 s timeout for a driver's whole
  batch, which then blamed the first unanswered case whether or not it was
  the slow one; no timeout on Gen.lean or the drivers' builds; none per
  lane. Now `fuzz.py` watches each driver line by line (every driver
  flushes one result per case, in order), kills a driver silent for
  `--case-timeout` seconds (30) with its process group, reports the case
  as a `hang` with language, seed and repro, and restarts on the rest
  (`tests/fuzz/watchdog_test.py`); `tests/lanes/run.sh` stops a lane after
  `LEANTO_LANE_TIMEOUT` (1800 s). No local hang reproduced: see the
  commit's report for the runs. Per the user ("CI needs to take 1-2
  minutes"), the per-push `test.yml` now builds nothing: it checks the
  committed `.verified` (bin/stamp: the git tree of HEAD without the
  stamp, and the lanes that passed) and a few build-free checks. The suite,
  gen artifact, fuzz, perf and corpus run in `slow.yml`, with a timeout on
  every step that waits on the network.

- **Rust: the sample app's cost model and API (2026-12-06).** From
  samples/Rust/FRICTION.md. (1) `m.insert k ((m.getD k #[]).push x)`
  printed `s.m.clone().insert(k, s.m.get_d(..).push(v))`: a method taking
  its receiver by value evaluates the receiver first, and the argument still
  reads it, so the ownership analysis had to clone the whole map. Lean's
  IR is A-normal, so Lean evaluates the argument first; the backend now
  does too (`hoistB`: an argument of a `recvPrims` method that reads the
  receiver's path becomes a `let` before the statement; the receiver is a
  field path, which cannot fail, so the order is unobservable). This also
  covers `xs.set i (xs[j] + 1)`. (2) `rt::Map::alter`/`modify` cloned the
  value out (`get_opt`), so an array in a map was always shared when
  `f` pushed; with `Arc::get_mut` they now `remove_entry` and reinsert under
  the stored key (what `BTreeMap::insert` kept before). Perf runner, n =
  16000/32000: `perf.mapGetDInsert` 4.9 s → 8 ms per call, `mapAlterPush`
  409 → 3.1 ms, `mapModifyPush` 388 → 3.0 ms; all now grow like Lean.
  The same benchmarks show TS, Python, Java and Go (and Ruby for `modify`)
  growing about quadratically on an array inside a map updated by
  `alter`/`modify` (docs/costs.md rows; not fixed here). (3) Predicates of
  `any`/`all`/`find`/`filter`/`partition` (lists, maps, sets) get `&T`:
  the closure's parameters are pinned (never moved) and printed through
  `refLocals` (`x.clone()`/`*x` where a value is needed, `x` by reference).
  (4) The same printing lends parameters: a non-`Copy` parameter whose
  every read is in place or by reference (`readsOnlyB`; a `match`
  scrutinee, a `let`, a by-value argument or a capturing `Arc` closure
  counts as taking it) is `&T`; 460 of the fixture crate's functions
  borrow something now, and the clone ratchet went from 66 to 59. Callers
  in tests/rs were migrated with rustc's own "consider borrowing"
  suggestions (machine-applied from `--message-format=json`). (5)
  `deriving Inhabited` gave no `Default` only because `traitImpls` kept
  hand-written instances; the derived one lowers fine. The friction log's
  struct-literal instance (with empty maps) also gives `Default`
  (Fixtures/InhabitedDefault.lean); its failure was not reproduced.
  (6) `#![cfg_attr(rustfmt, rustfmt::skip)]` as an inner attribute works
  on stable (rustc never sets `cfg(rustfmt)`) and rustfmt honours it, per
  file, also when an editor formats one file. Sample app (100k commands,
  50 rooms): 3.4–3.6 s → 1.13 s, outputs and final state byte-identical;
  its `insert`/`getD` form at 5,000 rooms 0.27 s (7.98 s in the log).

- **Ruby sample app: nested list builders, names, RuboCop (2026-12-06).**
  A fresh-user Ruby app (samples/Ruby, FRICTION #1) found its Lean-side
  `run` quadratic: 1.14 s at 40,000 events. The cause was in
  Leanto/InPlace.lean, shared by TypeScript, Ruby, Python, Java and Go
  (Rust counts references): a fold that conses onto its accumulator holds
  it as a reversed builder, but an inner fold whose initial accumulator is
  the outer one's reversed a copy of it on entry and back on exit
  (`list_unrev (fold f (list_rev_own acc) xs)`), O(size) per inner fold.
  Three more shapes hid the same cost: Lean hoists a closed inner lambda out
  of the outer one (`let f := fun acc x => x :: acc`), so `ownFold` saw no
  lambda; a `for` loop is a function of its own (`List.forIn'.loop`
  specialisation) whose builder parameter was reversed per call; and the
  app's accumulator is a pair `(state, effects)`. Now `list_unrev (g …
  (list_rev_own v) …)` counts as an in-place update of a builder `v`
  (`revBuildOnto`), a closed single-use fold lambda is put back
  (`inlineFoldFns`), a private function whose list parameter is a builder
  it returns takes and returns the builder (`builderCalls`, to a fixpoint,
  so loops nest at any depth), and a pair accumulator's list component is
  a builder when the fold's result is only projected (`pairFolds`). Ruby,
  10k/20k/40k elements, before → after: `revFlat` 0.13/0.48/1.75 s →
  0.006/0.019/0.022 s; the `for` form 0.16/0.49/1.61 s → 0.003/0.006/0.011 s;
  the app's pair shape 0.12/0.27/1.35 s → 0.007/0.014/0.029 s (the
  generated bodies before and after, timed side by side). Still quadratic,
  as documented: a builder read in other ways (`revFlatPeek` reads the
  head). Also from the log: a `Data` member may be a Ruby keyword
  (`Data.define(:end)`; `b.end`, `new(end: 1)`, `with(end: 1)` and RBS's
  `attr_reader end:` all work; only a bare `end` inside the class's own
  methods needs `self.end`), so the `end_` rename was dropped. RuboCop uses
  the nearest `.rubocop.yml` per file: a nested one with
  `DisabledByDefault: true` silences every cop on the generated tree when
  RuboCop runs from the host's root, but a nested `AllCops: Exclude` does
  not (files are still inspected), and a nested config does not inherit
  the root's `TargetRubyVersion`, so without its own RuboCop parses as 2.7
  and reports Ruby 3 syntax as `Lint/Syntax` (RuboCop 1.93, samples/Ruby:
  780 offenses with the default config, 0 with the generated file).
- **Python sample-app fixes: names, ruff, `!=` (2026-12-06).** A
  fresh-user Python app (samples/Python FRICTION) found constructor
  classes named by collision: a class got its type's prefix only when its
  bare name clashed with another declaration in the module, so adding
  `| rejected` to an unrelated type renamed `Rejected` to `EffectRejected`.
  Any rule that looks at the rest of the module has that flaw; Python now
  always writes `<Type><Ctor>` (Go's rule), and only a name really taken
  gets a `_`. A definition by pattern matching binds its parameter as
  `x✝`, which every backend printed as `x`; lowering now names a
  macro-scoped parameter after its type when the type is not Lean's own
  (`event`), in all six languages. `xs.filter (·.id != id)` went through a
  `BEq` dictionary per call: `bne` inlines to `inst.beq a b` with `let
  inst := instBEqOfDecidableEq (fun a b => a == b)` in a separate
  statement, which the inliner's `.field (.call instBEqOfDecidableEq [d])
  "beq"` rule never saw; a closed `d` bound by a `let` is now substituted
  where it is applied. Ruff: its default rules in 0.17 include I, RUF,
  SIM, B, C4, PIE and PLR checks. The sample's modules passed them and
  the runtime had 8 findings, but the fixtures had 133: import order and
  wrapping (I001: from-statements by package depth, module, then first
  name; names case-insensitively in natural order, constants, classes,
  the rest), `__all__` order (RUF022: the same groups, case-sensitive),
  `a <= x and x <= b` (PLR1716, now chained), `not a == b`, `-(-a)`,
  identical `elif` bodies (now one branch with `or`), `if c: return True
  else: return False`, a `pass` before methods. All are fixed in the
  printer, and bin/test's py lane runs `ruff check`. One finding was a
  real bug: B023 pointed at a lambda inside a comprehension capturing the
  comprehension's variable, which is one cell for all iterations, so
  `xs.map fun n => ⟨fun k => n + k⟩` gave closures that all saw the last
  `n` (`(13, 13, 13)` for Lean's `[11, 12, 13]`). Such a map is now
  `map(lambda n: …, xs)`, one scope per element. The modules are not format-clean (ruff wraps at 88
  columns with its own layout, which the printer does not reproduce), so
  the generated package carries a `ruff.toml`: ruff uses the nearest
  config per file, so that one keeps a project's rule set and line length
  off the generated code and `[format] exclude = ["*"]` keeps `ruff
  format` off it, while a file named explicitly is still formatted
  (ruff's usual exclusion rule). Its `target-version = "py312"` makes
  UP036 flag the deliberate `sys.version_info < (3, 12)` guard in
  `__init__.py`, which carries a `noqa`.
- **Java from the sample app's seat (2026-12-06).** The Java sample's
  FRICTION.md reported 3 Error Prone warnings (`RedundantControlFlow`), but
  its build ran with `-Werror`, which stops Error Prone after the first file
  with a warning: over every fixture, Error Prone 2.53's default checks gave
  502 warnings. Most were how leanto writes Java: 274
  `ClassInitializationDeadlock` (a union's `CODEC` initializer names the
  constructor records, its subclasses; a real deadlock is possible because
  the interface has a default method, `toJson`, so initializing a record
  initializes the interface), 104 `AlreadyChecked` (`if (x) { return x; }`,
  Lean's compiled form of `&&`/`||`), 42 `RefactorSwitch` (a `switch` whose
  arms all `return`), 22 `OperatorPrecedence` (`a && b || c`), and the
  trailing `continue`s. Fixed in the backend: the codec moves into two
  private static methods the field references, a boolean local is written
  as its known value inside the `if` that tests it, an all-`return` match
  is one `return switch`, `&&` inside `||` gets parentheses, a loop body
  drops its tail `continue`s. What remains flags the Lean itself (a
  constructor named `String`, an unused parameter, `Option (Option α)`,
  equal branches) and is suppressed per module class, by name
  (`Java.errorProneSuppressed`); the runtime's identity comparisons are
  deliberate (`ReferenceEquality`, suppressed on `Rt` with the reason).
  The java lane now runs Error Prone (two jars in the dev image, about
  40 s). Also from that log: function names are lowerCamelCase across
  their namespace (`stateEmpty`, not `State_empty`; a static method on the
  record was rejected because its members, `fromJson`, `CODEC` and the
  accessors, would hide or clash with Lean's); Lean's union keyword list
  numbers `end` to `end2` for Ruby, and Java now restores such a name when
  it is not a Java keyword and nothing else in the function reads the
  same; `xs[i]?` on a `List` was the library's walk (`List.get?Internal`,
  a `BigInteger` decrement per element) and is redirected to an index
  (`Leanto.Impl.listGet?`, every language). Enum constants keep Lean's
  names (they are the JSON, `name()` and `valueOf`; docs/java.md, "Names").
  Not done: naming a pattern-matched parameter (`x`) after its type, which
  lowering could do for every language; Java's messages give its position
  instead (`argument #2 x`).
- **Init and the host workflow, from the six sample apps (2026-12-06).**
  (1) A host built all six backends because the command line imported them
  all and `import Leanto` did too; Lake builds an executable's whole import
  closure. The CLI (Leanto/Cli.lean) now takes the languages as data
  (`Leanto.Lang`), with one executable per language plus `leanto-init`; the
  few things shared code took from backends (type-variable renaming, path
  clashes, Go's package paths, Ruby's constants) moved to small modules.
  Cold init.sh, TypeScript host, Lean already downloaded, 2 vCPUs: 321 s
  before, 208 s after; what remains is Lean's own C compile of the lowering.
  Adding an import line to a fixture shifts every generated `(File.lean:N)`
  comment: put it on the `import Leanto` line to stay byte-identical.
  (2) `leanto eval` first elaborated and ran `Meta.evalExpr` in leanto's
  process, which fails in 4.36 with "Environment.realizeConst:
  `realizedImportedConsts` is empty" even for `"hi"` (the compiler realizes
  constants of imported declarations, and the environment `importModules`
  returns is not set up for that outside the front end); `@[nospecialize]`
  did not help. Writing a small program and running `lean --run` (the front
  end) works, at a few seconds' start-up. `Nat53`/`Int53` had `EncodeJson`
  but no `DecodeJson`. (3) elan reads `lean-toolchain` in the current
  directory, so `lake -d logic` from the host's root fails where elan has no
  default toolchain (init.sh installs it with none): scripts that keep the
  caller's directory set `ELAN_TOOLCHAIN` from the project's file. (4) Init
  could not tell a file it wrote from one the user edited, so a rerun with
  `--out` half-applied and `--force` would overwrite the rules; it now
  records options and hashes in `<dir>/.leanto-init.json`. Open: the Rust
  `logic::logic::State` stutter needs the Rust backend to re-export the
  root module at the crate root (lib.rs); init cannot fix it. init.sh still
  writes its release's `lean-toolchain` with `--ref main`.

- **Replayed test suites (2026-12-06).** The `regress`, `numbers`,
  `collections` and `semantics` tests wrote each expected value once per
  language. They are now Lean lists of `case% f a b` (`Fixtures/Replay/`),
  translated by leanto like any fixture, so the call runs in generated code
  and `Enc` (also translated) turns its result into text. Lean's text is
  `tests/vectors/replay.json`, and one 30–50-line runner per language
  compares the two. Three things learned. (1) A literal list of ~150 cases
  hits "maximum recursion depth" in leanto's `early` LCNF stage. leanto
  then silently lowers the `stored` LCNF, which Lean's compiler has
  already inlined, so `powE 1 (2 ^ 64)` became the constant `"1"` and
  `CountBelow` became a call of `countBelow`. The case still passed while
  testing nothing. Suites are therefore split into sections, and
  `tests/replay/check-early.sh` (lane build) fails if any replay definition
  needs the fallback. That fallback (Lower/Driver.lean, `lowerFn`) is also
  silent for ordinary fixtures (Open: should it warn?). (2) The same
  fallback added two redundant Rust clones (`x.clone().erase_idx_bang(..)`
  on a literal); with the sections they are gone and the ratchet stays
  at 66. (3) Calling from generated code covers renamed functions
  (`foo_` is `foo_2` in TypeScript), but not how host
  values enter (`&str` vs `String`, `bigint` checks), which stays with the
  codec, boundary and `api_shape` tests. `tests/vectors/Semantics.lean` now
  writes only the `Nat`/`Int`/`panicStr` vectors that Go's bignat test and
  Python's codec test read directly: the old file, filtered to those
  functions, unchanged. The 319 duplicate cases it had (shift amounts equal
  to operands) are gone from the replayed suite.
- **Kept map versions in Ruby, Python, Java and Go (2026-12-06).** The
  TS fix for audit #5 (cut a line of map versions once its undo notes
  outnumber 2n + 16) ported to the other four runtimes. A host keeping
  version 0 of a 10-key map while applying 400,000 updates kept, live,
  64 MB (Ruby), 99 MB (Python), 55 MB (Java) and 29 MB (Go); now under
  0.03 MB in each (`bin/test --perf`, tests/perf/versions.py).
  - *The check cost more than the copy.* The copy is about 0.5 entries per
    update (Python: 485 cuts of a 1,024-entry dict, 4 µs each, per million
    updates, 2 ms in all), but the check and the count on every update
    made `map_insert` 8–17% slower in Ruby and Python (about 100 ns of
    bytecode), Java +20%, Go +8%. Two changes paid for it. Single-key
    `map_insert` (and Python's `map_erase`) skip the generic update's
    arrays, loops and lambdas. In Go, the count moved from each version
    into what a line shares with its lock (`mapLine`): a 56-byte version
    fell into the 64-byte size class, and the new version and its one
    undo note are now one allocation. A shared count can only run ahead
    of a path's own notes, so it copies sooner, never later.
  - *Measured on the newest version* (1M updates of a 1,024-key map, then
    1M reads; best of 5–7; ns per call, before → after): Ruby insert 1,268
    → 1,048, read 248 → 247; Python insert 1,033 → 937, read 391 → 392,
    erase + insert 2,130 → 1,955; Java insert 50 → 47, read 21 → 21; Go
    insert 101 → 96, read 47 → 38. Ruby's lock-free reads are untouched:
    a cut leaves the old version its Hash and gives the update a copy.
  - Every kept version of 1,500 inserts and erases on a growing and
    shrinking map, and updates of old versions, read what Lean computes
    (tests/vectors/MapVersions.lean, `map_versions` in each language);
    with the cut's copy removed, the Python and Go tests fail.
- **A correctness batch: plan item 14 (2026-12-06).** Fixtures/Batch14.lean
  holds one case per item, replayed in all six languages against Lean
  (tests/vectors/Batch14.lean).
  - *`HashMap.alter`/`modify` in a loop cannot be mapped.* In a `do`
    block leanto lowers the LCNF Lean stored, where `alter` is
    specialised to its function: `Raw₀.Const.alter._at_.f.spec_0` takes
    only the map, the key and the captured variables, and the function
    is inlined into the bucket code, even partly evaluated (`none ↦ 1`
    became the inserted value). No argument is left to pass to
    `map_alter`, so the error now says so and names the fold, which goes
    through the early LCNF and maps to `map_alter`/`map_modify`.
  - *Function types are uncurried, so arity is the callee's to say.* Lean
    merges `fun n => fun k => n + k` into one lambda of two parameters,
    and `Nat → Nat → Nat` lowers to `.fn [Nat, Nat] Nat` whether the
    source meant one function or two. Passed as `List.map`'s `f : α → β`
    at `β := Nat → Nat`, the callee applies it to one argument.
    `applyConst` now reads how many parameters the callee's declared
    (uninstantiated) parameter type has, and curries a value with more
    (`curryArgs`). Constructors storing such a value are not covered
    (no case seen).
  - *Late binding in Python comprehensions.* The curried value then
    printed as `tuple([(lambda b: f(a, b)) for a in xs])`, where every
    closure sees the last `a`. A comprehension is only used now when no
    lambda that outlives an iteration captures its variable
    (`capturesLate`; a lambda passed to an eager primitive such as
    `array_all` is applied within the iteration, so the nested `all(all(…
    for b in xs) for a in xs)` stays). Otherwise `map(lambda a: …, xs)`.
  - *Rust closures in generic positions.* `List::new().push(Arc::new(|…|
    …))` and `xs.map(|a| Arc::new(…))` infer `Arc<{closure}>`; there is
    no coercion to `Arc<dyn Fn>` inside a generic call, so those are
    cast. A `let`-bound closure is cast too: as `Arc<{closure}>` of a
    closure that is `Copy`, passing it on as `&*f` tripped clippy's
    needless_borrows_for_generic_args (30 `let`s in the test trees gain
    the cast). A local closure (only ever called) is no longer cloned
    into a closure that captures it: it borrows, so it is `Copy`.
  - *Python array literals* (`#[a, b]`, pushes onto `#[]`) are tuple
    literals, as list literals already were: pyright strict could not
    type `lambda x: 100` through `rt.array_push((), …)`, and with the
    annotation `needsAnnot` now adds for a literal holding a lambda, it
    takes the parameter types from it.
  - *Still reproducing from 2026-12-04, and not:* TS7022 on the `Option.map`
    recursion's temporary and the unused half of `fun (k, _)` (TS6133) no
    longer reproduce (the temporary is typed, only `fst` is bound); nor do
    the Rust field `out` (fixed with Fixtures/CodecNames.lean) or Java's
    nested record `Response.Payment` shadowing `Payment` (fixed with the
    JDK-name scoping, 2026-12-05). Batch14 has each shape, compiled by
    every language's strict checker.
  - *`bin/bump-version` and history.* Five files named 0.3.0 after the
    release; two PLACES lines ("installs work from 0.3.0 on") would have
    been rewritten into a false claim. Lines with "from <old> on" or "in
    <old>" are history now, and `bin/test` runs `--check` for the next
    patch version.
- **Integrating the Go and TS sample-app branches (2026-12-06).** Merging
  rw/cool-hare and rw/golden-lion onto the Lower split and the four host
  fixes surfaced four breaks that neither branch had alone, plus one in
  cool-hare itself. (1) Python's `foldInit` casts a fold's initial value to
  the accumulator type only when the value is visibly empty; cool-hare's
  pair accumulators start at `(St.unchecked(…), rt.own(()))`, and with
  misty-koala's `St.unchecked` (not `St(…)`) mypy typed the accumulator
  `tuple[St, tuple[Never, ...]]`. `rt.own(())` inside a value now counts
  as empty. (2) golden-lion's Rust tests (array_find, nat53_keys)
  passed a `String` where swift-penguin's API takes `&str`, and
  swift-penguin's json_depth test expected "a Expr", which cool-hare's
  article fix makes "an Expr"; the new fixtures (pair_fold, nat53_keys)
  add 5 redundant Rust clones, so the ratchet went from 61 to 66
  (`bin/test --update`). (3) cool-hare's Go init test built the
  template's `qty` with `rt.NatOf`; golden-lion's template makes it
  `Nat53` (`uint64`). (4) The perf lane's `costs.worse` splits the "Worse
  than Lean" cell on commas, so cool-hare's "Lean's loop in Ruby, Python
  and Java" read as "Python is worse": reworded. A sentence in that cell
  must not start a comma-separated part with a language's name.
- **encoding/json and the Go codecs (2026-12-06).** A fresh-user Go app
  (FRICTION F6) found `json.Marshal` of generated values writing Go field
  names (`"ID"`), `{}` for enums and `null` for a nil union, and
  `json.Unmarshal` into a union failing. Generated types with a codec now
  have `MarshalJSON`/`UnmarshalJSON` calling it (`rt.MarshalJSON`,
  `rt.UnmarshalJSON`), so the two cannot disagree; fields carry `json:"<key>"`
  tags for other tools. What Go allows and does not: an interface carries no
  methods for encoding/json, so a union's methods go on its constructor
  structs (marshal writes the whole union value with `"tag"`; unmarshal
  accepts only that constructor, `rt.UnmarshalCtorJSON`). A bare nil union,
  or one in a host slice or struct, is still `null`, and decoding into an
  interface still fails: only a generated struct's codec sees the union's
  type. A generic type's methods cannot get the type arguments' codecs, so
  they refuse (`rt.NoEncodingJSON`), as `rt.Option`/`rt.HashMap` already did.
  gofmt keeps a one-line func body only when the line is short (about 100
  columns), so the methods are always written with the body on its own line.
  encoding/json HTML-escapes `<>&` in a Marshaler's output (`\u003c`), so
  `json.Marshal` equals the codec as a JSON value, and byte for byte only
  through an Encoder with `SetEscapeHTML(false)`. Also: decode messages now
  say "an Event"; the article is `Leanto.article` (Leanto/Article.lean),
  shared by Lean's decoder and all six backends so their messages stay equal.
- **Go host loops: the entry copy, consuming entry points, pair
  accumulators (2026-12-06).** A fresh-user Go app (samples/Go, a
  room-booking service whose state is maps of lists of bookings) found its
  per-event `Step` quadratic: 10,000 events took 3.4–6.2 s and allocated
  3.8 GB on a 2-core box (Lean-side batch: 0.2 s). The profile was the
  entry copy (`enterStateCopy`: every map rebuilt, every slice cloned,
  because the result could keep them), not the step. Generated code never
  writes a slice it did not make, so the copy only guarded against the host
  writing a slice it passed; it now only checks (audit G18's first
  recommendation, documented instead). Same workload: 0.96–1.14 s and
  183 MB. What remains is the check walk (every union and string in the
  state, allocation-free): measured by hand-editing the generated code,
  about 0.37 s of the 10k-event run, with the step itself about 0.33 s.
  Skipping it for maps generated code made would need a "validated" mark on
  `rt.HashMap` versions that host inserts clear: not done. That app's
  `step` updates nothing in place (`b :: bs` copies), so it gets no
  `StepConsume`; Fixtures/HostStep's does: `perf.hostStep` through
  `StepConsume` 0.2–2.7 ms at 4k–32k events, through `Step` 0.16 s, 0.70 s,
  2.5 s at 4k, 8k, 16k. Second finding: its batch `run` folded over
  `(state, outputs)` copied the outputs on every push (1.23–1.36 s, 1.25 GB
  vs 0.20 s with a structure accumulator). Two causes: the ownership
  analysis had no places inside pairs, and Lean hoists the closed lambda
  of `fx.foldl (·.push ·) acc` out of the loop as `let f := fun …`, and a
  fold whose function is a variable was opaque. Pairs are now places
  (`fst`, `snd`), and such a lambda is put back into its one fold: 0.20 s,
  184 MB, in every language with the pass (Fixtures/PairFold.lean). Not
  done: a diagnostic naming each loop that copies an array it could update
  in place (friction log's suggestion).
- **`leanto init` for Go: the host's module, not a module of its own
  (2026-12-06).** A fresh-user Go sample (samples/Go/FRICTION.md, F5) found
  init's Go default, a separate module `logic` wired in with `replace`,
  fights Go modules: imports `logic/logic` and `logic/rt` (no dot in the
  path, a generic `rt`), `go install …@latest` impossible for anyone (a
  `replace` in the app's go.mod), and the generated packages outside
  `./...` for vet, lint and test. The hint also omitted the `require` the
  `replace` needs. `gen --no-go-mod --module <host module>/<out>` already
  did the right thing (and deletes a stale nested go.mod); only init's
  default was wrong. Init now reads go.mod's `module` line (quotes and
  `//` comments allowed) and joins the output path to it; `--go-module`
  keeps the old layout. The generated code's `go 1.23` floor used to sit in
  its own go.mod; inside the host's module the host's `go` line governs,
  so init now compares it and prints `go mod edit -go=1.23` when older.
  The same sample's F9: init.sh's "predates leanto init" hint keyed only on
  exit status 2, which `leanto init` also uses for its own usage errors;
  asking that leanto for `init --help` tells the two apart without
  capturing init's output.
- **A fresh TypeScript user's friction (2026-12-06).** A sample app (a
  room-booking service, `~/files/samples/TypeScript` in the project's file
  store, FRICTION.md) found, in order of cost:
  - *tsc strict failed on generated code* (TS2322): an unannotated `let`
    bound to a list literal holding a structure update with a union field
    became `const ys = [{ …, st: { tag: "a" } }, ...xs]`, and TypeScript
    widens a literal's `tag` to `string` in an unannotated array or object.
    The emitter annotated such a `const` only for enums. It now also does
    when the type mentions a user type and the expression builds an object
    literal outside a lambda (`hasConstruct`), which is exactly where
    widening comes from. Fixtures/ListLiteralUnion.lean is the repro (also
    through an `Option`, a pair and an `Array`).
  - *`Array.find?`, `findSome?`, `findRev?`, `findSomeRev?`* were "types as
    values (`Id.instMonad`)": the library writes them over `Id`. `find?`
    maps to `list_find` (same meaning, same arguments); the others redirect
    to index loops in Leanto/Impl.lean, through `instCall?` so that a call
    at an `Option` element goes to a copy (without it, tsc rejected the
    nested-`Option` instance). The same error from any other `Array`
    library function (`filterMap`, `partition`, `zipWith`, `count`) now
    names the function and the `List` version, which costs nothing.
  - *`Nat53` could not be an id*: no `Hashable`, `Repr`, `ToString` or
    `Ord`, so `HashMap Nat53 _` and `deriving Repr` failed in Lean before
    leanto saw them, and its `BEq` instance was not recognised as equality
    by value. Both fixed (Leanto/Bounded.lean, `mapKeyTypes`,
    `nonValueBEq?`); Fixtures/Nat53Keys.lean checks keys in all six
    languages. Advice to use `Nat53` only helps once this works.
  - *Generated TS under typescript-eslint `recommendedTypeChecked`*: 18
    findings, 6 from empty `if (x === null) {} else {…}` blocks the emitter
    wrote for an empty arm, 12 in runtime.ts. Both fixed, measured on the
    sample (0 findings); no linter runs in CI, so this can regress.
  - Not fixed here: `Array.filterMap` and friends (above), and `toString`
    of an `Option` (`s!"{o}"`), which reaches `String.Internal.isPrefixOf`
    (an `@[extern]` with no primitive).
- **Each CI lane starts with an empty Cargo registry (2026-12-06).** Once
  the lanes ran as separate CI jobs, lane apps failed on billing's Rust
  check (`no matching package named serde_json`, offline). Before, the
  sequential bin/test had built tests/rs (`--locked`, networked) earlier on
  the same machine, which happened to leave the crates in the registry;
  billing's check crate has the only dependency (serde_json) no other crate
  has, and no lock. Every Rust build that runs `--offline` must be preceded,
  in its own lane, by a networked `--locked` step over a committed lock
  covering it: tests/rs's lock covers lane rs's `--offline` crates (plainrs,
  ...) and fuzz's build; billing's check crate now has its own lock and
  `cargo fetch --locked`. `LEANTO_DEV_CARGO_VOLUME=fresh-$RANDOM bin/test
  --full --no-build-checks --lang <lane>` reproduces CI's empty registry.
- **Ruby: host values checked deeply, deep recursion on Fiber stacks,
  lock-free map reads (2026-12-06).** Findings #6, #7, #8, #9, #11, #14,
  #18, #19 and #20 of audit/rb/REPORT.md. What was learned:
  - *Checking at construction is free inside generated code.* `Data.define`
    puts `new` and `[]` on the class's own singleton, so
    `alias_method :lean_new, :new` keeps the C constructor for generated
    code, and a module prepended to the singleton (and one for `with`)
    checks host-built values (`Leanto::Rt.guard`). `lean_new` costs what
    `new` did (0.48 µs for one field); a checked `new` 0.69 µs. Overriding
    `initialize` instead would check generated code's values too (+50%),
    and an unchecked path through `Data#initialize.bind_call` costs +33%.
    Since a structure was checked when built, a check of one inside a value
    is `is_a?`, so no check ever recurses. A list is O(n): with a block per
    element 0.23 µs an element, with `all?(Integer)` and `min` 0.03 µs.
  - *Exported functions in a loop:* a checked public method calls the body
    in `<Module>::LeanImpl`, which generated code calls directly, so an
    exported function called by another never pays the O(n) list check.
    Putting every non-exported function there also hides the instance
    plumbing (#19).
  - *Ruby cannot grow a stack at run time* (`RUBY_THREAD_VM_STACK_SIZE` is
    read at start; `Thread.new` takes no size), but every Fiber has its own:
    recursion that stays recursive continues on a fresh Fiber every 25
    levels. A Fiber's stack is small (VM 128 KB): it held 414 levels of
    `xs.map { |x| f(x) }` (the main thread 3,742), fewer than 100 levels of
    a generated decoder, and overflowing one can end the process with a
    segmentation fault rather than SystemStackError, hence 25. 100,000
    levels of `evCount` take 148 ms and about 190 MB (the frames, whatever
    the number of Fibers). JSON paths built as strings per level were
    quadratic in the depth; `Leanto::Rt::Path` nodes are O(1).
  - *A seqlock without a counter:* a map version's Hash belongs to one
    version at a time, and an update now detaches it (`@data = nil`) before
    changing it, so a lock-free read that sees the same Hash in `@data`
    after its lookup as before read a consistent version (each Hash
    operation is whole under the GVL; st.c retries a lookup a rehash
    interrupted). `getD` went from 3.7x a Hash read to 1.25x.
  - Open: mutual recursion through a lambda; Ruby's own `==`/`hash`/
    `inspect` on deep values; `Fin n` parameters (the bound is not in the
    IR signature); values of a type parameter.
- **Python checks host values where they enter (2026-12-06).** Python
  checks no types at run time, so a host could pass `-1` or `True` for a
  `Nat`, `"blue"` for an enum, or a `dict` it kept changing, and generated
  code computed with it: `half(-1)` was `-1`, a host `dict` inside a tuple
  or a `Box[HashMap …]` changed under a Lean value. Checking every
  argument deeply on every call would make `f(xs, i)` O(n), and checking
  in `__post_init__` would make every internal construction O(size). The
  split that works: generated code constructs with `Cls.unchecked(...)`
  (a static method setting the slots: faster than the dataclass
  `__init__`) and calls `f_unchecked`, the twin of an exported function
  other generated code calls; host code goes through `__post_init__` and
  the exported function, which run type-directed checkers (`rt.ck_*`,
  built once per type at import), each called in one `try` (free until it
  raises: about 70 ns an argument, where a helper call doing the same,
  `rt.arg`, cost 270 ns) and naming the argument or field only on failure. A dataclass instance was checked when
  it was made, so a check stops there: O(1) per structure, O(n) per tuple
  or map. Two traps: a host map copied under a type parameter (type
  unknown at construction) must stay checkable later, so it is a
  `_HostMap` that a typed check (`Box[HashMap String Nat]` as an argument)
  still checks; and narrowing in strict pyright (`isinstance(x, PMap)`
  gives `PMap[Unknown, Unknown]`) needs `bool`-returning helpers. Scalars
  in a tuple or map are checked in C (`set(map(type, xs))`, `min`), and a
  tuple of 64+ elements that passed is remembered by identity (the last
  8 per checker: tuples and what a pure checker accepts in them cannot
  change), so `f(xs, i)` in a loop checks `xs` once.
- **Recursion through a lambda in CPython (2026-12-06).** Raising the
  recursion limit is not enough: a callback called from C (`map`,
  `functools.reduce`, a generator consumed by `tuple(...)`, `all(...)`)
  adds a C frame per level, and C's own limit stops it near 1,500
  whatever `sys.setrecursionlimit` says. List comprehensions are inlined
  in 3.12 (no frame), and a Python loop calling the callback is a
  Python-to-Python call, which needs no C stack since 3.11. So functions
  on a call-graph cycle print `rt.foldl`, `rt.map_list`, `rt.any_of`…
  and list comprehensions; `depthVia 199000` runs. The limit itself is
  raised only while a recursive function or a codec runs (`with
  rt.deep:`, a count of users under a lock, restored when the last one
  returns): importing generated code no longer changes the process.
- **Where bin/test's time goes, and running it in lanes (2026-12-06).**
  Measured on a 2-core, 4 GB machine. One `leanto` process importing
  Fixtures maps 1.6 GB, but only ~95 MB of it is anonymous: the rest is the
  `.olean` files, shared page cache, so leanto processes in parallel are
  cheap. A second `importModules` in the same process is not: memory grew
  to 2.7 GB and the kernel killed it, and `Environment.freeRegions` on the
  first environment segfaulted (the lowering cache still pointed into it).
  So `leanto batch` takes one module per process. Import is ~0.9 s and
  lowering Fixtures ~3 s (twice for Rust, whose lowering derives traits), so
  one batch for Fixtures' dump-ir and six gens takes ~10 s instead of ~28 s.
  The slow parts are elsewhere: `lean --run tests/vectors/DeepCodecs.lean`
  takes ~57 s (interpreted; Cases 16 s, Raft 8 s), and the Ruby tests under
  RBS's runtime type checks took 390 s in one run (plain Minitest: 26 s),
  240 s of it in raft_test.rb (64 s in a quieter run: timings on this
  machine vary by 2-3x with load). A lane silently passed when the
  signatures were missing: RBS checks nothing without them, so lane rbs now
  refuses a missing `sig/`. Once generated code was no longer committed,
  regenerating `tests/rs/gen` in place on every run gave each file a new
  time and cargo rebuilt the crate every run (the rs lane went from 19 s to
  279 s): the build lane now writes the trees elsewhere and copies only the
  files that changed. The vectors are skipped when a key over the toolchain,
  `tests/vectors/*.lean` and every `.olean.hash` of leanto and dev/ is
  unchanged (conservative: Fixtures import all of `Leanto`, so any change to
  the compiler regenerates them).
- **TypeScript at the host boundary: key types and argument checks
  (2026-12-06, TS audit #3, #15, #18).** Value-keyed maps hashed
  `Object.keys(v)`, so a key with an extra property (legal by structural
  typing) was another key while generated `==` said equal. The map can't
  know the key's type, but generated code does at every map operation: the
  backend now finds the key type (a small `typeOf` over locals, fields,
  calls and map operations; Lower rejects type-parameter keys, so it is
  always concrete; in Fixtures only two string-literal keys went untyped,
  which need nothing) and passes a `KeyFn` written per key type (`$key_T`,
  `{ hash, eq }` from the declared fields). A map built by the host with
  `rt.mapOf` is indexed by `keyOf` strings until generated code first gives
  it a `KeyFn`, then indexed again once; two entries that collide then are
  refused with a `TypeError`, since nothing says which value Lean would
  keep. Measured: canonical strings per key (`'{"x":1n,"y":2n}'`) cost 166 ms
  for 100k inserts + lookups in a bare `Map`, short ones 96 ms, a numeric
  hash with a generated `eq` 28 ms (a `bigint`-keyed `Map`: 41 ms); the
  generated `ptMap` went from 8× `natMap` to 1.0–1.5×. Argument checks: a
  check function per argument type (`$chk_T`) replaces the top-level-only
  `rt.nat`/`rt.uint` calls. Building path strings per field per call
  (`p + ".x"`) cost more than the checks (firstSku: 64 ns over 7); passing
  the path in two parts joined only on error, a char-code loop instead of
  `isWellFormed` for short strings (20 → 10 ns) and `BigInt.asUintN` instead
  of `1n << BigInt(bits)` (28 → 7 ns) brought a nine-value argument to
  23 ns. Walking list elements is O(n) per call (47 µs for 1000 items),
  which turns a host loop over an O(1) function quadratic, so it is opt-in
  (`rt.setArgChecks("deep")`); a `default: return rt.badTag(…)` in every
  union/enum `switch` makes an unchecked element with a bad tag a named
  error anyway.
- **Go: checking what the host passes in (2026-12-06).** audit/go G10,
  G11, G14, G17, G18, G19. Exported functions now check strings, runes,
  `nil` unions and `Nat53`/`Int53`, nested, and copy slices their result
  may keep; to keep calls inside generated code free of the check, an
  exported function that needs it is a wrapper over an unexported
  implementation, which calls from the same package use. Measured
  (`Tree.full 4 8`, 87,381 nodes, arm64): the check of a tree is 2.4 ms
  (27 ns a node) and allocates nothing, against 2.8 ms for `Tree.depth`
  itself. The first version allocated 4 MB per check: a type switch arm
  returning its binder `v` boxes a new interface value, so the check must
  return the original `x` when nothing changed. gofmt splits a one-line
  function literal that holds another literal or runs past about 100
  characters, so the helpers take `func(T, string) T` and are passed by
  name instead of wrapped in literals. Recursion left on the goroutine's
  stack counts its depth and hops to a new goroutine every 4,096 calls
  (Go's stack overflow is a fatal error, not a panic, and its 1 GB limit is
  per goroutine): about 10% on a wide tree, and on a 20,000-deep path the
  new goroutines' stack growth costs about 70 ns a level against a stack
  already grown; 900,000 levels deep returns Lean's answer in 0.9 s.
  Enums became structs with an unexported tag (the zero value is the first
  constructor): no conversion makes an invalid one, which removes their
  check. Name collisions: an error for a function named like a type would
  have rejected `Examples.RaftKit.audit` and six fixtures, so it is a
  rename (`AuditFn`) with a warning instead, and numbering follows the Lean
  names, not declaration order.
- **Java's boundary with host code (2026-12-06).** Java's types cannot say
  what Lean's do (a `Nat` is a `BigInteger`, a `UInt8` a `long`, any
  reference may be null), so `natFact(-1)` gave `false` for a theorem true
  of every `Nat` (audit/java H4). Checking in the exported function itself
  would make every internal and recursive call pay, and repeat O(n) string
  and list scans; instead an exported function with something to check is
  a public entry that checks and calls the body (`f_unchecked`), and every
  call in generated code is renamed to the body (`splitEntries` in
  Java.lean). Records cannot skip their compact constructor, so those
  checks must stay O(1) on values generated code built: lists leanto built
  are trusted (their elements were checked as they came in), an immutable
  JDK list is checked once and wrapped as one, and strings longer than 32
  units go through a 64-entry identity cache (a record updated in a loop
  passes the same `String` again). Measured with and without the check
  lines on the same generated code: within the noise (a first, shorter run
  suggested +36% on Paxos: JIT variance; best of 25 settles it).
  Lesson: time A/B variants of JVM code with many repetitions, alternating.
  Recursive records (audit D1) now override `equals`/`hashCode`/`toString`
  with one runtime loop over `Rt.Deep.leanto$components()`; equality goes
  through lists, options, pairs, `Except` and maps element by element, so
  it agrees with the JVM's generated methods. Deep JSON: the parser became
  a loop, and the typed codecs, which recurse once per level, run on a
  thread with a 1 GiB stack when the document (or the value being encoded)
  is deeper than 200 levels; 1,000,000 levels fit (measured), 100,000 is
  the default limit (`leanto.maxJsonDepth`). Building the JSON path per
  level made decoding quadratic (a 100,000-deep document ran out of heap):
  `DecodeError` now collects the steps as it unwinds, as Python's does. A
  curried result (`def adder (k : Nat) : Nat → Nat := fun x => …`) is not
  visible in the IR (LCNF has both parameters) nor in the type (`Nat → Nat →
  Nat` either way); it is in the binder names: the elaborator names an
  arrow's binder `a` in the `_internal` macro scope, and a written `fun x`
  keeps `x`, while a definition by pattern matching binds `x✝`. Lower
  records the count (`FnDecl.curried`) for exported functions; only Java
  uses it so far.
- **The corpus is incremental (2026-12-06).** bin/corpus caches every
  step under the SHA-256 of its inputs (corpus/cache.mjs). Measured on 2
  cores (aarch64): cold, as 4 sequential shards, 596+592+636+634 s; warm
  with nothing changed 6 s; after a docs-only change 8 s; after a change to
  one backend's output (Ruby's header comment) 619 s, of which ~42 s rebuild
  leanto and most of the rest is regenerating all six languages for 170
  tasks (`leanto gen` is ~0.85 s, nearly all of it importing the
  environment): only the 161 Ruby verdicts reran. `--no-cache` took 2791 s.
  The cold-sharded-merged, warm, `--no-cache` and post-backend-change
  results.json are identical apart from timings and the commit field, and
  match the committed v0.3.0 results. Two things learned: the leanto
  executable rebuilt from the same sources is byte-identical (the gen cache,
  keyed on its bytes, hit after reverting the backend change), so keying on
  the executable instead of on its sources costs nothing; and the cost floor
  for any leanto change is the regeneration (~1200 gen runs), not the
  checkers, so a one-backend rerun needs shards or more cores to get well
  under 10 minutes.
- **Arrays in map values (2026-12-06): measured, not done.** The idea
  (samples/TypeScript FRICTION #6): `m[k]?` lends the array of a map value
  owned with its map, the matching `m.insert k …` takes it back, anything
  else revokes, so `{ rs with bookings := rs.bookings.push b }` inserted
  back under `k` would push in place. Its upper bound on the sample was
  measured first, by changing the sample's `List` bookings to an `Array`
  (`push` on request) and hand-patching a scratch copy of the generated
  `step` to push in place (all the change could do there: confirm and
  cancel still `filter`/`map` the room's bookings, and every request scans
  them, `clashes`). Best of 5, µs per event over 10k / 40k events in 20
  rooms, two runs: `List` as written 8.9–13.7 / 5.9–6.6; `Array`, copying
  9.7–12.0 / 6.1–7.5; `Array`, in place 7.3–10.3 / 6.5–7.4. The
  differences are within run-to-run noise, and the sample as written
  (`List`, `b :: bs`) gets nothing from it; its per-event cost is O(room)
  whatever the push costs. Not worth the soundness rules (a lend is only
  safe on paths where nothing else reads the map before the insert; the
  sample's rejections return `s` itself inside the same arm), so it was not
  built. Fixtures/MapValues.lean stays as must-not-alias coverage in all six
  languages (the old value's array, the old map, the value grown under
  another key, one value under two keys), for whoever tries it next.
- **Consuming entry points: arguments not consumed, and every language
  (2026-12-06).** The consuming variant owned every array of *every*
  argument (so that a passed-through array stays owned), but the host
  promises only the consumed ones: `carry (s t : Log) := (step s, t)`
  returned the host's `t` as an owned part of `carryConsume`'s result,
  and passing that result to a consuming function in turn (which the guide
  allows) changed the array the host still held in `t`
  (Fixtures/HostStepDup.lean; TS and Go tests fail before the fix with
  `held.log` = `[9, 2]`). `fullKey` now owns every array of the consumed
  arguments only. The other shapes of one array in two places of a result
  (`(s', s'.log)`, `(s', s')`, `{ a := xs, b := xs }`) were copied
  already: an occurrence count above one never moves ownership. Second
  part: `hostConsume` in Ruby, Python and Java (samples/Java FRICTION #5,
  samples/Ruby #1). Host arrays there may not be updatable (a frozen Ruby
  array, a Python tuple, `List.of`), so the runtimes' `*_owned` updates copy
  such an array once, at its first update, and update the copy from then
  on; a Java list that is not `Rt.Owned` (or a plain `ArrayList`) and a Ruby
  array that is not frozen are updated in place, as the promise allows.
  Python's owned arrays are `Owned` lists that must never reach anything
  that does not own them, so the consuming wrapper's `consume_ret` changes
  each result array's class in place to `Held` (O(1); both classes have no
  slots), a list that compares, hashes, orders and concatenates as its
  tuple; `ck_tuple` accepts it without walking it (generated code made
  every element), so a `Held` array passed back is O(1) to check. Python
  also needed the per-`return` copy (`copyRet`) without its freezes, or
  `stepReset`'s constant branch made every call copy. The hidden copying
  variant is now `step_consuming`: `step_consume`, its old name, is the
  entry point's in Ruby and Python. Dev checks: Ruby has an identity
  `ObjectSpace::WeakMap`, so it gets TS's `LEANTO_DEV=1` check; Java's
  records compare by value (a `WeakHashMap` would call two equal states one)
  and Python's slotted dataclasses and tuples cannot be weakly referenced,
  so neither has one. The FRICTION #5 loop (`s = step(s, e)`, a pushed
  `Log`), best of 3, 10k / 20k / 40k events: Java `step` 148 / 601 /
  1,989 ms, `stepConsume` 0.4 / 0.5 / 0.8 ms; Ruby 42 / 128 / 466 ms vs
  11 / 23 / 47 ms; Python 190 / 787 / 3,436 ms vs 13 / 27 / 67 ms.
- **Consuming entry points for host-driven state machines (2026-12-06).**
  A host loop `s = step(s, e)` was quadratic in TypeScript (TS audit #10:
  17 / 46 / 584 / 2,875 ms at 4k / 8k / 16k / 32k events), since an exported
  function owns nothing on entry. With `hostConsume` (TypeScript only),
  Own.lean also roots, for each exported function whose `consumes` is not
  empty, the variant with *every* array of every argument owned (not only
  the consumed ones: then a passed-through array stays owned in the result),
  and TS exports it behind `stepConsume`: 0.22 / 0.40 / 0.79 / 1.49 ms.
  Lesson: an owned variant's result is not necessarily owned everywhere (a
  constant's array, one array in two fields), and a host chaining consuming
  calls needs it to be. Copying the unowned places in the wrapper is
  correct but copies on *every* call when only one branch returns a
  constant (`stepReset`, its `0` event), since the summary is the
  intersection over all `return`s; so the variant is analysed once more
  with `copyRet`, which copies at each `return` only what that return does
  not own, and becomes a hidden function of its own (`stepReset_consuming`)
  only when that changes it. A development build's reuse check
  (`LEANTO_DEV=1`) marks consumed arguments in a `WeakSet`; two traps: an
  argument returned unchanged (`if e == 0 then s`, also inside a pair) is
  the caller's again, so the result and its argument-typed places
  (`placesOfType`) are unmarked; and an array argument updated in place and
  returned is the same object as the stale reference, so the dev build
  hands the function a copy. Under `LEANTO_DEV=1` the loop is still linear
  for structure states (1.9 / 4.8 / 8.6 / 16.8 ms).
- **Generated maps and Node's deep equality (2026-12-06).** A `PMap` kept
  its entries in private fields, so `assert.deepStrictEqual` saw two
  objects with no own properties and called any two maps equal (TS audit
  #6). `extends Map` is unsound here: an update hands the newest version
  the `Map` and leaves old versions undo notes, so an old version's own
  `Map` storage would hold newer entries (`structuredClone` would copy
  them) unless every update copied. What Node's deep equality reads is own
  enumerable properties, and a getter on each instance costs about 200 ns
  per map version (`Object.defineProperty`, or an object literal with a
  getter: 600 ns), doubling `mapInsert`. A `Proxy` created in the
  constructor and stored in a plain field (`contents`) costs about 20 ns:
  its `ownKeys`/`get` traps produce `entries`, a host `Map` of the
  version's entries, only when something reads it. Node then compares two
  maps entry by entry, order-insensitive, object keys by value, old
  versions included, and `structuredClone` throws `DataCloneError` (a
  `Proxy` cannot be cloned) instead of returning `{}`. Measured with 100k
  `mapInsert`s (median of 5): overwriting 10 keys 23.8 → 25.8 ms, a
  growing map 68 → 82 ms (noisy: 71–94), lookups unchanged.
- **Go arithmetic core proved against Lean (2026-12-12).** `Correctness/Runtime/Go.lean`
  models the dual small/big representation of `Nat` and `Int` in
  `runtime/go/rt/rt.go` (quoted verbatim, checked by tests/correctness/run.sh)
  and proves each operation keeps its representation invariant and denotes
  Lean's primitive: add, truncating sub, mul, `/` and `%` (b = 0 gives 0 and
  a), pow, shifts, comparisons, Int `/` and `%` (Lean's are Euclidean, `ediv`
  and `emod`, not Go's truncating ones), `UDiv`/`UMod`, and the int64
  `SDiv`/`SMod`/`SintOfNat`/`SintOfInt`. Host behaviour is trusted only as the
  `-- model:` definitions in `HostGoSpec.lean` and `HostGoBig.lean`.
  Finding: `Nat.Shr` (rt.go:549-551) returns 0 for any shift count above
  2^32-1, whatever the value; Lean's `n >>> m` is `n / 2^m`, which differs
  when n has more than 2^32 bits (`natShr_divergence`). Not fixed here.
  Lean 4.36 core only, no Mathlib: `norm_num` and `split_ifs` are not
  available; `omega` and `decide` cover most goals, and a literal such as
  `2^(2^32+10)` must never be evaluated by the kernel (state the claim for
  every exponent, then rewrite with `Nat.pow_div`).
- **TypeScript and Java arithmetic cores against Lean (2026-12-12).** M4 of
  proposals/proofs-0.8.md: `Correctness/Runtime/TS.lean` and `Java.lean`
  prove, over a model of the host, that each quoted runtime function equals
  the Lean primitive it implements. Covered: `Nat`/`Int` subtraction, division
  and remainder; `Nat53`/`Int53` saturation (TS via a `Binary64` model with
  rounding clauses; Java via `multiplyHigh`-based overflow checks); `UInt8`,
  `UInt32`, `UInt64` division and remainder; and the `IntN` (8/16/32/64)
  division, remainder, absolute value, multiplication, minimum, shift count,
  conversions and sign-extension wraps. No runtime function disagreed with
  Lean on any input the proofs cover. Host behaviour (bigint, `number`,
  `long`, narrowing) is a stated `H`/`J` clause in `HostTS.lean` and
  `HostJava.lean`, cited to ECMAScript / JLS / javadoc, not proved. Not
  covered: `sintPow` (both runtimes) and the `Int8` `Int8.toInt`-level
  bridge. Every quoted function is copied verbatim from its runtime file and
  `tests/correctness/run.sh` checks each quote is still present.
- **Nat.Shr fixed for large shift counts (2026-12-13).** rt.go's `Nat.Shr`
  returned 0 for any shift count above 2^32-1, whatever the value; Lean's
  `n >>> m` is `n / 2^m`, which is not 0 for a value of more than 2^32 bits.
  The guard now is the value's bit length: a count at least `BitLen` gives 0,
  and a shorter count shifts (`BitLen` is an int, so a big count is above it).
  `natShr_correct` proves this for every input, with the one hypothesis that a
  big value's bit length is below 2^63. The old divergence (`natShr_divergence`)
  is replaced by that theorem. A Go unit test (tests/go/natshr_test.go) pins the
  feasible boundary; the divergence itself needs a 512 MiB value.
- **IntN pow and width bridges closed (2026-12-13).** The two gaps in the
  2026-12-12 entry are now proved. `sintPow` in TS and Java equals
  `(BitVec.ofInt w a ^ n).toInt` for `w` in {8, 16, 32, 64}, by induction on
  the loop (`sintPowLoop_window`, `sintPowLoop_bv`; `pow_double` for the
  square). Lean's `IntN.pow` recurses on `n` and is not definitionally
  `BitVec` pow, so each width proves `(a ^ n).toBitVec = a.toBitVec ^ n`
  first. `Correctness/Runtime/IntN.lean` states, for each of `Int8`, `Int16`,
  `Int32`, `Int64`, the Lean result's `toInt` equal to the runtime function
  applied to `a.toInt`: div, mod, mul, abs, pow for TS and Java, and
  ofInt, ofNat for Java (TS has no runtime function for those). All
  instances rest on the same BitVec-generic lemmas, which cite the
  `sint*_correct` theorems of `TS.lean` and `Java.lean`. Still not covered:
  `sintShift` at the `Int8` level (`a <<< b`), and `toNat`.

## 2026-12-17: the small core in the package, and what its first users found

`leanto-small gen` (Leanto/Small/Gen.lean) is beside `leanto gen`. One
translation and one proof serve six languages: Lean's kernel checks, for each
function it writes, that the code's evaluation is the Lean function's value.

**Assumed, not proved.** That each language runs the code forms and the
operations as Leanto/Small/JS.lean and the `*Ops.lean` files say; the printers;
the checks of what a host passes in; `jsonTokens` and `jsonQuote`, which are
defined in Lean (Leanto/Small/JsonText.lean) and tested; Go's rt/chars.go,
rt/rt.go and Rust's lists. `Small/<lang>/check.sh` compares the operations and
the samples with Lean's answers in each language.

**JSON.** With the tokens in Lean too, Python and Ruby were 10 to 95 times
slower than the first compiler's codecs; with two native operations, joins in
pairs and no copies, 5 to 8 times on 1.2 MB, TypeScript 2.6 times. Go, Java and
Rust are not measured.

**Found by trying it on real rules** (13,000 host runs agreed with Lean):
- Go had no place for the text of an `Int` in JSON: the part to name first was
  behind an instance (Small/Fixtures/NegativeJson.lean).
- `gen` of a second module into the same `--out` removed the first one's files.
  The manifest now names each file's modules. A type that two modules use is
  still written twice.
- A type called `Copy` was refused in Rust (Small/Fixtures/Names.lean has 58
  such names).
- `gen` took minutes when a `do` step was a search in a table (the step was run
  to see whether it fails), and never ended when two long functions were
  compared to share a helper.
- pyright never finished on one loop whose branches narrow three variables.

**Found by the full suite.** A class named `Leanto.Key` took the name of a
user's own `Key` after `open Leanto`; it is protected (Small/Fixtures/OwnKey.lean).
Not fixed: the first compiler's Rust for `-128 ≤ v` of an `Int` is
`Int::from(-128) <= *v`, which is right but fails clippy's `cmp_owned`.

**Open.** `toUpper`/`toLower` and `<=` on strings in a sort are refused with
errors that do not say what to write instead; `Nat53` is a structure in the
output, not a plain number; numbers in JSON are strings of digits only; the Go
output is about 1.5 times slower than the first compiler's.

## 2026-12-12: the unrecursion loop, machine side (partial)

`Correctness/Passes/UnrecurseLoop.lean` models the loop `Leanto.IR.unrecurse`
builds for a non-tail self-recursive function of one site and one saved
variable (shape `Lin`: body `if c then return b else return op(pre ++ [f args]
++ post)`), and proves the machine half against the total IR evaluator:
`unwind_runs` (the unwinding loop applies any stack of saved frames in order),
`machine_base`, `machine_step`, and `machine_runs` (a derivation `Lin.Spec`
of the recursion makes the loop return a value whose coercion is the
recursion's result, at some fuel and depth). Fuel and depth are carried by
`Runs`. Axioms: propext, Classical.choice, Quot.sound only.

Not proved: (O), that a successful run of the original function yields a
`Lin.Spec` derivation (needs inversion of the body and purity of `c`, `b`,
`args`, `pre`, `post`; the inversions `callFn_inv`, `runBody_inv`, `if_inv`,
`call_inv` are in place); the final program-level statement; cursorize and
the placeholder rename; several sites, several saved variables, match arms;
the converse. Purity of the expressions (`PureE`, `PureOp`) is a hypothesis,
not proved of primitives. The template was compared with the real pass output
on one function (`triangle`) only. Possible precondition gap, not
confirmed as a bug: the pass excludes a top-level `loop` in the body, but a
nested one is not obviously excluded.
- **Machine is total; its stack discipline is proved, the pass is not (2026-12-12).** M3 of proposals/proofs-0.8.md, last pass. `Leanto/Machine.lean` had 16 `partial def`s and a `while`; all are now structural recursion on the syntax (`callsExpr`, `pathCalls`, `hoist`, `normalize`, `reads*`, `targets*`, `assignedAfter`, `viaDepth`, `dropDeclares`), except two that are not recursion on a tree: `gen` takes a fuel `blockSize body + 1` (each step takes a statement apart, or moves the code after a branch into the branch, which is smaller than both together) and fails the group (`ok := false`, group left as it was) when it runs out, and the continuation states are generated at most `contFuel = 100000` at a time and fail the same way; `fresh` is `firstFree` with the bound `used.size + reserved.length + 1`, exact by `cursor_name_exact` (Correctness/Passes/Unrecurse.lean, which this branch merges from proofs-m3-unrecurse for the total IR helpers). The dispatch chain is named `dispatchOf` so a proof can state it. Neither fuel can be reached by a body that terminates in the old code unless it has 100000 continuations; `blockSize` is not proved to be enough (not proved, checked by the byte-identical run). **Proved** (Correctness/Passes/Machine*.lean, against the total evaluator, under `DepthMono`, which `MachineMono.lean` derives from `Correctness.Eval.Fuel` and its `ProbeZero`): (1) `MachineEval`: big-step runs `RunE/RunS/RunB/RunScoped/RunLoop` with the introduction rules the glue needs (`let`, `var`, one-target `assign`, `if`, `return`, `continue`, blocks, scopes, loop trips, primitives of arity 0 to 2), exact in fuel. (2) `MachineStack`: `run_push`, `run_pop`; `run_pushes`, `run_pops`, and `args_roundtrip`: pushing a call's arguments in order on the stack variables of their types and popping the parameters in reverse binds each parameter to its coerced argument and leaves every stack and every other variable as it was, whatever types share a stack (the invariant the module doc calls "strict nesting"); `run_jump` (pushes, `pc := g`, `continue`); `run_back` (push the result, `pc := top frames`, pop `frames`, `continue`); `run_ret_empty` (`if frames is empty then return v else …` returns `v`). The GM side: `Machine.push`/`pop` emit exactly `pushStmt`/`popStmts` with one name per type (`push_run`, `pop_run`, `mapM_push_run`, `jump_run`), under `hrefl`, that `Ty`'s derived `==` is reflexive (`deriving ReflBEq` does not support nested inductives; not proved here). (3) `MachineLoop`: `dispatchOf` is the `if pc == k` chain (`dispatchOf_eq`); `run_chain` runs state `j` after `min (j+1) (n-1)` ticks of `if`; `TripAt`, `loop_ret`, `loop_cont`: a trip that returns ends the loop with the value, a trip that continues starts the next from the environment it left with the state's bindings dropped. **Not proved:** that `Machine.transform` preserves meaning for any function. What is missing is the induction that relates a trip's code (a copy of the body after a call, renamed by `freshCopy`, with `saved` locals popped into fresh names) to the rest of the pending call in the plain evaluation: the frame-and-stack invariant itself (what `frames`, the type stacks and `pc` hold at each trip, in terms of the pending calls of the recursive evaluation), `renameBlock`'s semantics (an injective rename of locals commutes with `execStmtD`), `gen`'s output on a body (it is the body with calls replaced by jumps, as a function of the state monad's name table), and the hybrid layer (`viaDepth`: `f.rec` and `f.loop` agree with `f`). Also not proved: the evaluator is not parametric in the program (`evalPrim` takes the closure callback and reads layouts), so a congruence "replacing the bodies of a group preserves the meaning of everything that calls it" is a separate piece of work. Coverage: of 36 loops the pass makes in the TypeScript fixtures (32 with `frames` and a `.rec` partner, 4 tail-only), none is proved end to end; the glue lemmas apply to all. **Hypotheses:** argument expressions are state-free (`PureR`: they compute and allocate no map); a parameter's declared type does not change its argument (`coerce`, kept in `bindsOf`); stack variables are not parameters; `pc` is below `2^53 - 1`. **Byte-identical:** `bin/gen-diff origin/main` prints "generated code is byte-identical (1193 files)". Checks: `bin/dev --dev lake build Correctness` and `bin/dev lake build` succeed; `bash tests/correctness/run.sh` passes.
- **Rust backend: function bodies go IR → tree → text, and a checked tree evaluates as its IR (2026-12-12).**
  Link 3 of the end-to-end proofs, for Rust. `Leanto/Backend/RustAst.lean` is an AST for the
  Rust leanto emits in function bodies, with a printer; `Leanto/Backend/Rust.lean` builds one
  tree per body (`bStmts`, beside the old `block`), and `RustCheck.lean`'s `chkFn` compares
  the tree with the IR. A body is printed from its tree only when `chkFn` accepts it and the
  printed text is exactly what `block` printed, so the output is byte-identical by
  construction (`bin/gen-diff origin/main`). `Correctness/Target/Rust/Sem.lean` gives the
  trees a value semantics in lockstep with `Leanto/IR/Eval.lean` (clone, borrow and move
  denote the value; `x += k` and the in-place array/list primitives denote the functional
  update; rustc's borrow checker is trusted to reject invalid moves) and
  `Correctness/Target/Rust/Check.lean` proves `rust_eval_eq_ir`: for a program in which every
  translated function has a tree that `chkFn` accepts, calling it in the Rust semantics gives
  the IR evaluator's result, for every fuel and every argument list. The checker is the only
  trusted-by-construction piece besides the builder being free to be wrong: a wrong tree is
  rejected, never emitted. What the theorem does not cover: (1) the spelling table, `Form`
  (which Rust text a primitive prints as) is trusted and checked by tests, not proved: the
  `syn` parse-back (`tests/rs-ast`, rs lane) parses the printed text and compares each body
  with the tree it was printed from (564 bodies, 0 differ; a deliberately wrong log fails),
  and `leanto-ir-eval --rust-ast` runs the conformance vectors through the Rust-tree
  semantics (507 functions as trees, 9411 cases, all agree with Lean; stubbing the tree path
  fails cases); the compiled crate's own `cargo test` is what ties the spelling to rustc's
  meaning. (2) The theorem is relative to the Rust *prepared* IR: `normB`, `inlineProjections`,
  `rebuildNullary`, `nameTemps`, `hoistB`, `uniqueLocals`, `markRecursionOnly`, `liveBlock`
  and the rs-only passes `eraseOptionBoxes`, `dropUnitLets`, `dropEmptyMatches`, `tailLoops`
  are not proved here (523 of the 564 accepted bodies are the original IR unchanged, 41 are
  the prepared one). (3) `&keep`/`&lam` ownership annotations must be absent from the checked
  body or erased (`eraseB`); the theorem takes `eraseB body = body`.
  **Own and InPlace are not run for Rust** (`Leanto/Cli.lean`, where `langCode == "rs"` skips
  both): Rust's by-value arguments and `Arc::make_mut` do the uniqueness work in the runtime,
  so there is no Own/InPlace rewrite to prove for this target, and nothing here proves them
  for the other languages. For Rust the ownership model is the erasure of `&keep`/`&lam`
  plus "clone and move denote the value"; that erasure is a definition in the checker, not a
  theorem about the Own pass. **Coverage** over Fixtures (1635 functions through the
  CLI path, `--borrow-params`): 564 accepted (34%); refused, by reason: join points and
  matches 233, closures 148, `list_foldl` 70, signed fixed-width primitives 68, `list_map` 44,
  `n53_eq` 34, `map_empty` 30, apply/lambda 22, `panic_unless` 19, `..base` structure updates 19,
  boxed fields 15, and a tail of single primitives. 0 trees rejected by the checker, 0 text
  mismatches. Join points/matches and closures (the biggest refusals) need a denotation of
  `Val.fn` and of `declare`/jump that the evaluator in lockstep does not have yet.
- **Rust trees, second pass: lazy `&&`/`||`, `match` on a user type, 37 more primitives, and what Own and InPlace mean for Rust (2026-12-12).**
  After merging `integration-0.8` (lazy `bool_and`/`bool_or` in `Leanto/IR/Eval.lean`) `Check.lean` no longer
  built: the Rust evaluator (`Sem.lean`) evaluated both operands. It now short-circuits like the IR evaluator
  (Rust's `&&`/`||` are lazy), and the primitive case of `E_step` splits the two lazy operators from the rest
  (`evalExprD_prim_gen`, `evalRE_prim_gen`). **New:** `RStmt.match_`/`RArm` (`Leanto/Backend/RustAst.lean`), checked by
  `chkArms` against the IR's arms (same constructor, same binds, related bodies, default present on both or neither),
  evaluated in `Sem.lean` as the IR does (scrutinee, first arm for the constructor, binds, scoped body), and proved
  in `S_step` (`find_rel`: the arm the tree takes is the arm the IR takes; `execStmtD_match`). The builder takes
  only the plain form of `matchExpr` for a user type: a partial match, a default arm after every constructor, an
  unboxed field, and the `matches!` rewrite fall back (4 text mismatches = `matches!`). The builder also covers
  `n53/i53 eq lt le`, `map_empty/size/is_empty/contains/get/get_present/erase/union/inter/diff`, `panic`,
  `panic_unless`, `list_head/last/sum/head_d/contains/take/dropn/drop/range`, `array_get/get_d/extract`,
  `option_is_some/none`, `string_singleton/intercalate/get/is_valid/prev/extract`, `char_val/of_nat`. Two of these
  first printed their arguments in the wrong order and `chkFn` rejected them (`list_take`, `list_dropn`: the IR takes
  `n` first), which is the checker doing its job. `stack_take` (from the Rust-only `tailLoops` pass) is refused: the
  IR evaluator has no meaning for it (`leanto-ir-eval --rust-ast` reported a refused case before that).
  **Coverage** (`LEANTO_RS_AST_LOG`, Fixtures with `--borrow-params`): 540 of 1303 Fixtures functions have a tree
  that `chkFn` accepts and whose text is the old text (41%; 466 before); all modules 686 of 1639 (566 before);
  0 rejected by `chkFn`. Of the accepted, 648 are the original IR and 38 the prepared one. Refused in Fixtures, by first
  reason: closures 129, `list_foldl` 78, `stack_take` 67, signed fixed-width primitives 58, `list_map` 53, join points
  (`declare`) 48, `match` on an option 31, boxed fields 29, `match` on a list 19, `option_get_d` 15, `map_get_d` 12,
  `array_set` 12, a tail of single primitives. Closures need a value for `Val.fn` whose body is a tree (the
  evaluator's closure holds IR); option and list matches are printed as `unwrap_or`, `?`, `.is_empty()` and `[0]` by
  `matchExpr`, which needs a lemma per rewrite; join points are printed as `let x = if …`. **Checks:**
  `bin/dev --dev lake build Correctness.Target.Rust.Check` and `leanto-ir-eval` succeed, `rust_eval_eq_ir` still
  shows only propext, Classical.choice, Quot.sound; `bash tests/correctness/run.sh` reports no sorry/axiom; the `syn`
  parse-back compared 714 bodies, 0 differ; `leanto-ir-eval --rust-ast` ran 625 functions as trees, every case agrees;
  generated Rust for Fixtures and Examples (133 files) is byte-identical to the commit before (`diff -r` of the two
  generations; `bin/gen-diff` could not run: the dev build fails in `Correctness.Passes.UnrecurseLoop` and
  `Correctness.Target.TS.Sim`, which are other branches' files). **Own and InPlace: not proved, and not run for Rust.**
  `Leanto/Cli.lean` skips `Own.run` and `InPlace.inPlace` when the language is Rust, so no Rust output depends on
  them, and the TypeScript/Ruby/Java/Go link proofs are other branches. For Rust the model is: a value is
  immutable; `.clone()`, `&`, a move and `Arc::make_mut` denote the value; `array_push`/`x += k` denote the
  functional update. The uniqueness an in-place update needs (the old value is not used afterwards) is
  enforced by rustc's borrow checker, which is trusted to reject a use after a move: a wrong move is a compile error,
  never a wrong value. That is a stated assumption, not a theorem about leanto's own passes.
- **Lazy `&&`/`||` broke the proofs that read `evalExprD (.prim ..)`; the whole-pass Machine theorem is still open (2026-12-14).** Merging integration-0.8 (the evaluator short-circuits `bool_and`/`bool_or` of two operands) made `evalExprD d env (.prim op args) = args.mapM … >>= evalPrim` false for those two primitives, so every proof that unfolded it by `rfl` failed: MachineEval (3), UnrecurseLoop (5), TS/Sim (1), Rust/Check (1, its tree evaluator `evalRE` had the eager rule). Repair: `Correctness/Eval/PrimEager.lean` proves the equation under `Eager op` (`op` is neither) or an argument count other than 2, and the proofs carry that side condition: `RunE.prim2 hn`; `SimpleOn.prim` has an `Eager op` field and `Lin.WF` an `eager : Eager L.op` field, which is exactly what `Unrecurse.selfCallsExpr` establishes (it refuses a lazy operator with a self call among its operands); TS/Sim derives it from `binOf op = some _`; the Rust tree evaluator now short-circuits as the IR does (Rust's own `&&` does) and its check theorem `rust_eval_eq_ir` is re-proved with the lazy case. `bin/dev --dev lake build Correctness` (205 jobs) and `tests/correctness/run.sh` pass. **Machine, what is stated and what is not.** `MachineGoal.lean` states the stack invariant (`Pend`, `stackOf`, `StackInv`: `frames` holds the pending calls' return states innermost on top, each stack their saved values last pushed first) and the whole-pass statement (`Sim P P'`, with `refl` and `trans`); no theorem says `transform` gives a `P'` with `Sim P P'`. Not proved, in the order they would be needed: (1) `gen` on a body, as a function of the name table (it uses `freshCopy` whenever code after an `if`/`match` with calls is copied into the branches, and `renameBlock`'s semantics is not proved); (2) unwinding `machine` (an `Id.run do` with `for` loops over ranges, a rerun for the tail-only layout) to `[frames, stacks, args, pc, loop dispatch]`; (3) the trip-by-trip simulation against the pending-call list with `StackInv`, whose pieces are the proved `args_roundtrip`, `run_jump`, `run_back`, `run_ret_empty`, `run_chain`; (4) `prepare`'s `normalize` (hoisting calls into locals) as a meaning-preserving rewrite; (5) the hybrid layer; (6) a program-level congruence: `Sim` for a program with some bodies replaced needs every unchanged function to evaluate the same in both (the evaluator is not parametric in the program: `evalPrim` reads `layouts`, `depthBound` reads `nodes`), by induction on depth over all of `evalExprD`/`applyValD`/`callFnD`/`execStmtD`. The smallest class with content, one self tail call (no frames, no `pc`: `jump` is a parameter rebind and `continue`), needs (1), (2), (4) and (6) and not the invariant; I did not start it, because (6) alone is as large as `Correctness/Eval/Fuel.lean`. **Coverage** of what the Machine pass produces in the generated TypeScript (`tests/ts/gen`, 2692 functions): 32 `*_loop` functions, 30 frames machines with `pc` (self non-tail recursion and mutual groups: Tree, BTree, Term/Cmd, Expr/Stmt, Even/Odd, Peano, Value, …) and 2 tail-only single loops (`SquareRoot_loop`, `substrEq_loop`). Proved for none of the 32 end to end; the stack discipline lemmas apply to the 30. The other ~2650 functions are in no group the pass changes; their preservation also depends on (6).

## 2026-12-14: unrecursion, the whole statement for one shape; the lazy `&&` and `||`

`unrecurse_lin` (`Correctness/Passes/UnrecurseLoop.lean`) closes the statement for
the shape `Lin` (one self call, one saved variable, body `if c then return b else
return op(pre ++ [f args] ++ post)`): if `evalCall p f args fuel = ok v`, the
program with `f`'s body replaced by `Lin.coreBody` returns `v` at some fuel.
`orig_spec` is the missing half (a run of the original yields the recursion's
derivation `Lin.Spec`, by induction on the depth index); `machine_runs` is the
other. Axioms: propext, Classical.choice, Quot.sound. Hypotheses, all in
`Lin.WF` and `Lin.Pure`: the expressions `c`, `b`, `args`, `pre`, `post` are
state-free (`PureE`), the operator is (`PureOp`), `op` is not a two-operand
`&&` / `||`, and the arguments are already of the parameter types (binding
coerces; the machine assigns without coercing). The last one is an
assumption about the program, not a theorem about the pass.

`UnrecurseLoopCheck.lean` runs the real pass on two functions of the shape
(call on the right, and on the left) and checks its output is `Lin.coreBody`
statement for statement. That is a test of the pass, not a proof.

Coverage, measured by a temporary trace in `unrecurse` over `Fixtures` (not
committed): the pass rewrites 46 functions. 2 have the shape (`Examples.Money.digits`,
`groupThousands`). 25 bodies are a lone `match`; 19 are a lone `if` of another
form: most have a `let` before the return, which includes `Fixtures.Deep.triangle`
itself (lowering binds the call's arguments first), and nested `if`s. So the
proved class is 2 of 46 functions. Lets before the return, `match` bodies and
several saved variables are the next shapes to prove.

Not proved: the converse (a run of the rewritten function gives a run of the
original), `cursorize` and the placeholder rename (they are no-ops on the shapes
checked, which is not a proof), and that the pass produces `Lin.coreBody` on all
inputs of the shape. `TailLoop.block` and `TailLoop.stmt` stay `partial`: they
belong to `tailLoop` (Rust), not to `unrecurse`, so they are not on this proof's path.

The IR evaluator's lazy `&&` / `||` (integration-0.8) broke four proofs that
unfolded `evalExprD` on a `prim` as strict: `Correctness/Passes/MachineEval`,
`MachineLoop`, `MachineStack`, `Target/TS/Sim`, `Target/Rust/Check`. They now use
`Correctness/Eval/Strict.lean` (`Strict`, `eval_prim_strict`: every primitive but a
two-operand `&&` / `||` is strict). The Rust tree model `evalRE` gained the same lazy cases,
and its checker proof handles them with the IR's.
- **TypeScript runtime: the UTF-8 position functions and string search are proved equal to Lean's (2026-12-12).** Branch `proofs-e2e-ts-runtime`; files `Correctness/Runtime/TSStringPos.lean`, `TSStringFind.lean`, `TSStringFindStr.lean`, each function quoted verbatim in a `/- source: runtime/ts/runtime.ts` block. **Proved** against the IR evaluator's own primitives (`Leanto/IR/EvalPrim.lean`): `strIsValid_correct`, `strGet_correct`, `strPrev_correct`, `strExtract_correct`, `utf8_correct`, `strFind_correct` (forward byte search), `strRevFind_correct`, `strFindStr_correct` (string pattern, via UTF-16 `indexOf`, with the byte-to-unit and unit-to-byte offset loops proved: `unitsOfByte_sum`, `unitBytes_sum`), `strContains_correct` (`String.contains` with a string pattern). **Modelled, trusted** (`-- model:`): a JS string as its UTF-16 units built from Lean `Char`s, `String.prototype.indexOf`/`includes` (ECMA-262), the `utf8Of` cache, TextEncoder as Lean's bytes. **Not proved:** `splitOn`, `strReplace`, the HashMap-derived functions (`mapUnion`, `mapInter`, `mapDiff`, `mapFilter`, `mapAny`, `mapAll`, `setOfList`, `setEq`, `mapOfList`, `mapInsertIfNew`, `mapAlterBoxed`, `mapGetIn`, `mapEmpty`), `hashBig`/`hashMix`/`hashStr`/`keyOf`, `treeMapErase`, the `ck*` argument checks, `consumeArg`/`consumeRet`, `badTag`, `panicUnless`, `unreachable`, and floats (excluded by brief). Of 166 runtime functions the generated TS calls and the runtime defines, about 120 are quoted and proved or modelled in `Correctness/Runtime/`. **No function differing from Lean was found.** Earlier differential spot checks of `splitOn`/`replace` agreed with Lean (by reading, not a proof); an exhaustive Lean-side enumeration was started and abandoned as too slow. Checks: `bin/dev --dev lake build Correctness.Runtime.TSStringFindStr` succeeded; `bash tests/correctness/run.sh`: "85 file(s), no sorry/axiom; 364 quoted runtime source block(s) current". Not run: `bin/test`, `bin/test --stamp` (by instruction).

## 2026-12-12: Rust trees cover 1214 of 1299 Fixtures functions

`chkFn` accepted 540 Fixtures functions at the start of this pass and accepts 1214 now (generated Rust
byte-identical, syn parse-back of 1478 bodies: 0 differ, 1390 functions run as trees in the vector check).
Added to the trees, semantics, checker and proofs: decorations (clone/borrow/deref/recCall), closures
(`lam`, proved by `chkE_toIR`: an accepted tree erases to exactly the IR), calls of function values
(`apply`), join points (`declare` plus an `if`/`match` ending in `assignVal`, written `let x = if …`),
option matches, negated comparisons (`negOf`), and about 60 more primitives. A syn-side whitespace
filter that was wider than Lean's `isWhitespace` hid nothing but produced one false difference (U+0085
inside a string literal); it now matches. Left out (refused, with reasons, in `LEANTO_RS_AST_LOG`):
list matches 33, `..base` updates 8, `uN` comparisons 7, local functions 5, except matches 3,
a returned `let` 3, empty-string comparisons 5, a few primitives; 9 more are `matches!`/`?`/`unwrap_or_default`
rewrites whose printed text differs from the tree's, so they keep the legacy text.
- **TypeScript runtime, second round: `splitOn`, `treeMapErase` and the thin HashMap wrappers proved; `strReplace` and the iterating HashMap functions are not (2026-12-14).** Branch `proofs-e2e-ts-runtime`. **Proved** (`bin/dev --dev lake build` of each module succeeded; `bash tests/correctness/run.sh`: "92 file(s), no sorry/axiom; 402 quoted runtime source block(s) current"): `Correctness/Runtime/TSStringSplit.lean`: `splitAux` (Lean's legacy `String.splitOnAux`, whose state is three byte positions, equals the list-level split `spl`, by induction on a measure; mismatches restart one character after the part start, so partial matches are not lost), `jsSplit_eq` (the ECMA-262 `String.prototype.split` algorithm for a string separator, modelled with `StringIndexOf`, equals `spl` on UTF-16), `splitOn_correct` (`splitOn (enc xs) (enc ps)` is `String.splitOn`, for every string and separator, the empty separator included). `TSTreeMapErase.lean`: `treeMapErase_std` (sorted, `SizeOk`, and `get?` equal to `Std.TreeMap.erase`'s; the `r === m.root ? m : new TreeMap` test does not matter, both branches hold the same tree). `TSHashMapMore.lean`: `mapEmpty_correct`, `mapInsertIfNew_correct` (`HashMap.insertIfNew`), `mapGetIn_correct`, `mapAlterBoxed_correct`, `mapOfList_correct` (`HashMap.ofList`), `setInsertMany_correct` (membership equals `HashSet.insertMany`'s; `setOfList` is its composition with `mapEmpty`). **Modelled, trusted:** `String.prototype.split` is ECMA-262 22.1.3.23 steps 14-19 (repeated `StringIndexOf`), the earlier `indexOf` model, and the host `Map` as a function. **Not proved, and why:** `strReplace` (Lean's `String.replace` folds a generic `ForwardSearcher` over slices; the library has the string pattern's `IsValidSearchFrom` lemmas but none for `replace`, so a proof must redo `Slice`/`Subslice` bookkeeping, as `Split/Basic.lean` does for `split`; the runtime also has a separate empty-pattern branch); `mapFilter`, `mapAll`, `mapAny`, `mapUnion`, `mapInter`, `mapDiff`, `setEq` (they enumerate entries; the `K → Option V` host-`Map` model has no enumeration); `hashBig`, `hashMix`, `hashStr`, `keyOf` (an index for `ValueMap`; correct means "equal keys, equal hash", and `ValueMap` itself is not proved, so proving them alone links to nothing in Lean); `ck*` argument checks, `consumeArg`, `consumeRet`, `badTag`, `panicUnless`, `unreachable` (they only throw or print; no Lean value to equal). **No function differing from Lean was found.** Not run: `bin/test`, `bin/test --stamp` (by instruction).

## 2026-12-14: Rust trees cover 1281 of 1299 Fixtures functions

Second pass over the rejected buckets (1214 → 1281; generated Rust byte-identical, syn parse-back of 1599
bodies 0 differ, 1511 functions run as trees with every vector agreeing). New tree forms: list matches
(printed as `if xs.is_empty() { … } else { let head = …; … }`, the cons arm's binding lines being its
`pre`), option matches that bind nothing (`is_none`), plain except matches, `..base` struct updates
(fields the base supplies keep their IR initialisers, marked by a `..base` spelling the printer skips),
a block ending `let x = e; x` (printed as ending in `e`, the IR keeps both), empty-string comparisons
(`is_empty`), `uN`/`char` against a literal as `u64` (`cmpU`), local functions, string search/replace,
`set_eq`. None of this changed a proof: every form erases to the IR statement or expression it
stands for, so `chkE_toIR`/`chkB_toIR` and `rust_eval_eq_ir` needed only new cases.
Left: 13 accepted trees whose text differs from the legacy rewrite (`matches!`, `?`, `.ok()`,
`unwrap_or_default`, a reordered struct literal), which keep the legacy text, and 5 refused: 3 function
values passed to the runtime that are not closures (`GenericOption.pickMapped`, `GoHost.mapNames`,
`Partial.curry3`), the negation of a literal past `i64` (`Replay.IntN.cases`) and a `uN` compared with a
literal past `u64` (`UIntCompare.huge`).
- **TypeScript runtime, third round: `strReplace`, the entry-iterating map functions and the numeric/string argument checks (2026-12-14).** Branch `proofs-e2e-ts-runtime`. **Proved** (each module builds; `bash tests/correctness/run.sh`: "101 file(s), no sorry/axiom; 450 quoted runtime source block(s) current"): `TSStringReplace.lean`: `strReplace_correct` (`strReplace (enc xs) (enc ps) (enc rs)` is `enc` of `String.replace`, for every string, pattern and replacement, the empty pattern included). It reuses the Rust branch's `RustStrReplace.replace_nonempty`/`replace_empty` (Lean's `String.replace` as a list-level split and join, merged from main) and links that split (`spGo`) to this branch's `spl` (`spGo_eq_spl`), then `splitOn_correct`; the empty-pattern branch goes through the string iterator model (`decodeCP`). `TSHashMapIter.lean` (model: iterating a host `Map` visits each entry once, in some order, `Enum`; no result depends on the order, `enum_perm`): `mapAny_correct`, `mapAll_correct` (`any`/`all` over `Std.HashMap.toList`), `mapUnion_correct` (the entries of `b` set over `a` are `a.insertMany b.toList`), `mapFilter_correct`, `mapInter_correct`, `mapDiff_correct` (`Std.HashMap.filter`), `setEq_correct` (same size and every element of `a` in `b`). `TSChecks.lean`: `wf_iff` (the loop `wellFormed` runs accepts exactly the units that are `enc xs` for a character list, so `ckStr`'s accepted strings are Lean `String`s: this is the assumption the string proofs began with), `ckNat_iff`, `ckFin_iff`, `ckInt_iff`, `ckUint_iff`, `ckSint_iff` (`BigInt.asUintN`/`asIntN` modelled by ECMA-262; accepted exactly `0 ≤ v < 2^bits` and `-2^(bits-1) ≤ v < 2^(bits-1)`), `ckN53_iff`. **Modelled, trusted:** host `Map` iteration (above), `BigInt.asUintN`/`asIntN`, `Number.isSafeInteger`, the host `isWellFormed` for strings over 64 units. **Not proved:** `hashBig`/`hashMix`/`hashStr`/`keyOf` and `ValueMap` (an index whose only claim is equal keys, equal hashes; no Lean value to equal); the structural checks `ckObj`, `ckArr`, `ckPair`, `ckExcept`, `ckFn`, `ckMap`, `ckTreeMap`, `ckChar` (they test shapes of host objects, which this model does not have), `ckFloat` (floats are excluded); `consumeArg`/`consumeRet` (development-mode bookkeeping); `badTag`, `unreachable`, `panicUnless` (they throw or print). **No function differing from Lean was found.** Not run: `bin/test`, `bin/test --stamp` (by instruction).
- **TypeScript runtime, fourth round: the shape checks, string checks, hash functions and effect helpers (2026-12-14).** Branch `proofs-e2e-ts-runtime`. **Proved** (modules build; `bash tests/correctness/run.sh`: "104 file(s), no sorry/axiom; 471 quoted runtime source block(s) current"): `TSChecksShape.lean`: `ckBool_iff`, `ckUnit_iff`, `ckFn_iff`, `ckObj_iff`, `ckArr_iff`, `ckPair_iff`, `ckExcept_iff`, `ckMap_iff`, `ckTreeMap_iff` (each accepts exactly the host values that stand for its Lean type, over a trusted model of `typeof`/`Array.isArray`/`instanceof`/`Object.hasOwn`), `ckStr_iff` (the accepted strings are exactly `enc xs`), `ckChar_iff` (exactly `enc [c]`). `TSHash.lean`: `hashStr_fnv` (`hashStr` is 32-bit FNV-1a on the UTF-16 units: the standard algorithm), `hashMix_bv` (the wrapping 32-bit expression `(h ^ h >>> 15) * 0x2c1b3c6d + x`), `hashBig_int32` (an int32 key hashes to itself), and `hashStr_range`/`hashMix_range`/`hashBig_range` (results are int32; `hashStr "" ` is the unsigned offset basis `0x811c9dc5`, a number outside int32, which is harmless since a hash is only compared). `TSEffects.lean`: `panicUnless_spec` (returns the value, prints exactly when `ok` fails), `unreachable_throws`, `badTag_throws`, `consumeArg_value`, `consumeRet_value` (value-preserving; development-mode bookkeeping only). `mapInter`/`mapDiff` gained source quotes (their theorems were already in `TSHashMapIter.lean`). **Not proved:** `keyOf` and `ValueMap` (the `keyOf` string index would need a model of `JSON.stringify` and its injectivity, and the hash-table index of `ValueMap` is not modelled); `ckFloat` and all `float*` (excluded); the `TreeMap` class itself (its `size` getter and iterator are covered by `tree_size_std` and `treeWalk`'s theorems; the constructor holds a root and a comparator). **No function differing from Lean was found.** Not run: `bin/test`, `bin/test --stamp` (by instruction).
- **TypeScript runtime, fifth round and final list: `ValueMap`, `keyOf`, and every runtime function the generated TS calls (2026-12-15).** Branch `proofs-e2e-ts-runtime`; each module builds; `bash tests/correctness/run.sh`: "106 file(s), no sorry/axiom; 476 quoted runtime source block(s) current". **New, proved.** `TSValueMap.lean` (a `ValueMap` with a `KeyFn`; model: `St` = the base map's entries plus the hash index, `Inv` = base keys pairwise not `eq` and each hash chain a permutation of the base entries with that hash; assumes `Lawful`, `eq` an equivalence with `eq a b → hash a = hash b`): `find_lookup` (`#find`'s chain walk finds exactly the entry the abstract map holds for `k`), `set_lookup`/`set_inv`, `delete_lookup`/`delete_inv`, `empty_inv`, `koKF_lawful` (the no-`KeyFn` path indexed by `keyOf` is the same table with `keyOf` as hash and equality of `keyOf`s as `eq`), `adoptLoop_spec`/`adopt_inv` (`adopt` ends with the invariant for the new `KeyFn`, or throws exactly when two stored keys are `eq`). `TSKeyOf.lean`: `keyU_inj` (`keyOf a = keyOf b` implies `a = b`) for bigints, strings, booleans, `undefined`, integer numbers, `null` and arrays, nested to any depth, from `keyU_prefix` (each encoding is prefix-free before a `,` or `]`); the pieces are `esc_prefix`/`jbody_prefix` (the JSON string body is determined by its text up to the closing quote) and `decZ_prefix`. **Modelled, trusted:** `JSON.stringify` of a string as ECMA-262 `QuoteJSONString` (`esc`: `"`, `\`, `\b \t \n \f \r`, other controls as `\u00XX`, all else itself; strings are Lean strings, so no lone surrogates), `${v}` of a bigint or an integer-valued number as its decimal digits (`decZ`), and, for `ValueMap`, the base `Map` keyed by object identity as "the entry whose key is `eq` to `k`" (a stored key is always found again by an `eq` key, which is what `#find` guarantees). **Not proved:** the `{…}` branch of `keyOf` (objects: sorted keys; it needs a model of `Object.keys` and string `sort`; the same prefix argument applies but is not done), `keyOf` of a non-integer number (a float: excluded), and `keyOf` of `-0`/`NaN` (floats); the `ValueMap` class text beyond `#find`, `set`, `delete`, `adopt` (constructor, `get`/`has`/`clear`, iteration, which are the base `Map`'s); that the hash functions agree with a type's `eq` (this is a property of each generated `KeyFn`, checked by the generator's tests, not of the runtime).

  **The list.** Method: every name `runtime/ts/runtime.ts` exports that `Leanto/Backend/TS*.lean` mentions: 241 (some are types or classes). **149 are quoted and covered by a theorem** in `Correctness/Runtime/` (file: names):
  - `TS`: addI53 addN53 divI53 divN53 i53 intDiv intMod intNatAbs intToNat modI53 modN53 mulI53 mulN53 n53 natDiv natMod natSub negI53 sintAbs sintDiv sintMod sintPow sintShift sintToNat subI53 subN53
  - `TSChecks`: ckFin ckInt ckN53 ckNat ckSint ckUint. `TSChecksShape`: ckArr ckBool ckChar ckExcept ckFn ckMap ckObj ckPair ckStr ckTreeMap ckUnit
  - `TSEffects`: badTag consumeArg consumeRet panicUnless unreachable. `TSHash`: hashBig hashMix hashStr. `TSKeyOf`: keyOf (scalars and arrays)
  - `TSHashMapApi`: mapAlter mapErase mapGet mapGetBoxed mapGetD mapHas mapInsert mapInsertMany mapModify. `TSHashMapMore`: mapAlterBoxed mapEmpty mapGetIn mapInsertIfNew mapOfList setInsertMany setOfList. `TSHashMapIter`: mapAll mapAny mapDiff mapFilter mapInter mapUnion setEq
  - `TSList`: appendOwned arrayAll arrayAny arrayFilter arrayFoldl arrayGetD arrayModify arraySet eraseIdx eraseIdxBang filterMap filterMapBoxed foldr getBang headD listFindBoxed listHeadBoxed listLastBoxed mapIdx max min optionGetDBoxed optionMap optionMapBoxedBoth optionMapBoxedIn optionMapBoxedOut partition pushOwned range replicate setOwned stackNew stackPop stackPush stackTop zip zipIdx zipWith. `TSSort`: mergeSort
  - `TSString`: charLe charLt charOfNat strLength stringLt. `TSStringFind`: strFind strRevFind. `TSStringFindStr`: strContains strFindStr. `TSStringPos`: strExtract strGet strIsValid strPrev utf8. `TSStringReplace`: strReplace. `TSStringSplit`: splitOn. `TSStringUtf8`: strUtf8Size
  - `TSTreeMapApi`: treeMapAll treeMapAny treeMapFilter treeMapFoldl treeMapGet treeMapGetD treeMapHas treeMapKeys treeMapMaxKey treeMapMinKey treeMapOf treeMapToList treeMapValues treeSetAll treeSetAny treeSetFilter treeSetFoldl. `TSTreeMapErase`: treeMapErase

  **92 are not proved, with reasons:**
  - *Floats, excluded by the brief (17):* ckFloat floatAbs floatAdd floatCeil floatCodec floatDiv floatFloor floatFromBits floatMax floatMin floatMul floatNeg floatOfInt floatOfNat floatOfScientific floatPow floatRound floatSqrt floatSub floatToBits floatToString floatToUint64 apiFloatCodec (and `ApiNumber`).
  - *JSON wire codecs, not Lean functions (about 55):* every `*Codec`, `api*Codec`, `codec`, `decodeEnum`/`decodeField`/`decodeObject`/`decodeTag`/`apiDecode*`, `decodeOutermost`, `encodeOutermost`, `DecodeError`, `WorkflowRecorder`. They define a JSON encoding for an API; the IR evaluator has no JSON semantics to equal, so a proof would need a specification of the encoding, which is a human decision (propose it in `proposals/`).
  - *Conversion entry points (4):* `int`, `nat`, `uint`, `str` (JS value to Lean value at the API boundary: `nat n` is `int n` checked non-negative, `str` rejects lone surrogates, `uint` a range check). Not stated; their range and surrogate tests are the ones `ckNat_iff`/`ckUint_iff`/`wf_iff` prove for the generated-code checks, but these are separate functions.
  - *Thin wrappers over proved functions, no theorem of their own (6):* `mapOf` (`mapInsertMany` of `mapEmpty`), `treeMapEmpty`, `treeMapInsert` (`treeInsert` of the root), `treeSetOf`, `TreeMap` (the class holds a root and a comparator; its `size` and iteration are covered through `TSTreeMap`).
  - *Version and mode switches (3):* `VERSION`, `requireVersion`, `setArgChecks`: a constant, a string comparison that throws, a flag; no Lean value to equal.
  - *Partial:* `keyOf` (objects and floats, above) and `ValueMap` (the class text beyond four methods, above).

  **No function differing from Lean was found.** Not run: `bin/test`, `bin/test --stamp` (by instruction).

## 2026-12-16: mypy drops the narrowing of a part of a reassigned variable

In a `while True` body, `if x[1] is None: x = x[1]; continue`, then `if x[1][0] != 34: x = x[1]; continue`,
then `x = x[1][1]` fails `mypy --strict` ("not indexable"): two tests of a part whose variable a branch
reassigns lose the part's narrowing. One such test with the part used after it is fine, and so is the same
code with `n = x[1]` named first. `Small/PyPrint.lean` (`parted`) now names a tested part (`a[1]`, `a[0]`) when
the code in the branches changes its variable and uses the part again. Of 35 generated Python modules, 4 changed
(`CorpusHard.Text.Csv`, `CorpusHard.Text.Expr`, `Examples.Consent`, `Examples.Paxos`), each by a line `head = a[0]` or
`tail = a2[1]` and its uses. Not understood: why exactly one test is fine and two are not (a guess: the
binder's merge at `continue` in a loop).

## 2026-12-17: removing the old compiler

`leanto gen` is now the small core alone; Leanto/Lower*, the IR, the six old
backends, Fixtures/, Correctness/, demo/ and the old test trees are deleted.
runtime/ stays: Leanto/Runtime quotes it, and tests/runtime-quotes checks the
quotes. What moving the tests over found:

- The new Go printer was not gofmt-clean. gofmt leaves out the spaces around
  some binary operators: those in an argument of a call with more than one
  argument (`f("a"+b, c)`), and the tighter operator where precedences mix
  (`s*k + c`). It also rewrites bulleted lists in doc comments. The Go lane
  ran `gofmt -w`, which fixed the output before checking it, so only billing
  (which runs `gofmt -l`) showed it. The printer now marks operators,
  argument lists, parentheses and composite literals while it writes, and
  applies go/printer's rule (`cutoff`, `walkBinary`) to the whole file; the
  lanes fail on any gofmt difference. The other printers share `paren` with
  Go, so the marked version is Go's own (`gparen`): the first try leaked
  markers into Ruby.
- `include_str` does not make Lake rebuild a module when the included file
  changes: a changed template in templates/ is not in leanto until
  Leanto/Scaffold.lean is rebuilt.
- The new compiler does not translate `Array.sum` (it is a `foldr`), and does
  not treat `Nat53` as a plain number; the init template uses `foldl` and
  `Nat`.
- Not carried over, for now: consent's `leanto vectors` decision tests, the
  contract and explore-record end-to-end tests (tests/contract), the demo
  site, fuzzing, the corpus measurement, the Kani proofs of the old Rust
  runtime, and the API snapshots. The release scripts (bin/release,
  release.yml, verify-release) still call the deleted bin/gen and are to be
  rewritten for 0.8.

## 2026-12-17: where a gen's time goes, and sharing it between languages

Measured with `SMALL_TIME=<file>` on billing (49 roots, 331 functions with
what they call), Go: translation 0.3 s, printing under 0.1 s, the proof
from Lean to the core 63 s, the kernel's check that the whole program
translates to the language (`hasJS`, by `Eq.refl`) 47 s, and the 89
per-function theorems 15 s (about 170 ms each). So 90% of a gen was the
core proof and `hasJS`, and every language did both again.

Neither depends on the language as such: the core translation and its
proof depend only on whether the language has expression forms (Go has
not), and `hasJS` only on the printer's configuration (TypeScript, Ruby,
Python and Java share `TS.cfgOf`). `leanto gen` now takes several
`--to/--out` pairs and does each once per group. All six of billing in
one run: 333 s, against about 750 s for six runs, and the files are byte
for byte the same. The remaining cost is per language: 15 s of theorems
each, plus `hasJS` for Go and Rust (36–42 s each) and the core again for
Go (63 s), which is why billing's run.sh runs Go and Rust as their own
jobs beside the shared one.

Not done yet: why `hasJS` takes 40 s (a guess, unmeasured: name
comparisons as `String` equality in kernel evaluation, and `List.lookup`
over the signatures for each call), and caching proofs across runs (as
declarations in a module's olean, so an unchanged module costs nothing).

Memory, measured the same day: a billing gen peaked at 10 GB, and three side
by side were killed in the 16 GB dev container. It was the kernel's check
that the whole program translates (`hasJS` by `Eq.refl`), whose cache holds
every function's evaluation to the end. It is now proved from chunks of 40
functions (`toJS_isSome_of`, `allOf_of_okUpTo` in ToJSProof.lean): 5.7 GB and
52 s, against 10 GB and 42 s; one function per check was 3 GB but 185 s.
`bin/slot` runs the large gens a few at a time (one slot per 6 GB).

## 2026-12-17: docs and the release cut to what 0.8 ships

docs/ was about 11,000 lines, most of it about the old compiler. Cut to a
short guide, the subset page, one page per language and the release
procedure; deleted design, end-to-end, limitations, costs, examples,
adapters and transcription-examples. Releases ship the binaries only (user
decision: bundled runtimes): no npm/PyPI/RubyGems/crates/JitPack/Go-module
packages, no registry jobs. runtime/ stays, because it is the reference the
runtime models quote (320 `/- source: runtime/…` blocks) and that the small
core's runtimes are checked against word for word; re-pointing those quotes
at Leanto/Small's runtime files would let runtime/ go.

- 2026-12-17 — Plain rerun upgrade (init): a newer `init.sh` rerun on a
  host pinned to an older release tag now rewrites the requirement to
  its own ref and says so (version-compare for tag-vs-tag; any tag pin
  upgrades to a non-tag script ref). Commit/branch/path pins are kept
  with the exact `--ref`/`--leanto-path` command printed. Covered by
  `tests/init/upgrade.sh` (tag plain-rerun and sha-pin cases).
- 2026-12-17 — Spec/proof libraries are detected, not assumed:
  `leanto init` reads the host lakefile (names, glob roots) and scans
  library roots for specs/proofs, falling back to `Specs`/`Proofs`
  (created empty when nothing is found); `--specs`/`--proofs` override
  by library name. Scripts, `bin/logic`, `gen --proofs` and `check`
  all name the detected libraries/directories. Upgrade test covers
  renamed and obscure library names end to end.
- 2026-12-17 — include_str staleness: this Lake version does not
  rebuild a module when a file it embeds changes, and `moreDeps`
  (tried, all embedded files listed) does not feed module traces
  either, so the hand list was reverted. Instead the build lane
  touches each embedding source whose included file is newer than
  its olean (list derived from `include_str` sites, so it cannot
  rot). Bare `lake build` outside `bin/test` can still go stale;
  revisit for 0.9 (e.g. a lakefile.lean custom target).
- 2026-12-17 — Host-shaped boundaries: the elaborated-mirror route was
  tried twice and abandoned for the printed-wrapper fallback (see
  "What is trusted" in docs/guide.md). (1) Hand-built `inductDecl`
  mirrors in Gen (no elicitor): kernel rejected them — `invalid
  occurrence of datatype ... being declared`, missing `....match`
  auxiliaries, `BagHost_match: no argument to do induction on` —
  because manual declarations lack the elaborator-generated matches,
  projections and equation lemmas that pattern matching and the
  translator need. (2) Bounded spike (four probe files) on elaborating
  mirror structures as commands, like deriving `EncodeJson`:
  `Lean.Elab.Command.elabCommand` and `mkState` exist and a
  `Command.Context` can be constructed, but *running* `CommandElabM`
  from leanto's env-based IO pipeline has no off-the-shelf runner —
  the action lands in `EST.Out`/`EIO` plumbing (`CoreM.run` yields
  `Void RealWorld → EST.Out ...`); no runner was found in the probes,
  and threading a `Command.State` through Gen plus generating syntax
  for arbitrary recursive/generic mirrors exceeds the bounded
  attempt. So 0.8 uses printed wrappers + runtime deep conversions
  in each language (TS first, then the rest), converting `List` to
  host arrays and List-containing records to host mirrors at exported
  signatures only; core types and the proved translation are
  untouched, and the conversions are listed as trusted in the guide.
  Revisit for 0.9 with a proper command-elaboration entry point
  (e.g. a `leanto_boundary` command run at scaffold time).

## 2026-12-17: init on real projects (second and third trial runs)

A trial on a real project's two Lean packages found that spec detection
missed libraries declared without `globs` (Lake roots those at their name:
`RwSpec.lean` and `RwSpec/`), and that rerunning init with `--specs` and
`--proofs` reported removing the `Specs`/`Proofs` tables an earlier run had
wrongly added, but never wrote the file. Both fixed, with upgrade-test cases.
The `List`/`Array` recursion refusal also caught bounded `Nat` recursion
(`pow10`, `pow2`), a regression from 0.7: depth there is the argument's
value, so `Nat` is no longer refused (Small/Fixtures/NatRecursion.lean).
Three regressions from 7795a3e8, all caught by tests/init once its first
check was fixed: a fresh `init.sh` exited silently (reading a lakefile that
did not exist yet, under `set -e`); an explicit `--ref` rewrote a pin to a
commit again; the test's own version check still expected the old `ref=`
line. Verified: tests/init/upgrade.sh (all nine cases) and the fixtures lane.
- 2026-12-17 — Callbacks (function-valued parameters) stay refused in
  0.8; design for 0.9, defunctionalisation at the boundary: callbacks
  may appear only as parameters of exported functions. The core
  environment gains `ext : Fin k → List V → V` (one slot per callback
  parameter) and one new core op `callExt i args`; `V` never holds a
  function, so the core language and its proofs are unchanged in
  shape. Translation specialises every helper per exported function
  (the callback's identity is a static index at each use site), so
  no closure conversion is needed; the correctness theorem is
  quantified over every `ext`, with a one-line `callExt` rule.
  Storing, returning or partially applying a callback, and helpers
  mixing callbacks of different exported functions, stay refused.
  Trusted assumption, to document in docs/guide.md when it lands:
  the host callback is pure, total and deterministic, and boundary
  checks (`refuse` on entry) cover what the core assumes.
  Changelog 0.8 tells users to defunctionalise by hand meanwhile.
- 2026-12-17 — Host-shaped boundaries landed in all six languages by
  the printed-wrapper fallback (elaborated mirrors failed, see the
  entry above): core types/fns get `Core`/`Unchecked`/`_core` names,
  exported wrappers convert `List` to host arrays/slices/vecs,
  `Option` to plain nullable, records containing lists to host
  mirrors, and tuples/`Except` elementwise. `Map`/`Set` keep runtime
  types. Lists fixture round-trips per language under the strict
  checkers (tsc, pyright+mypy, ruby -w + RBS sigcheck, go vet,
  cargo check, javac). Conversions are trusted boundary code (guide,
  "What is trusted"), not part of the proved core.

## 2026-12-18: the gen cache

A gen's output depends only on the leanto binary (translator, printers and
the runtimes, compiled in), the toolchain, the imported modules' `.olean`s
and the options; `leanto gen` now keeps a successful proof's output under a
hash of those (`.lake/leanto-gen-cache/`) and a repeat gen writes it again.
Billing to TypeScript: 128 s cold, 1 s warm, byte-identical
(tests/host/gencache.sh checks identity, and that an option, a language or
a module change proves again). Lanes and `bin/logic gen` both get it: an
edit outside the compiler no longer re-proves every app and fixture.
Not cached: `--check` and `--explored`, which read files the key does not
cover. `LEANTO_GEN_CACHE=0` turns it off.

## 2026-12-18: fast tests by default; the boundary wrappers finished

Measured in the dev container: Lake's overhead 0.12 s a call, a printer
edit's rebuild 6 s, a core edit's 10 s; every sample in six languages
regenerates in 10 s with the kernel's checks skipped and about two minutes
with them. The build lane deleted the samples' traces on every run, so every
run re-proved everything. `bin/test` now skips the kernel's checks (the code
is the same), regenerates only what changed and keys each language lane on
the code generated for it; `bin/test --verify` checks every proof and is the
only run that stamps. A full default run: 7.6 min before, about 1 min after.

The gen cache's key missed the specs and proofs (`--proofs`), which the code
does not import: an adopted spec's "proved:" comment came from a stale
entry (tests/init/first-run.sh caught it). The key now covers the project's
built modules and the named proof sources.

The host-shaped boundary (arrays for lists, host copies of records that hold
lists), finished in all six printers:
- Wrapped functions had lost their argument checks in Ruby, Python and
  Java (a negative Nat passed). The wrapper now converts (Ruby and Python
  under `from_host`, which refuses another form with the argument's place),
  then runs the checks every exported function has.
- Rust wrappers take what they do not convert as the core function does
  (borrowed where it only reads), and borrow converted ones too (`&[T]`).
- Converters of an array's, a list's or an option's elements went past the
  mirror check (Paxos and Raft `Node`); generic `Except` is not mirrored in
  Python, Java or Go (billing uses it at 21 types); Python refuses a
  mirrored generic used at two types rather than write one copy for both.
- Host code moves from linked lists to arrays: the harnesses, billing's and
  refund's hosts. A finished run comes back equal, not the same object.

## 2026-12-18: --emit-schema, and names taken from the printers

`leanto gen --emit-schema <file>` replaces what tools used the removed
`dump-ir` for: a JSON description of the generated public interface
(`docs/guide.md`), with the host type grammar, declaration order, and
per-language names for functions, types, fields, variants and JSON codecs.

The names are not re-derived in the schema: each printer's `moduleText` now
returns the public names it computed (Ruby already returned its list), and
`Gen.build` keys them by Lean name through `st.plain` into the gen cache, so
a cache hit writes the schema from the cached names. Type/field/variant
names use the printers' own transforms (`dataTypeName`, `fieldName`,
`safe`, `exported`, `variantName`, …) — the same functions their declarations
use — which is what makes renamed identifiers (`Clone_`, `Range_`, `match_`)
come out right; the test (`tests/genout/schema.sh`) checks every schema name
against a definition pattern in the generated code, so a name the schema
invents or un-renames fails.

Rust's `pass` convention is the wrapper's own decision, factored as
`passKind`/`passConv` next to `copy`/`borrowed` in RustPrint and used by the
wrapper's parameter printing itself, then recorded per parameter. The other
languages pass by value.

Two cache details: the key covers `--emit-schema` being asked for (with the
file's path normalized out, or every new path would miss), and cached entries
from before this change simply fail to parse as the new `Cached` and are
re-proved. The schema is computed (and can refuse) before anything is
written, from the module's signatures on every run, hit or miss.

- **2026-12-18: models as first-class units (0.8).** A model is a folder of
  the Lean project (`Placement/Api.lean`, `Placement/Internal.lean` are model
  Placement); a flat project's one module is its model; modules outside any
  folder are shared helpers. `gen` roots at the target model's own
  `@[leanto]` declarations only (before this, gen of A exported B's wrappers
  just because A imported B — confirmed with `Small/Fixtures/Models`).
  Across models only public operations may be called, and no private type
  may appear in a public signature; both refusals name the place, the
  functions/types, and say why (`B/ is a model: a folder of the Lean
  project`). The schema gained `model`, `dependencies`, per-operation
  `guarantees`/`testedOnly`, and `targets`; `leanto schema diff` (exit 1 on
  incompatible changes, additions compatible) and `leanto api` print the
  interface for humans. Cross-model generated code imports rather than
  copies: B's file exports its core layer under internal names
  (`totalCore`, `_total_core`, `unchecked_total`, `TotalCore`,
  `totalUnchecked`, `total_core`; Ruby's cores moved into the public section
  and its `.rbs` declares them, the drift check in the rb lane caught the
  first version of that), A's file calls those cores and names B's core
  types, and A's boundary converters for B's types stay in A rewritten to
  the imports. Gen regenerates B in-process and compares its file in
  `--out` before writing (missing or differing is refused), so referring to
  B's file instead of repeating its code stays sound under A's unchanged
  proof. Name qualification is a word-boundary rewrite of A's printed text
  (comment lines left alone), with per-language import lines computed in
  each target's `files`; B's own codec functions are excluded from A's
  gen, so a host sees one `Decision` codec, from B.

## 2026-12-18: models review: what the cross-model text rewrite got wrong

Reviewing models items 1-7 before the rc found five problems; each now has a
test of its own (Small/Fixtures/Models/text-check.sh, chain-check.sh,
tests/models/diff.sh).

- Pointing model A's file at B's was a whole-word search and replace over the
  printed text, string literals included: a Lean string `"Decision of "` came
  out as `"BMod.Decision of "` in TypeScript (`"_b.…"`, `"bapi.…"`, … in the
  others). The generated code returned a different string from Lean, after
  the proof, so nothing caught it. Now `rewriteIdents` tokenizes the text for
  its language and rewrites identifier tokens only, never one right after `.`
  or `:`; strings, character and template literals and comments are copied.
  Model A's output in all six languages differs from before only in those
  literals and in refusal texts that named B's core types.
- A's Ruby signatures (`.rbs`) were invalid (`…::A::Api::::Small::…::B::Api::Decision`):
  RBS spells every type as a full path under A's namespace. They are now
  rewritten path for path.
- Only direct dependencies' files were compared with disk: with G using A
  using B, a stale B file was accepted though G's proof covers B's code. Gen
  now compares the whole chain.
- The model boundary exempted "machinery" by spelling (`inst…`, `…recOn`): a
  non-public `installFee` of another model could be called. It now asks Lean
  (`isInstance`, `isMatcher`, `isAuxRecursor`, constructors, projections).
- `schema diff` called an added record field or union variant compatible
  (host code builds those records and matches on those unions), ignored a
  removed target, and never compared guarantees. All are incompatible now,
  including a guarantee that is no longer proved.

Not changed: a subfolder is a model of its own (`Placement/Internal/` cannot
call `Placement/`'s internals); it is refused with the reason, never
miscompiled. docs/guide.md says so.

## 2026-12-18: a model's types in a file with no functions

Reported from host code: model Owner keeps `Session` in Owner/Types.lean and
its functions in Owner/Api.lean; Review, which takes an `Owner.Session`,
failed to generate, asking for Owner/Types' file, which cannot be generated
(no `@[leanto]` function). A dependency was keyed by the Lean file that
declares a name, but a model's generated file is the gen of a module of it
with functions, which carries the whole public API. Dependencies are now one
per model, from the module of the operations reached, else the first module
of the model that has functions. A type that no exported function of its
model mentions is in no generated file, and is refused with that reason.
Test: Small/Fixtures/Models/sibling-check.sh (TypeScript type-checks, Rust
compiles, gen in all six; the stray type refused).
- Follow-up, same day: a type tagged `@[leanto]` itself (`@[leanto] structure
  Session` in Owner/Data.lean) still failed when the consumer only read a
  field: a tagged type is public, so it was counted as an operation, and its
  file was chosen as the model's. Types are now never operations, in gen's
  dependencies and in the schema's `dependencies` list. Test:
  Small/Fixtures/Models/tagged-check.sh.
