# Release-blocker audits for 0.8 (tasks 1-5)

Companion to [REPORT.md](REPORT.md). Audited at HEAD `451c2e5d` plus the
edits in this handoff (the bin-ref check, the changelog rewrites and the
migration fragment). Binary used for task 2: the dev-container binary,
`leanto 0.7.3 (Lean 4.36.0)` (`.lake/build/bin/leanto` via `bin/dev`;
the host binary is a Linux ELF and cannot run on this Mac).

Scope note for task 1: tracked files only (`git ls-files`), in
`.github/workflows/*.yml`, `bin/*`, `docs/` and `README.md`. Untracked
worktree copies under `.claude/worktrees/` are not part of the tree and
were excluded; a naive recursive grep finds hundreds of extra hits there.

## 1. Dead `bin/<x>` references

Existing `bin/` commands: `bump-version changelog crates-upload dev
patch-release release stamp test verify-release`.

88 tracked mentions name a `bin/<x>` that does not exist in this repo.
By name: `bin/gen` 23, `bin/gen-diff` 25, `bin/corpus` 14, `bin/fuzz` 5,
`bin/logic` 19, `bin/leanto` 2. (`bin/test:81` below is a 24th `bin/gen`
mention the word-boundary grep misses because it is written
`"$root/bin/gen"`; the new check in task 6 catches it.)

### 1a. Executable references (these break a run today)

- `.github/workflows/release.yml:151` — `bin/gen` (the generated-tree job)
- `.github/workflows/release.yml:153` — `$(bin/gen --list)`
- `.github/workflows/release.yml:148` — step name `Generate (bin/gen) ...`
- `bin/test:81` — `--prepare) exec "$root/bin/gen"` (dead code path)

Comment/name mentions of the same dead script in executable files:
`release.yml:39,121,229` (`bin/gen` in prose), `bin/test:6,46,93`,
`bin/bump-version:10`.

### 1b. Current documents presenting them as available

- `docs/releasing.md:155` `bin/gen`, `:156` `bin/gen-diff v<previous>
  --no-gen`, `:160` `bin/gen-diff`, `:284` `bin/gen`, `:285`
  `bin/gen --list` — the release procedure still instructs the reader to
  run both. This is R1's documentation half.
- `docs/design.md:1277` `bin/gen`, `:1280` `bin/gen`, `:1282` `bin/gen`,
  `:1283` `bin/gen-diff`, `:47` and `:1315` `bin/corpus`, `:1334`
  `bin/fuzz [--seed N] [--time S]` — present-tense tool list.

### 1c. Historical mentions (dated findings; not instructions)

`docs/findings.md` (35 mentions): `bin/gen-diff` at 38, 394, 402, 422,
427, 435 (x2), 451, 503, 519, 551, 665, 785, 916, 918, 922, 1047, 1154,
2104, 2165; `bin/gen` at 449 (x3), 2309; `bin/corpus` at 402, 499, 507,
937, 1226, 1866; `bin/fuzz` at 402, 1088. Line 2309 is accurate history:
"still call the deleted bin/gen".
`docs/archive/findings-2026-11-27_2026-12-06.md` (10 mentions):
`bin/gen` 25 (x2), 62; `bin/gen-diff` 66; `bin/corpus` 288, 1009, 2227,
2264, 2454; `bin/fuzz` 738.

### 1d. False positives: not this repo's `bin/`

- `bin/logic` (19 mentions: `docs/agents.md:20,25,27,55`,
  `docs/guide.md:66` x4, `92`, `112`, `957`, `963`, `964`, `965`, `982`,
  `1732`, `1736`, `1768`, `docs/design.md:185`) is the script
  `leanto init` writes into a *host* repository from
  `templates/bin-logic` (`Leanto/Scaffold.lean:1062`). It is supposed to
  not exist here.
- `bin/leanto` at `bin/release:16` and `docs/guide.md:164` is the path
  inside the release tarball, not a repo script.
- Excluded by construction: `$venv/bin/pip`, `$RUNNER_TEMP/.../bin/leanto`,
  `"$here/.lake/.../bin/leanto"` and similar (a `bin/` directory inside
  some other tree). Task 6's check encodes exactly this distinction.

Verify (task 1): `git ls-files` scoped grep for
`bin/(gen|gen-diff|corpus|fuzz)` over the paths above.

## 2. CLI examples in the docs, against the parser

Method: every `leanto …` command in `README.md`, `docs/guide.md`, the
language guides (`typescript.md`, `go.md`, `python.md`, `ruby.md`,
`java.md`), `init.sh`'s messages and `bin/release`'s tarball README
(`bin/release:99-108`), checked against the parsers in
`Leanto/Small/Gen.lean` (`Gen.main`/`Gen.opts`, lines 384-406),
`Leanto/Cli.lean` (`Cli.main`/`Cli.run`, lines 740-769) and
`Leanto/Scaffold.lean` (`init` options, lines 806-819), and the rejected
forms run against the current binary in the dev container (all exit 2
with usage text; `leanto init --help` exits 0, `--version` exits 0, and
`gen X --to ts --out /tmp/x --no-codecs --ts-imports js` passes the
parser and fails later, exit 1, on the unknown module `X`).
`docs/design.md`, `docs/end-to-end*.md`, `docs/agents.md`,
`docs/examples.md` and `docs/limitations.md` were also swept; their
rejections are listed at the end. Schematic forms (`leanto gen Billing`
with no `--to`/`--out`) are rejected if copied literally; they are
prose shorthand, listed separately so the count is honest.

### 2a. Rejected: removed commands

| Example | File:line | Parser |
| --- | --- | --- |
| `leanto dump-ir <Module>` | docs/guide.md:242 | rejects (no such command) |
| `leanto dump-ir --plain <Module>` | docs/guide.md:243 | rejects |
| `leanto dump-ir --lean <Module>` | docs/guide.md:244, 1597 | rejects |
| `leanto validate [--verbose] <Module>` | docs/guide.md:245 | rejects |
| `leanto validate Billing` / `--verbose Billing` | docs/guide.md:1581-1582 | rejects |
| `leanto contract <Module> --proofs Specs Proofs [--md] [--records …] [--require-spec…] [--check <json>]` | docs/guide.md:249 | rejects (no such command) |
| `leanto contract Billing --proofs Specs Proofs [--md]` | docs/guide.md:1335-1336 | rejects |
| `leanto contract … --check contract.json` (prose) | docs/guide.md:1508 | rejects |
| `leanto vectors <Module> [--seed N] [--count N] [--out DIR] [--ts DIR] …` | docs/guide.md:251 | rejects |
| `leanto vectors Shop --seed 1 --count 200 --out test/vectors --ts gen/ts` | docs/guide.md:999 | rejects |
| `leanto list --subset <Module>` | docs/guide.md:1486 | rejects (`list` takes exactly one module) |

Also rejected, outside the named scope: `docs/end-to-end.md:13,15,751`
(`dump-ir`), `:265` (`list --subset`), `:275,326` (`leanto batch`),
`:745` (`validate --verbose Fixtures`); `docs/agents.md:52`
(`leanto contract … --md`); `docs/examples.md:178` and
`docs/limitations.md:591` (`leanto vectors`, prose).

### 2b. Rejected: removed `gen` options (`gen` parser exits 2)

| Example | File:line | Parser |
| --- | --- | --- |
| `leanto gen … --runtime package` | docs/guide.md:411; docs/typescript.md:50-51; docs/releasing.md:505 | rejects |
| `leanto gen … --ts-runtime package` (tarball README) | bin/release:107 | rejects (verified rc=2) |
| `leanto gen --to rs --borrow-params` | docs/guide.md:817 | rejects |
| `leanto gen --cost-lint=error` | docs/guide.md:1283 | rejects |
| `leanto gen Billing --to ts --out src/gen --validate` | docs/guide.md:1580 | rejects |
| `leanto gen --validate` (prose) | docs/guide.md:1574 | rejects |
| `leanto gen --json api` / `--to ts --json api` | docs/typescript.md:329, 332-333 | rejects |
| `leanto contract … --require-proved` (prose, in the agents table) | docs/agents.md:52 | rejects (command and option both gone) |

Language-gating is also enforced and undocumented in places: `--module`
on a non-Go `gen`, `--ts-imports` on a non-TypeScript `gen`, `--package`
on a non-Java `gen` and `--rb-namespace` on a non-Ruby `gen` all exit 2
(verified for the first two). `--require-spec`/`--check`/`--explored`
without `--proofs` exit 2 with a specific error (verified).

### 2c. Rejected if copied literally: schematic shorthand

`leanto gen Billing` (docs/guide.md:234, 523), `leanto gen --to ts`
(docs/typescript.md:301; docs/go.md:188 `--to go`; docs/ruby.md:215
`--to rb`), `leanto gen --module <path>/<out> --no-go-mod`
(docs/guide.md:102, a fragment of the full form at guide.md:112), and
multi-target `leanto gen --to ts --to rb --to py` (docs/design.md:199,
outside scope; one `--to` per run is the parser's shape and
docs/limitations.md:609 says so). These need `--to <lang> --out <dir>`
spelled out to run.

### 2d. Accepted (parser-shape; placeholders substituted)

- `gen` full forms: README.md:282-286 (with `--no-codecs`, `--proofs`),
  docs/guide.md:877 (`--package` on Java), :998, :112 (Go `--module
  --no-go-mod`), :1337 (`--proofs`), :1504 (`--proofs … --check`),
  :1700-1701, :1740-1741; docs/typescript.md:12 (`--ts-imports` on TS);
  docs/go.md:17; docs/python.md:17; docs/ruby.md:17 (`--rb-namespace`
  in the comment); docs/java.md:18; bin/release:100-101, 113, 116.
  Current `gen` options are exactly: `--no-codecs`, `--ts-imports`
  (ts), `--module`/`--no-go-mod` (go), `--rb-namespace` (rb),
  `--package` (java), `--proofs`, `--explored`/`--records`,
  `--require-spec[=one|any|all]`, `--check` (Gen.opts).
- `list <Module>` exactly one argument: docs/guide.md:241, 1699;
  bin/release:99.
- `check`/`summary <Module|Dir>…`: docs/guide.md:65, 247-248;
  docs/agents.md:50-51.
- `eval <Module> <expr> [<file>|-]… [--timeout N]`: docs/guide.md:250, 989.
- `explore …`: docs/guide.md:246, 337-340, 402, 1511, 1549, 1562
  (bounds are `--<bound> N` pairs the model declares; the parser shape
  accepts them, the model decides the names); docs/agents.md:53.
- `replay <trace.json>… [--workflow W] [--module M]`: docs/guide.md:252;
  docs/workflows.md:183; docs/agents.md:54.
- `init [options]` and `init --help`: docs/guide.md:15, table at
  :96-106 (every option named there — `--lang --out --dir --name
  --go-module --package --ts-imports --no-build --force` — is in
  Scaffold's parser; `--host --ref --leanto-path --yes` too);
  init.sh:25-26 (the `--help` text it prints matches, and
  `leanto init --help` exits 0 — verified). One semantic staleness:
  guide.md:100 calls Java `--package` a "prefix"; the parser accepts it,
  but it now names the classes' package (guide.md:877's example is the
  accurate one).
- `--version`, `--root <dir>`: docs/guide.md:175-176; bin/release:101.
  Note `leanto --help` and `leanto gen --help` are *not* help: both exit
  2 with usage (verified). Only `leanto init --help` exits 0.

### 2e. `init.sh`'s own staleness

`init.sh:6-7` pins `ref=v0.7.3` and the 0.7.3 toolchain, and `:113,118`
still dispatches to a `leanto-init` executable when the required
leanto's lakefile names one (true at v0.7.3, gone in 0.8's single
`leanto` binary; the fallback to `leanto init` is the live path and is
harmless). `bin/bump-version` PLACES includes `init.sh`, so the 0.8 bump
rewrites the pin; the `leanto-init` branch should be deleted then.

### 2f. Extra finding outside the task list (not fixed here)

Generated contract blocks can still name the deleted command:
`Leanto/Backend/Common.lean:117` prints ``and N more: … (`leanto
contract`)`` (and the doc comment at :57). Repro: generate with
`--proofs` a module whose function has more than five spec lines.
Fixing it changes generated text, so it belongs with the R1/R3 rewrite,
not in this audit.

## 3. Changelog fragments (`changes/`)

66 fragments at audit time (67 with the migration fragment in task 8).
`bin/changelog` passes on all of them: the failures are semantic, not
formal. Two classes were flagged.

**Class A — advertise a removed option or command as current.**
Rewritten in task 7 (below). Offending text is quoted from the original;
the rewrite keeps the user-visible claim, grounded in what `leanto gen`
now does (proves every translation, refuses the rest; `--require-spec`
with `--proofs` remains as the optional business-spec gate).

| Fragment | Offending text (original) | Rewrite |
| --- | --- | --- |
| contract-cap-names-hidden.md:7 | `` `leanto contract` ``; `tests/contract/cap.sh` | contract blocks where `gen --proofs` prints them; test path dropped |
| e2e-fast-count.md:8-15 | `gen --e2e-count <dir>`, `gen --validate`, `tests/e2e/coverage.sh`, `tests/e2e/cache.sh` | whole harness removed; no proved/tested split left to count (section now Breaking) |
| gen-never-overwrites-foreign-files.md:4 | `(and leanto vectors)` | parenthetical dropped; `gen` behaviour verified in `Leanto/Cli.lean` `writeOut` |
| go-end-to-end.md:11-14 | `gen --to go --validate` labels…; `--require-proved` accepts it; `leanto-ir-eval --go-ast`; record-update composite-literal bullet | proved-by-`gen` claim (Small/GoOps `goOK`); record-update bullet dropped — current Go printer still hoists copy-and-assign (`Leanto/Small/GoPrint.lean:422-433`), so the bullet was false, not just stale |
| proofs-e2e-compose.md:12,15,17 | `gen --validate` labels; `gen --require-proved` (opt-in); `tests/e2e/coverage.sh` | proving is mandatory and refusals name location+reason; `--require-spec` distinguished as the business-spec gate |
| proofs-e2e-java.md:10-11 | `gen --to java --validate`; `--require-proved` accepts Java | proved-by-`gen` claim (Small/JavaOps `javaOK`) |
| proofs-transcription.md:8,13,15,20,32-35 | `gen --validate` (x5), `leanto dump-ir --lean`, `validate --verbose`, `--require-proved` refusal, `tests/validate/hypothesis.sh` | kernel-checked translation proof per function; covered-forms list kept without the deleted harness |
| provable-subset.md:5,8 | `leanto list --subset <Module>`; `gen --validate`, `leanto validate`, `--require-proved` | subset listing removed; refusal names construct + workaround (section now Breaking) |
| python-end-to-end.md:11-12 | `gen --to py --validate` labels…; `--require-proved` accepts it | proved-by-`gen` claim; `List` shape corrected to the runtime's actual `tuple[A, List[A]] \| None` (`Leanto/Small/py/rt.py:17`) |
| ruby-end-to-end.md:12-13 | `gen --to rb --validate` labels…; `--require-proved` accepts it; `tests/e2e/coverage.sh` | proved-by-`gen` claim (Small/RbOps `rbOK`); `Rt::Cons`/`nil` shape kept (verified in `Leanto/Small/rb/rt.rb`) |
| spec-gate-all-vacuous.md:4,12 | ``gen --proofs` and `contract``; `tests/contract/spec-gate.sh`, `tests/contract/vacuous.sh`, `Fixtures/SpecGateAll.lean` | `--require-spec=all` is current (Gen.opts) and kept; `contract` and deleted test/fixture paths dropped. Not flagged: `--require-spec` itself |
| trust-gate-docs.md:5-6 | `--validate`, `--require-proved` is TypeScript and Rust only… | two gates spelled out: mandatory translation proof; optional `--require-spec` |
| typed-transcription-ir.md:4-5 | `leanto dump-ir --plain/--lean <Module>` | command removed (section now Breaking) |
| unrecurse-total.md:7 | `bin/gen-diff origin/main` | superseded-by-`gen` wording; `bin/gen-diff` and the Correctness path dropped |
| validate-coverage-m2.md:4 | `leanto validate`, `gen --validate` | covered forms kept; proof now applied by every `gen` |
| validate-gen-flag.md:4,9 | `leanto gen --validate`, `leanto validate <Module>` | flag and command removed because the check is unconditional (section now Breaking) |
| validate-loops-erased-proofs.md:4 | `gen --validate` proves `f = f_ir`… Examples 93 to 98 of 121 | covered forms kept; stale denominators dropped |
| validate-normal-form.md:4 | `gen --validate` proves `f = f_ir`… Examples 62 to 93 of 121 | covered forms kept; stale denominators dropped |
| rust-ast-link3.md:4-9 | `leanto-ir-eval --rust-ast`; `Leanto/Backend/RustAst.lean`; `Correctness/Target/Rust/` | tree-built-and-checked claim moved to Small/RustPrint + `rustOK` |

**Class B — describe the old compiler's internals as current.**
These name no removed option, so they do not fail task 7's grep, but
they cite deleted trees (`Correctness/…`, `Leanto/Backend/*Ast.lean`,
`tests/e2e|validate|contract/…`, `tests/target-ts`) as if present.
Handled in two sub-ways: fragments whose subject is a deleted pass
(`machine-lazy-andor-proofs`, `machine-total-stack-proofs`,
`unrecurse-loop-machine`, `unrecurse-soundness-proof`,
`simplify-total-ir`, `ir-total-eval`, `tail-loop-proof`,
`proofs-m1-primsmono`, `map-invariants`) were rewritten as internal
work superseded by `leanto gen`, matching
`plain-recursion-default.md`'s removal of Unrecurse/Machine; fragments
about runtime behaviour that still ships (the `ts-*`, `rust-runtime-*`,
`go-*-proofs`, `pure-maps`, `key-beq` families) had only the deleted
path citations removed, claims left intact. Remaining known staleness
in class B, not rewritten here: historical coverage counts and
denominators (e.g. "581 of 1508 Fixtures functions") describe the old
backend's progress and should be dropped or re-measured for 0.8 by
whoever owns those entries.

**Not flagged.** `old-compiler-removed.md` names every removed command
and executable — as removed, which is its job; it stays. `--require-spec`
(and `=one`/`=any`/`=all`) is a current `gen --proofs` option
(Gen.opts:396-399) and stays wherever those fragments use it correctly.
`leanto check` vacuous-spec warnings are current (`Leanto/Vacuous.lean`,
`Leanto/Cli.lean` `checkSpecs`).

Task 7 verification: `bin/changelog` exits 0 (67 fragments with the
migration note), and
`grep -rnE -- '--validate|--require-proved|--ts-runtime|bin/gen|leanto-(ts|rb|py|go|java|rs|small|init)|dump-ir|--subset|--e2e-count|leanto-ir-eval' changes/`
matches only `old-compiler-removed.md` and `migrate-0.7-to-0.8.md`,
both naming the removals as removals.

## 4. Where the separate `runtime/` packages ship (R2 scope)

The decision to take (REPORT.md R2): ship only the bundled runtimes that
`leanto gen` already writes, or keep the separate `runtime/` packages and
prove generated modules against the exact published packages. Everything
below is what "ship only the bundled runtimes" would have to touch. Line
numbers are at the audited HEAD.

### 4a. The bundled runtime (already what `gen` writes)

`Leanto/Small/Gen.lean` — each target embeds its runtime with
`include_str` and writes it next to the module: TypeScript `rt.ts` (:57),
Go `rt/rt.go`, `rt/num.go`, `rt/chars.go`, `rt/json.go` (:65-66, plus a
generated `go.mod` unless `--no-go-mod`), Ruby `rt.rb` and `sig/rt.rbs`
(:75-76), Python `rt.py` and `py.typed` (:83), Java `leanto/Rt.java` (:91),
Rust `src/rt.rs`, `src/num.rs` and a `Cargo.toml` depending only on the
`num-*` crates (:125). Sources: `Leanto/Small/{ts,go,rb,py,java,rust}/`.
No `gen` option selects a packaged runtime; `--runtime`/`--ts-runtime`
exit 2 (§2b). The bundled TypeScript list is `null | {head, tail}`
(`Leanto/Small/ts/rt.ts:6`); the npm source's is a tagged object
(`runtime/ts/runtime.ts`) — the incompatibility REPORT.md R2 cites.

### 4b. The separate packages and where each is built

| Package | Source | Packed by |
| --- | --- | --- |
| npm `@leanto/runtime` | `runtime/ts/{package.json,runtime.ts,pack.sh}`, `tsconfig.json` | `bin/release:42` (`sh /work/runtime/ts/pack.sh /work/dist`, name-checked at :44) |
| PyPI `leanto-runtime` (sdist+wheel) | `runtime/py/{pyproject.toml,leanto_rt/,pack.sh}` (`pack.sh:28` expects exactly 2 files) | `bin/release:47-52` |
| RubyGems `leanto-runtime` (gem) | `runtime/rb/{leanto-runtime.gemspec,lib/,sig/,pack.sh}` | `bin/release:54-58` |
| crates.io `leanto-runtime` (.crate) | `runtime/rs/{Cargo.toml,rt.rs}` | `bin/release:62` (`cargo package --manifest-path runtime/rs/Cargo.toml`), copied to `dist/` :66-68 |
| Go module `github.com/jordw/leanto/runtime/go` | `runtime/go/{go.mod,rt/}` | no pack step: fetched from git at tag `runtime/go/v<version>` (see publish job) |
| Java jar via JitPack | `runtime/java/{pom.xml,leanto/rt/Rt.java}`, `jitpack.yml:17` (`mvn install`) | built by JitPack from the tag; preflight rebuilds it locally |

`bin/release:16` already claims the tarball binary embeds the runtimes;
:91-108's tarball README then contradicts itself by advertising
`--ts-runtime package` (§2b).

### 4c. `release.yml`, job by job

- Header :2-48 describes every registry pipeline above.
- `linux` job uploads four extra artifacts beside the tarballs:
  `npm-runtime` (:96), `pypi-runtime` (:103), `rubygems-runtime` (:110),
  `crates-runtime` (:117). (`if-no-files-found: error` on each.)
- `assemble` (:176) downloads all four (:200-215), renames the generated
  archive (:228-236, R1), and writes `SHA256SUMS` over
  `*.tar.gz *.tgz *.whl *.gem *.crate` (:237-240).
- `preflight` (:245) verifies each package is the tag's version and
  checksums: crates via `bin/crates-upload --dry-run` (:277-281, also
  binds the .crate to `dist/SHA256SUMS`), npm via tarball version +
  `npm publish --dry-run` (:287-295), Java via `mvn package` (:303-319),
  PyPI via twine + wheel install + `leanto_rt.VERSION` (:322-340),
  RubyGems via gem version + local install (:343-359). PyPI/RubyGems
  steps are gated on repository variables; npm/crates/Java are not.
- `publish` (:361) creates the GitHub release from
  `dist/*.tar.gz dist/*.tgz dist/*.whl dist/*.gem dist/*.crate
  dist/SHA256SUMS` (:398-402) and pushes the Go submodule tag
  `runtime/go/v<version>` (:405-413).
- Registry jobs, all `needs: [publish]`, tag-only: `npm` (:416, publishes
  the exact tarball with provenance :443-453), `pypi` (:455, gated :478,
  publish :497), `rubygems` (:505, gated, checks :563), `crates` (:569,
  gated, `bin/crates-upload` PUT of the exact .crate bytes after a
  `--dry-run` against the released `SHA256SUMS` :595-636).
- OSX job (:160) runs `bin/release --native`, which skips all four
  package builds (`bin/release:40`).

### 4d. Versioning (`bin/bump-version`)

PLACES (:33-47) names every runtime file the bump rewrites:
`runtime/ts/{runtime.ts,package.json,README.md}`,
`runtime/go/rt/rt.go`, `runtime/rs/{rt.rs,Cargo.toml,README.md}`,
`runtime/py/{leanto_rt/__init__.py,pyproject.toml,README.md}`,
`runtime/rb/{lib/leanto/runtime.rb,leanto-runtime.gemspec,README.md}`,
`runtime/java/{leanto/rt/Rt.java,pom.xml}`. REQUIRED (:82-96) pins the
version string (and identifier form, e.g. `Version_0_8_0`) in each
manifest; `--check` fails if any is missed, and the `build` lane runs
it. Bundled-runtime files under `Leanto/Small/` carry no version string
for `bump-version` to rewrite — deleting the packages deletes PLACES
rows, REQUIRED rows, and the self-check comment at `bin/release:37`
(which cites the since-deleted `Leanto/Backend/TSPackage.lean`).

### 4e. Verification of a published release

- `bin/verify-release` header (:9-19) is the per-language install list:
  npm tarball checksum-verified then installed (:168-184), Go
  `go get …/runtime/go@$tag` (:199-206), Rust git crate then crates.io
  piece (:211-220), Python git+https then PyPI piece (:235-242),
  Ruby git gem then RubyGems piece (:474ff), Java JitPack jar (:19,42).
  Registry pieces are SHA-256-checked against the release's
  `SHA256SUMS` before install: `sha_check` (:111), `pypi_sha_check`
  (:251), `rubygems_sha_check` (:330), `crates_sha_check` (:389).
  `--strict` turns every skip into a failure.
- `.github/workflows/verify-release.yml:39,49` runs it on the latest
  tag (`bin/dev bin/verify-release "$VERSION" --strict`).
- `.github/workflows/slow.yml` `release` job (:191-212+, rehearses
  `bin/release` and asserts `dist/` holds exactly the published files)
  and `release-tags` job (:282-327, weekly/hand install check) both
  depend on the package list.
- `tests/runtime-quotes/run.sh` checks `Leanto/Runtime/` models quote
  `runtime/` verbatim — under bundled-only, the quotes' source of truth
  changes and this lane must be repointed at `Leanto/Small/<lang>/`.
- `tests/workflows/check_release_gates.py` (build lane) asserts the
  preflight-before-publish ordering in §4c; removing jobs means editing
  the gate list, not just the workflow.

### 4f. Install documentation

`docs/guide.md` "Install the runtime" (:411-426 table: npm, Go, Rust
git+crates.io, PyPI, RubyGems, JitPack; `--runtime package` prose at
:213, :428-478, :885, :1713, :1723); `docs/typescript.md:18,42,47-85`
(npm install forms, `pack.sh`); `docs/python.md:26,46-58`;
`docs/ruby.md:26,38-56`; `docs/java.md` (JitPack/`leanto.rt` forms);
`docs/go.md` (module forms); `runtime/*/README.md` (each package's own
README, shipped in its tarball and version-bumped per §4d);
`docs/releasing.md` step 8 (verify-release procedure). The bundled-only
alternative needs one paragraph ("the runtime file is written next to
your code; nothing to install") in place of all of it.

### 4g. What bundled-only would *not* touch

`Leanto/Small/Gen.lean` targets (§4a), the six language lanes and
fixtures (they already run against bundled runtimes), `tests/host`,
`apps/billing|refund|consent`. What it must not silently drop: the
byte-for-byte goalposts in §4c-4e (`SHA256SUMS` still covers the
tarballs that remain; `bin/crates-upload` becomes dead and should be
deleted with its job, not left orphaned).

## 5. Examples coverage: generation proved or refused, per language

Ran in the dev container (`bin/dev --dev`, cwd `dev/`):
`leanto gen <Module> --to <lang> --out <scratch>/<Module>.<lang>`
for every module in `Examples/*.lean` and every language, with
codecs on (the default), recording the exit code and the first
error line. `proved` means exit 0 (every `@[leanto]` function
proved from Lean to that language and written); `refused`
means exit 1 and nothing written for that module.

| Module | ts | rb | py | go | rs | java |
|---|---|---|---|---|---|---|
| `Examples.Cart` | proved | proved | proved | proved | proved | proved |
| `Examples.Consent` | proved | proved | proved | proved | proved | proved |
| `Examples.FeatureFlags` | proved | proved | proved | proved | proved | proved |
| `Examples.Money` | proved | proved | proved | proved | proved | proved |
| `Examples.ORSet` | refused | refused | refused | refused | refused | refused |
| `Examples.Paxos` | proved | proved | proved | proved | proved | proved |
| `Examples.Raft` | refused | refused | refused | refused | refused | refused |
| `Examples.RaftKit` | refused | refused | refused | refused | refused | refused |
| `Examples.Semver` | proved | proved | proved | proved | proved | proved |
| `Examples.Text` | refused | refused | refused | refused | refused | refused |
| `Examples.Validators` | proved | proved | proved | proved | proved | proved |

**7 of 11 modules proved in all six languages (64%, rounded).**

First refusal reason, per refused module (identical in all six
languages in every case below - the refusal is in translation,
before printing). Two qualifications: `Examples.Text` is refused
because it declares no `@[leanto]` function at all (`error:
Examples.Text: no function has '@[leanto]'`; it is a helper module
whose `fnv1a` other examples wrap), not because a translation failed,
so of the 10 modules that declare `@[leanto]` functions, 7 of 10
(70%) generate in all six languages; and `Examples.RaftKit`'s first
refusal is located in `Examples/Raft.lean:352` because RaftKit
imports `Examples.Raft`, whose `simulate` is translated with it.

- `Examples.ORSet` (ts): Examples/ORSet.lean:95:1: error: Examples.ORSet.run: a recursive type of your own is not supported yet: Std.DHashMap.Internal.AssocList
- `Examples.Raft` (ts): Examples/Raft.lean:352:1: error: Examples.Raft.simulate: a recursive type of your own is not supported yet: Std.DHashMap.Internal.AssocList
- `Examples.RaftKit` (ts): Examples/Raft.lean:352:1: error: Examples.Raft.simulate: a recursive type of your own is not supported yet: Std.DHashMap.Internal.AssocList
- `Examples.Text` (ts): error: Examples.Text: no function has `@[leanto]`
