# Brief: the remaining 0.8 items

For an agent working in this repository. Read AGENTS.md and CONTRIBUTING.md
first. State on 2026-12-17: main is pushed and green (bc29331c). Release
blockers R1–R3 of [REPORT.md](REPORT.md) are done (no generated archive, no
runtime packages, docs cut to what 0.8 is). These items remain, in this order.
Each is its own commit (or a few), with a short dated entry in
docs/findings.md. No changelog fragments (there are none any more).

## 1. Coverage: Raft, RaftKit and ORSet

`leanto gen` refuses three of the ten examples that export functions
(audit/release-0.8/audits.md §5): `Examples/Raft.lean`, `Examples/RaftKit.lean`
(via Raft) and `Examples/ORSet.lean` use `Std.HashMap`, whose internals
(`Std.DHashMap.Internal.AssocList`) are a recursive type the small core does
not take. Rewrite them in the subset (docs/provable-subset.md): `Leanto.Map` /
`Leanto.Set` (Leanto/Small/Lib.lean) or lists. `Small/Samples/{Raft,RaftKit,ORSet}.lean`
are already written that way: start from them.

- `Specs/` is human-owned. Keep each `Spec.*` statement unchanged and re-prove
  it in `Proofs/` against the rewritten code. If a statement cannot survive
  the rewrite (it names a `Std.HashMap` operation, say), do not edit it: write
  the replacement as a proposal (proposals/README.md), say why, and leave that
  example for the maintainer.
- Done when `leanto gen` proves each of the three in all six languages (one run:
  `--to ts --out … --to py --out …` …), `leanto check Specs Proofs` passes, and
  nothing else in the repository that imports them breaks. Report coverage as
  "N of 10 (x%)".

## 2. Three issues in generated code

Each fix goes in the generator (`Leanto/Small/`), never in generated files,
with a fixture of its own under `Small/Fixtures/` that runs in all six
languages (CONTRIBUTING.md, "A regression test or a new fixture").

1. **A user type named like a built-in shadows it.** A structure `Date` is
   `export interface Date` in TypeScript (apps/billing/gen/ts/Billing.ts) and
   `class Date` in Ruby, hiding the language's own `Date` in that file. Pick a
   rule (rename on collision, or refuse with a message naming the type and the
   clash) for every language's reserved and built-in type names, and apply it
   uniformly.
2. **The JSON parser's internal types are public.** `JsonNumber`, `JsonWant`,
   `JsonStep` and `JsonError` are exported from every module that has codecs
   (TypeScript, and the Ruby signatures). Keep them out of the module's public
   API where the language allows, without changing what the codecs accept.
3. **`Float` gets a vague refusal.** A `Float` parameter or field should be
   refused with a message that names `Float` and says to use `Nat`/`Int`
   (integer cents for money). Same for other unsupported scalar types you find.

## 3. Feedback from a first user's trial

From a trial of the new compiler on real code. Each is in or out of 0.8 on
its own; do the ones that fit the small core's design (no `for` loops, no
generic functions, no function values), and for each one you leave out, say
why in your report.

1. `≤` (and `<`, `≥`, `>`) on `String`: only `<` is supported now.
2. `String.toUpper` / `toLower` (ASCII, as Lean defines them).
3. `Array.sum` on `Nat`/`Int` arrays (today: use a fold).
4. `Nat53`: comparisons on it, and its representation in generated code.
5. Refusal messages that name the cause in the user's terms: no internal
   names such as `head✝` or `casesOn`; say what construct, where, and what to
   write instead.

New operations need a fixture whose expected values come from Lean
(`#eval` or `leanto eval`), never typed by hand.

## 4. Smaller machines: `bin/slot` reads the container's limit

`bin/slot` sizes its slots from `/proc/meminfo`, which inside a container
with a memory cap shows the whole VM's memory. Read the cgroup limit first
(`/sys/fs/cgroup/memory.max`, or `memory.limit_in_bytes` on cgroup v1), then
fall back to MemTotal. Add `LEANTO_DEV_MEMORY` to `bin/dev` (passed to
`docker run --memory`), and run `bin/test` once with an 8 GB cap: report
whether it passes and the wall time.

## 5. Managed Lean setup for new projects and fresh clones

A developer or coding agent should be able to initialize a project, clone
an initialized one, regenerate code and verify contracts without installing
Lean by hand, editing PATH or invoking Lake. Lean stays a build dependency.
The generated app must still run without it.

- Offer `npx leanto init` for Node users. Verify control of the npm name
  before advertising it. If unavailable, propose a scoped command and
  document the exact invocation. Test with a locally packed CLI before
  publication. Keep the shell installer and standalone `leanto init`
  available without Node. The npm entry point is a thin bootstrap for the
  matching release, separate from the retired runtime packages.
- Share setup across init, the generated npm scripts and bin/logic,
  and generated CI. Today init.sh bootstraps elan but a fresh clone's
  scripts assume lake is installed. Reuse elan for toolchain selection,
  download and caching. Respect ELAN_HOME and the project's lean-toolchain.
  Check the selected version even if another lake is on PATH. Keep the
  Leanto dependency pinned. Never silently change a project's pins.
- Show what will be installed and where. Use a user-local cache without
  sudo, global default changes or shell profile edits. Keep interactive
  consent and an explicit noninteractive path for agents and CI. Reuse
  the pinned checksums in docker/install-elan.sh for supported platforms.
  Give actionable errors for missing prerequisites, unsupported platforms,
  failed downloads and incompatible versions. Keep eval stdout machine-readable.
- Preserve existing init options, custom paths, host edits and the installed
  skill. Update the README, guide and agent instructions to lead with the
  host commands. Include a short explanation of first-run downloads and
  offline reuse.

Acceptance tests in tests/init should cover a clean machine without Lean,
a second developer's fresh checkout, an existing compatible toolchain,
a conflicting PATH, custom ELAN_HOME, interrupted setup and a warm offline
run with dependencies cached. Check gen, check, gen-dev and eval on a
TypeScript and a non-Node host. Use isolated homes and pinned local test
assets so CI does not depend on live registry access. Verify no downloads
on a warm run, no unintended changes outside the cache and host, and
unchanged proof failures. Report cold and warm timings separately.
Keep publication and credential changes out of this implementation task.

## 6. The 0.8 changelog section


Draft `## [0.8.0] - <date>` in CHANGELOG.md from `git log v0.7.3..main`: what a
user notices, under Breaking, Added, Changed, Fixed. The migration note in
git history is a good base: `git show c2c07c1c:changes/migrate-0.7-to-0.8.md`
(check every claim against the current CLI; the runtime packages and the
generated archive are gone since it was written). Leave the date for the
maintainer.

## Out of scope

The memory and speed of the translation check (`hasJS`) and moving `runtime/`'s
quotes to the bundled runtimes: both are after 0.8. Release tagging and
publication.

## How to work and verify

- Work in the main checkout on local `main`; don't push. Only one `bin/test`
  runs at a time on this machine (memory).
- While working: targeted lanes, e.g. `bin/test --no-build-checks --lang fixtures`
  or `--lang apps`. At the end, once: `git fetch origin main && git merge
  origin/main`, then `bin/test --update --stamp` on the clean tree (about 11
  minutes; it commits `.verified`). Before saying done, run the per-push checks
  locally: every `run:` step of `.github/workflows/test.yml`.
- Report: commits; per item what changed or why it was left out; the commands
  you ran and their results; what you did not verify; any bug outside these
  items, with a minimal repro, unfixed.
