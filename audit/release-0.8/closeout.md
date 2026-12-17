# Brief: close out 0.8

For an agent working in this repository. Read AGENTS.md, CONTRIBUTING.md and
[remaining.md](remaining.md) first. State on 2026-12-17: origin/main is
green at bc29331c. Local main adds the managed Lean setup (remaining.md §5,
done, not yet stamped or pushed). This brief finishes everything else before
the 0.8 tag. When it is done, the maintainer runs one fresh-user trial,
bumps the version and tags.

Work in this order: the fixes first, because later items build on them.
Make one commit per logical step, each with a short dated entry in
docs/findings.md. No changelog fragments. Don't push.

## A. Fixes to the managed setup (do first)

1. **Bare `bin/logic` exits without doing anything.**
   - `templates/bin-logic` runs `shift` in the `gen`, `gen-dev` and `check`
     arms. With no argument (`case "${1:-gen}"`, the documented default:
     docs/agents.md, "regenerate … `gen` with no argument") there is nothing
     to shift. The script exits 1 or 2 in dash, busybox, bash and macOS sh,
     and generates nothing.
   - Those arms don't use `$@`, so drop the `shift`.
   - Add a test that runs bare `bin/logic` in a scaffolded host and checks that
     it regenerated. Today's tests only use `bin/logic gen`.
2. **`init.sh` reinstalls elan when only the Lean version is missing.**
   - `lake_ok` fails when elan is present but lacks the pinned toolchain.
     init.sh then downloads and runs elan-init v4.4.0 again, which may also
     replace a newer elan the user installed.
   - With elan present, install only the toolchain, after the same consent.
     `templates/bootstrap.sh` and the npm launcher already do this
     (`[ -x lake ] || install_elan`). Make init.sh match.
   - Test it: a pre-installed (fake) elan without the toolchain, and no
     elan-init run.

## B. remaining.md items 1–4 and 6

Do them as remaining.md describes. In summary:
1. Rewrite Raft, RaftKit and ORSet without `Std.HashMap`, starting from
   `Small/Samples/`. The target is 10 of 10 examples proved in all six
   languages. Specs/ is human-owned: write a proposal for any statement that
   can't be kept as it is.
2. The three generated-code issues: built-in type names such as `Date`, the
   JSON parser's internal types being public, and the vague `Float` refusal.
3. Trial feedback:
   - `≤` and friends on strings
   - `toUpper` and `toLower`
   - `Array.sum`
   - `Nat53`
   - refusal messages without internal names

   For any you leave out, say why.
4. `bin/slot` reads the cgroup memory limit, and `bin/dev` gets
   `LEANTO_DEV_MEMORY`. Run one `bin/test` with an 8 GB cap and report whether
   it passed and how long it took.
6. Draft the 0.8 CHANGELOG section (do this last, so it includes everything
   here). It must cover the managed setup, the `npx` launcher (unpublished),
   and the end of the runtime packages and generated archive.

## C. Release confidence

1. **Rehearse the tag-only release jobs.** `assemble`, `preflight` and
   `publish` in release.yml run only on a pushed tag, so their new shape has
   never run.
   - Write `tests/release/rehearse.sh`. It builds `dist/` with `bin/release`
     and fakes the macOS tarball by copying the linux one under the darwin
     name.
   - The script pulls the `run:` shell of `assemble` and `preflight` out of
     release.yml and runs it locally with `GITHUB_REF_NAME=v<lakefile
     version>`.
   - For `publish`, run its checks and print the `gh release create` command
     without running it.
   - Make it fail when any step fails. Run it from slow.yml's `release` job,
     not from test.yml.
   - Run it once and report the result.
2. **Differential fuzz.** The proofs cover the translation. They trust that
   each printer writes what its model says and that each runtime behaves as
   its model does.
   - Add a slow.yml job, plus a script under `tests/fuzz/`, that generates
     random inputs for the exported functions of `Small/Fixtures/Pricing.lean`
     and apps/billing.
   - Get the expected values from `leanto eval`, and compare the generated
     code's answers in all six languages.
   - Pin the seed and keep the case count small enough to finish in about 15
     minutes.
   - Report any disagreement with a minimal reproduction. Don't change a
     model to fit the generated code.
3. **Speed against 0.7.3, measured once.**
   - Time the billing app's test workload in each language with 0.8's
     generated code and with v0.7.3's (check out the tag in `$TMPDIR`).
   - Report the table in findings. Anything 10× slower or worse is a 0.8 bug:
     report it, and fix it if the cause is local.
   - Add no lane.
4. **The upgrade path.**
   - Add `tests/init/upgrade.sh`: scaffold a TypeScript host and a Python host
     with v0.7.3's init (from the tag), then rerun init with this tree.
   - Then run gen and check, and the host's own tests.
   - Assert that existing specs and user edits are kept and that the migration
     steps in the CHANGELOG are the ones needed. Fix the CHANGELOG or init
     where they aren't.
5. **Progress during long gens.**
   - `leanto gen` on a module the size of billing is silent for minutes. Print
     one line per phase to stderr: translate, prove each language, write.
   - Include the elapsed time, and on chunked proofs a count such as
     `chunk 3/9`.
   - stdout and the generated files must not change, and `eval` stdout stays
     machine-readable.

## Out of scope for 0.8

- Memory and speed of the `hasJS` check, and proof caching across runs.
- Moving runtime/'s quotes to the bundled runtimes, and deleting runtime/.
- Publishing the npm launcher, claiming the npm name, tagging, and the version
  bump: the maintainer does these.
- `for` loops, generic functions and function values.

## How to work and verify

- Work on local main in the main checkout. Run only one `bin/test` at a time
  on this machine. Don't edit files a running test reads.
- While working, run the targeted lanes:
  `bin/test --no-build-checks --lang <lane>`.
- At the end, once:
  1. `git fetch origin main && git merge origin/main`
  2. `bin/test --update --stamp` on the clean tree
  3. every `run:` step of `.github/workflows/test.yml`, locally
- Delete any `.lake/test.*` left behind.
- Report:
  - the commits
  - for each item, what changed, or why it was left out
  - the coverage, as N of 10 and a percent
  - the fuzz, speed, 8 GB and rehearsal results
  - the commands you ran and their results
  - what you didn't verify
  - any bug outside these items, with a minimal reproduction, unfixed
