# Leanto 0.8 release handoff

Audited local and remote main at `e58ca573` on 2026-12-17. The binary
still reports 0.7.3. **Hold the 0.8.0 tag.** The test stamp passed, but
the tag workflow invokes a deleted script. No release rehearsal, tag,
registry upload or production validation was performed.

Read AGENTS.md and CONTRIBUTING.md first. Recheck HEAD for intervening
fixes. Update the table with the fixing commit and verification evidence
as each item closes. This handoff does not authorize publication.

| ID | Priority | Status | Done when |
| --- | --- | --- | --- |
| R1 | Blocker | Open | Every required release artifact can be built and assembled from a clean checkout. |
| R2 | High | Open | The runtime strategy is consistent across generation, distribution, installation and verification. |
| R3 | High | Open | The release notes and user instructions describe only features shipped in 0.8. |
| R4 | Release gate | Pending R1–R3 | Rehearsal passes and the final versioned tree has a valid stamp and green CI. |

## R1. Repair the generated archive job

[release.yml](../../.github/workflows/release.yml) lines 148–153 run
`bin/gen` and `bin/gen --list`. Commit `e0866e2b` removed that script.
The assembly job requires `generated` at line 183 and downloads and
renames its archive at lines 228–236. A tag cannot reach publication.

Run from the repository root to reproduce on the audited revision.

```sh
git ls-files --error-unmatch bin/gen
rnav files 'bin/gen' 'generated' --in .github/workflows/release.yml
python3 -B tests/workflows/check_release_gates.py
```

The first command fails. The gate test passes because it checks publication
conditions and ordering. Add a regression check for missing release commands.
Either produce the archive with the current compiler or retire it and remove
the job, dependency, download, archive expectations and associated docs.
Preserve tag-only publication and preflight checks.

## R2. Decide which runtimes ship

[The generator](../../Leanto/Small/Gen.lean) writes runtime files from
Leanto/Small alongside the output. [bin/release](../../bin/release) and
the registry jobs still package the separate runtime/ implementations.
For example, [generated TypeScript](../../Leanto/Small/ts/rt.ts) uses
`null` for an empty list. [The npm source](../../runtime/ts/runtime.ts)
uses a tagged object. The tarball README in bin/release lines 105–108
advertises an option the current CLI rejects.

With the examples built, reproduce in Docker using temporary output.

```sh
bin/dev --dev lake build -q Examples.Cart Proofs.FeatureFlags leanto
bin/dev --dev bash -ec '
  b=/work/.lake/build/bin/leanto
  out=$(mktemp -d)
  "$b" gen Examples.Cart --to ts --out "$out/cart" --no-codecs
  test -f "$out/cart/rt.ts"
  "$b" gen Examples.Cart --to ts --out "$out/pkg" --ts-runtime package
'
```

The bundled case passed. The package command exited 2 with usage text.
This audit did not test every registry package for compatibility.

**Recommendation for 0.8, pending maintainer decision.** Ship bundled
runtimes only. If adopted, reconcile bin/release, bin/verify-release,
bin/bump-version, release and verification workflows, registry jobs,
Go submodule tagging, artifact lists, checksum checks and installation docs.
Keep checks for all artifacts that still ship. If packages remain supported,
compile and run freshly generated modules against the exact release packages
for each advertised target. Checking package version strings alone misses
representation mismatches.

## R3. Reconcile migration notes and CLI examples

Run `bin/changelog`. All 66 fragments parsed on the audit date, but several
advertise removed options including `--validate` and `--require-proved`.
Review changes/ against [the actual parser](../../Leanto/Small/Gen.lean)
and the removal fragment, `changes/old-compiler-removed.md` (fragments were deleted on 2026-12-17; it is in git history).
Use the changelog tooling for assembly. Review the [README](../../README.md)
lines 326–345, [guide](../../docs/guide.md), language guides, installer,
tarball README and [release procedure](../../docs/releasing.md). The version
bump would otherwise label 0.8 itself the earlier generator.

Include a 0.7 migration example covering regeneration, linked lists,
JSON text codecs, changed imports, unsupported Lean constructs and removed
commands. Distinguish mandatory translation proofs from optional business
specification requirements. Document the remaining trust assumptions in
[findings](../../docs/findings.md) under the 2026-12-17 small-core entry.
Run the published examples against the staged binary.

## R4. Rehearse and verify

At audit time `bin/stamp check` verified tree `960e99120823` with all 11
default lanes, `full no`. [Push CI passed](https://github.com/jordw/leanto/actions/runs/50108406032).
This includes the billing, refund and consent samples. It does not establish
production performance. The previous run need not be repeated on that tree.

- [ ] Run `bin/bump-version --check 0.8.0` and `bin/changelog` after fixes.
      The original dry run identified 25 files and reported nothing missed.
- [ ] Rehearse from a clean disposable checkout. Run `bin/release` and
      check the staged binary, generated examples and intended artifact list.
      Exercise the archive and assembly steps separately. Manual dispatch
      skips tag-only assembly and publication. Never use a live tag as a test.
- [ ] Repeat the negative contract check below. On the audited revision it
      exited 1 naming the unspecced fnv1a function and wrote no output.
- [ ] Once release preparation is authorized, follow the updated release
      procedure for the bump and changelog. Stamp the final committed
      release tree with `bin/test --stamp`, verify `bin/stamp check` and
      confirm push CI for that exact revision before tagging.

```sh
bin/dev --dev bash -ec '
  out=$(mktemp -d)
  rc=0
  /work/.lake/build/bin/leanto gen Examples.FeatureFlags --to ts \
    --out "$out/strict" --proofs Specs.FeatureFlags Proofs.FeatureFlags \
    --require-spec=all || rc=$?
  test "$rc" = 1
  test ! -e "$out/strict"
'
```
