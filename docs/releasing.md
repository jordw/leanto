[← README](../README.md)

# Releasing leanto

The steps for a release `X.Y.Z`, in order, with the commands. The examples
use `0.3.0`; set `V` once and the commands below take it from there:

```sh
V=0.3.0
```

A release is one commit on `main` in which every place names `$V`, with
two tags on it:

- `v$V`, for leanto and the runtimes installed by Cargo, pip, Bundler and
  JitPack;
- `runtime/go/v$V`, for the Go runtime module, which Go finds by a tag
  with its directory's prefix.

Generated code needs the runtime of exactly its own leanto version, so the
versions are never bumped separately. leanto does not build when they
disagree (`Leanto/Backend/Runtime.lean`, `Leanto/Backend/TSPackage.lean`).

## Patch releases: `bin/patch-release`

A patch release (`X.Y.(Z+1)` after the latest `v*` tag) is one command, which
runs the steps below unattended, up to the two places a person must act:

```sh
bin/patch-release [--dry-run] [--from <step>] X.Y.Z <commit>...
```

It cuts `release-X.Y.Z` from the latest `v*` tag, cherry-picks the commits (in
order), runs `bin/bump-version X.Y.Z`, `bin/changelog X.Y.Z` and the commit
"Release X.Y.Z", runs `bin/test --update` and `bin/test --stamp` (the release
commit's own stamp), pushes `release-X.Y.Z` and nothing else, tags the stamped
commit `vX.Y.Z` and pushes the tag (which starts the release workflow), waits
for that run, asks JitPack to build the tag, runs
`bin/dev bin/verify-release X.Y.Z` (a registry not enabled yet is a skip), and merges the branch into local
`main`. The steps, in order, are `check fetch cut pick bump changelog commit
update stamp push tag watch jitpack verify merge`.

- **One line per step.** A failed step exits 1 and names itself. Fix what it
  said, then rerun with `--from <that step>` and the same arguments. The logs
  of the test runs and the other commands are in `${TMPDIR:-/tmp}/patch-release-X.Y.Z/`.
- **A cherry-pick that conflicts** stops at `pick`. Resolve it as git says
  (`git status`, edit, `git add`, `git cherry-pick --continue` or `--skip`),
  pick the commits after it by hand (`git cherry-pick -x <commit>...`), then
  rerun with `--from bump`.
- **`--dry-run`** does everything that is local: the cut, the picks, the bump,
  the changelog, the commit, `bin/test --update` and `--stamp`, and a merge
  test that is aborted, so `main` is untouched. It pushes nothing, tags nothing,
  waits for nothing and downloads nothing from GitHub. The branch is left for
  inspection: `git switch main && git branch -D release-X.Y.Z` discards it,
  which a real run needs before it can start (`check` refuses an existing branch).
- **What a person does:** decides to release, and pushes `main` after the
  merge. Nothing in between waits for a person: the environments need no
  approval (only an admin can push a `v*` tag, see "The environments" below),
  and `preflight` checks every file before anything is published. Pushing
  `main` after the merge: the merge names a stamp that holds only if `main` had
  nothing the release did not (the script says which, and runs nothing on `main`
  itself; `.verified` merges as a union, so a merge needs `bin/test --stamp`
  on `main`).
- **After `tag`,** the release is out of the script's hands: a failed release
  run is handled as "If it fails before `publish`" and "Once the GitHub release
  or the Go tag exists" below say. `--from` never moves a tag.

Step 6 below is what the release workflow does, and step 8 what `verify-release` checks.

## 1. Start from a green main

```sh
git switch main && git pull --ff-only
git status --short          # nothing
bin/stamp check             # .verified names this tree
gh run list --branch main --workflow test.yml --limit 1   # completed, success
```

The per-push `test` workflow only checks the verification stamp
(CONTRIBUTING.md, "The verification stamp"). So also run the full suite in
CI by hand, and wait for it:
`gh workflow run slow.yml -f what=all && gh run watch`. The corpus and
perf runs take an hour or so. `what=all` also rehearses the release path
(step 4, "Rehearsal").

## 2. Bump the version

```sh
bin/bump-version --check "$V"   # every line it would change; exit 1 if a place is missed
bin/bump-version "$V"
bin/bump-version --check "$V"   # now: every place names $V
git diff --stat
```

[`bin/bump-version`](../bin/bump-version) rewrites:

| Where | What |
|---|---|
| `lakefile.toml` | `version` (the release workflow checks the tag against it; `bin/release` names the tarballs with it) |
| `Leanto/Host.lean` | `Host.version` (`leanto --version`, the version generated code names) |
| `Leanto/Backend/Runtime.lean` | doc comments with the version and its identifier form |
| `runtime/ts/runtime.ts`, `runtime/ts/package.json` | `VERSION`; the npm package's `version` |
| `runtime/go/rt/rt.go` | `Version`, `Version_X_Y_Z` (the Go module's version is only its tag) |
| `runtime/rs/rt.rs`, `runtime/rs/Cargo.toml`, `runtime/rs/README.md` | `VERSION`, `VERSION_X_Y_Z`; the crate's `version`; the crates.io page's install lines |
| `runtime/py/leanto_rt/__init__.py`, `runtime/py/pyproject.toml` | `VERSION`, `require_version`'s `Literal`; the project's `version` and its install comment |
| `runtime/py/README.md`, `docs/python.md` | the PyPI page's and the docs' install lines (`leanto-runtime==$V`, and the git tag form) |
| `runtime/rb/lib/leanto/runtime.rb`, `runtime/rb/leanto-runtime.gemspec`, `runtime/rb/README.md` | `VERSION`; `s.version` and its install comments; the gem page's install lines (RubyGems pin and git tag form) |
| `runtime/java/leanto/rt/Rt.java`, `runtime/java/pom.xml` | `VERSION`, `VERSION_X_Y_Z`; `<version>` and the JitPack coordinates in its comment |
| `README.md`, `docs/guide.md`, `docs/typescript.md`, `runtime/ts/README.md` | the latest-release link, the `rev = "v…"` pins, `leanto --version` output, the install snippets for every language |
| `init.sh` | `ref=v…` (the release the script belongs to; `tests/init/run.sh` checks it) and the tag in its usage comment |
| `tests/runtimes/rb/Gemfile` | the tag of the gem (`tests/runtimes/run.sh` points it at a local copy) |

It leaves alone `CHANGELOG.md`, `changes/`, `docs/findings.md`, `audit/` and every line
that tells history ("after 0.2.0", "predates"). It stops, changing nothing,
in any of these cases:

- another tracked file names the old version (add that file to `PLACES`,
  or to `EXCLUDE`, in the script);
- a place no longer names it;
- a manifest would not end up with the exact version line leanto checks
  (`REQUIRED`: a manifest left at some third version).

**For 0.3.0 only**, by hand: the notes that the package installs work "from
the first release after 0.2.0 (the tag `v0.2.0` predates the layout)" become
true with this release. Reword or drop them: `README.md` (under the install
table), `docs/guide.md` ("**Availability.**"), `docs/typescript.md` ("from the
first release after 0.2.0") and `docs/limitations.md` (Packaging), and say
in `docs/typescript.md` whether `@leanto/runtime` is on npm (step 6).

## 3. Changelog

Each change since the last release is a fragment in `changes/`
(changes/README.md). Fold them into `CHANGELOG.md`:

```sh
bin/changelog            # checks every fragment, prints the section; changes nothing
bin/changelog "$V"       # writes "## [$V] - <today, UTC>" above the last release; deletes the fragments
git diff --stat CHANGELOG.md changes/
```

Read the section through once. The fragments come from different changes,
so merge entries that say the same thing, and fill in the "Breaking
changes" intro if it needs more than the default sentence. The release
workflow publishes this section as the release notes, and fails if it is
missing. Check that it is there:

```sh
awk -v v="$V" 'index($0, "## [" v "]") == 1 { on = 1; next } on && /^## \[/ { exit } on { print }' CHANGELOG.md | head
```

## 4. Build and test the bumped tree

```sh
bin/dev lake build      # leanto's version self-checks: names any runtime line that disagrees
bin/test                # generated code is regenerated (bin/gen), with the new runtimes
bin/gen-diff v<previous> --no-gen   # what changed in generated code since the last release
```

Generated code is not committed, so the bump has none to rewrite. Expect
`bin/gen-diff` to show the version in every runtime copy and version check,
and look into anything else it shows.

`tests/runtimes` installs every runtime at the new tag from a local copy of
the repository (with GitHub's layout and tags), and `tests/npm` installs the
packed npm tarball. A version left behind fails there. Then build the
release locally once, as the workflow will:

```sh
bin/release             # dist/leanto-$V-linux-<arch>.tar.gz, dist/leanto-runtime-$V.tgz,
                        # the PyPI pair dist/leanto_runtime-$V.tar.gz,
                        # dist/leanto_runtime-$V-py3-none-any.whl, the RubyGems gem
                        # dist/leanto-runtime-$V.gem and the crates.io package
                        # dist/leanto-runtime-$V.crate
ls dist/
```

**Rehearsal.** The `release` job in [`slow.yml`](../.github/workflows/slow.yml)
runs this `bin/release` on a fresh x64 runner, with no tag, and checks what
it packs. `dist/` must hold exactly the five files above (the binary, the npm
tarball, the PyPI pair, the gem and the `.crate`), and the packed binary's `--version`, the npm
tarball's install, the wheel's install and the gem's install into a clean
`GEM_HOME` must print `$V`.
Run it before tagging whenever the release path has changed
(`gh workflow run slow.yml -f what=release && gh run watch`). It publishes
nothing and needs no secrets.

## 5. Commit, push, tag

```sh
git add -A && git commit -m "Release $V"
bin/test --stamp        # the release commit's own stamp (release.yml checks it)
git push origin main
gh run watch "$(gh run list --branch main --workflow test.yml --limit 1 --json databaseId -q '.[0].databaseId')"
git tag -a "v$V" -m "leanto $V"
git push origin "v$V"
```

Tag only after `test` has passed on that commit, which means its stamp
matches. Don't push `runtime/go/v$V` yourself; the release workflow pushes
it after the GitHub release succeeds.

## 6. The release workflow

Pushing `v$V` runs [`release`](../.github/workflows/release.yml). Running it
by hand (`workflow_dispatch`, e.g. `gh workflow run release.yml --ref "v$V"`)
**only builds the tarballs and keeps them as workflow artifacts**: the
`publish`, `npm`, `pypi`, `rubygems` and `crates` jobs all require
`github.event_name == 'push'` as well as the tag ref (and, for `pypi`,
`rubygems` and `crates`, the repository variables below), so no manual run, on any ref,
publishes or releases anything.

### Protected environments (once, before enabling publishing)

Publishing is Trusted Publishing from the `npm`, `pypi`, `rubygems` and `crates`
jobs, and each job runs in a GitHub environment of the same name. Create all four
environments before enabling publishing (the npm Trusted Publisher, the
`PYPI_TRUSTED_PUBLISHING`, `RUBYGEMS_TRUSTED_PUBLISHING` and
`CRATES_TRUSTED_PUBLISHING` variables), with exactly these settings, for each of `npm`, `pypi`,
`rubygems` and `crates` (Settings → Environments → New environment):

1. Name: `npm` (resp. `pypi`, `rubygems`, `crates`) — it must match the environment
   named in the registry's trusted publisher list below (items 4 to 7;
   and [proposals/pypi-package.md](../proposals/pypi-package.md),
   [proposals/rubygems-package.md](../proposals/rubygems-package.md),
   [proposals/crates-package.md](../proposals/crates-package.md)).
2. Deployment branches and tags: choose **Selected branches and tags** and
   add the single tag pattern `v*`. No branch may deploy: a branch ref can
   never be a release, and the pattern keeps it that way even if a job's
   `if:` is ever loosened.
3. No required reviewers, wait time 0. The human gate is the tag itself: a
   repository ruleset ("Release tags (v*): admins only": creation, update,
   deletion and force-push of `refs/tags/v*` restricted, repository admins
   bypass) means only an admin can create the tag a publish runs from, and
   `preflight` (the release run) checks every file before anything is
   published. Publishing is irreversible (a version can be uploaded once), so
   deleting that ruleset needs required reviewers back on all four
   environments. (Until 0.7.3 the environments had required reviewers instead:
   every publish waited for a click.)
4. No environment secrets: no job needs one (Trusted Publishing mints
   a short-lived token from the job's OIDC token). Do not create an
   `NPM_TOKEN`, a `PYPI_TOKEN`, a RubyGems API token or a `CARGO_REGISTRY_TOKEN`.

These settings cannot be created from a workflow or a script; they are a
one-time owner action in the GitHub UI (or the Environments API with an
admin token). Verify afterwards: the run of a manual dispatch on a tag
still only builds artifacts (step 6 above), and `gh api
repos/OWNER/REPO/rulesets` lists the tag ruleset as active.

The registries' trusted publishers, one-time setup by the owner (the full
checklists are in the proposals: [pypi-package.md](../proposals/pypi-package.md),
[rubygems-package.md](../proposals/rubygems-package.md),
[crates-package.md](../proposals/crates-package.md)):

4. npm: a Trusted Publisher connection for `@leanto/runtime` bound to
   `jordw/leanto`, workflow `release.yml`, environment `npm`.
5. PyPI: a pending publisher for `leanto-runtime` (the project does not
   exist yet): owner `jordw`, repository `leanto`, workflow `release.yml`,
   environment `pypi`; then the repository variable
   `PYPI_TRUSTED_PUBLISHING=enabled`.
6. RubyGems: a pending trusted publisher for `leanto-runtime` (the gem
   does not exist yet): GitHub owner `jordw`, repository `leanto`, workflow
   `release.yml`, environment `rubygems`; then the repository variables
   `RUBYGEMS_TRUSTED_PUBLISHING=enabled` and `RUBYGEMS_OWNER_ID=<the
   RubyGems account ID shown for the pending publisher>` (needed only for
   the first push through the pending publisher; delete it afterwards).
7. crates.io: a trusted publisher for `leanto-runtime` (the crate exists as
   the maintainer's `0.0.1` placeholder, so this is a normal, not a pending,
   publisher): owner `jordw`, repository `leanto`, workflow `release.yml`,
   environment `crates`; then the repository variable
   `CRATES_TRUSTED_PUBLISHING=enabled`.

That pushed tag's run then:

1. `linux` (`ubuntu-latest`, `ubuntu-24.04-arm`): `bin/release` in the dev
   image, which builds `leanto-$V-linux-x64.tar.gz` and
   `leanto-$V-linux-arm64.tar.gz`, each smoke-tested against `tests/host`.
   On x64 it also builds `leanto-runtime-$V.tgz` (`runtime/ts/pack.sh`), the
   PyPI pair `leanto_runtime-$V.tar.gz` and
   `leanto_runtime-$V-py3-none-any.whl` (`runtime/py/pack.sh`), and the
   RubyGems gem `leanto-runtime-$V.gem` (`runtime/rb/pack.sh`), and the
   crates.io package `leanto-runtime-$V.crate` (`cargo package` of
   `runtime/rs`).
2. `macos`: `bin/release --native` builds `leanto-$V-darwin-arm64.tar.gz`.
   The `generated` job, beside `linux` and `macos`, runs `bin/gen` and packs the generated tree
   (`bin/gen --list`), because nothing on the push path builds it. The
   Linux jobs load the dev image from the layer cache `slow.yml` saves on
   `main` (a tag's run reads only its own and `main`'s caches), so a
   release right after a `docker/` change, before the nightly run, builds
   the image from scratch (about 6 minutes; `gh workflow run slow.yml -f
   what=release` first saves both caches).
3. `assemble` (after `linux` and `macos`, for a pushed tag only): checks
   the tagged tree's verification stamp (`bin/stamp check`), that the tag is
   `v` + `lakefile.toml`'s version and that `CHANGELOG.md` has its section.
   It takes the release's files from the platform jobs, adds
   `leanto-$V-generated.tar.gz` (the `generated` job's tree of the tagged
   commit, so users can diff versions), writes `SHA256SUMS` and keeps the set
   as the `release-dist` artifact.
4. `preflight` (after `assemble`): every check that can fail, on that exact set,
   and publishes nothing. `sha256sum -c SHA256SUMS`; the `.crate` through
   `bin/crates-upload --dry-run` against the sums; `npm publish --dry-run` of
   the tarball (after reading its version); the Java build as JitPack makes it,
   `mvn -f runtime/java/pom.xml package` on JDK 21 and Maven 3.6.3 or newer
   (`jitpack.yml`); and, while their variables are enabled, the PyPI check
   (`twine check --strict`, the wheel installs and reports `$V`) and the RubyGems
   check (the gem installs from its file and reports `$V`).
5. `publish` (after `preflight`): checks the `release-dist` set again with
   `sha256sum -c`, creates the GitHub release with all of it, with its notes from
   `CHANGELOG.md`, and pushes `runtime/go/v$V`. Nothing is released from a
   set that `preflight` has not checked.
6. `npm`: publishes `leanto-runtime-$V.tgz` to npm as `@leanto/runtime`,
   using npm Trusted Publishing. npm mints a short-lived token from the
   job's GitHub OIDC token (`id-token: write`), so no long-lived
   `NPM_TOKEN` secret is stored, and the same token signs the package's
   provenance. This requires a Trusted Publisher connection on npm, bound
   to this repository and its `npm` environment. Without the connection
   the publish fails and nothing is published.
7. `pypi`: publishes the PyPI pair as `leanto-runtime` to PyPI, by PyPI
   Trusted Publishing (OIDC, no token), like `npm`. It runs only when the
   repository variable `PYPI_TRUSTED_PUBLISHING` is `enabled`: until a person
   has set up the pypi.org publisher and the variable (the checklist,
   [proposals/pypi-package.md](../proposals/pypi-package.md), "What a person
   must do once"), the job is skipped and nothing reaches PyPI. It checks the
   files' version, runs `twine check --strict`, and installs the wheel from
   its file before it publishes.
8. `rubygems`: publishes `leanto-runtime-$V.gem` to RubyGems, by RubyGems
   Trusted Publishing (OIDC, no token), like `npm` and `pypi`. It runs only
   when the repository variable `RUBYGEMS_TRUSTED_PUBLISHING` is `enabled`:
   until a person has set up the RubyGems pending trusted publisher and the
   variables (the checklist,
   [proposals/rubygems-package.md](../proposals/rubygems-package.md), "What a
   person must do once"), the job is skipped and nothing reaches RubyGems.
   It checks the gem's version, installs it from its file into a clean
   `GEM_HOME`, configures credentials with
   `rubygems/configure-rubygems-credentials`, and `gem push`es the file.

9. `crates`: publishes `leanto-runtime-$V.crate` to crates.io, by crates.io
   Trusted Publishing (OIDC, no token), like `npm` and `pypi`. It runs only
   when the repository variable `CRATES_TRUSTED_PUBLISHING` is `enabled`:
   until a person has bound the crate's trusted publisher to this workflow
   and set the variable (the checklist,
   [proposals/crates-package.md](../proposals/crates-package.md), "What a
   person must do once"), the job is skipped and nothing reaches crates.io.
   The `leanto-runtime` name there is the maintainer's `0.0.1` placeholder,
   so the first real upload is this release's version. It downloads the
   released `SHA256SUMS`, runs `bin/crates-upload --dry-run` (validates the
   whole publish body offline, no token), then uploads with the
   short-lived Trusted Publishing token. `bin/crates-upload` PUTs the
   packed `.crate` bytes themselves to crates.io's publish API after
   checking their sha256 against `SHA256SUMS`: it never unpacks and
   re-packages the crate, because that changes its bytes (measured: a
   re-packaged `leanto-runtime` `.crate` hashes differently, dropping
   `.cargo_vcs_info.json` and rewriting `Cargo.toml.orig`), which would
   leave crates.io holding a file `SHA256SUMS` does not name.

```sh
gh run watch "$(gh run list --workflow release.yml --limit 1 --json databaseId -q '.[0].databaseId')"
gh release view "v$V" --json assets -q '.assets[].name'
# leanto-$V-darwin-arm64.tar.gz leanto-$V-linux-arm64.tar.gz leanto-$V-linux-x64.tar.gz
# leanto-$V-generated.tar.gz leanto-runtime-$V.tgz leanto_runtime-$V.tar.gz
# leanto_runtime-$V-py3-none-any.whl leanto-runtime-$V.gem leanto-runtime-$V.crate SHA256SUMS
git ls-remote --tags origin "v$V" "runtime/go/v$V"   # both, on the same commit
npm view "@leanto/runtime@$V" version   # Trusted Publishing: the OIDC token mints the npm token; no NPM_TOKEN secret
pip index versions leanto-runtime       # once the pypi job has run (PYPI_TRUSTED_PUBLISHING): $V is listed
gem list -r -a leanto-runtime             # once the rubygems job has run (RUBYGEMS_TRUSTED_PUBLISHING): $V is listed
cargo search leanto-runtime             # once the crates job has run (CRATES_TRUSTED_PUBLISHING): $V is listed (the 0.0.1 placeholder is not it)
```

If it fails before `publish`, nothing was published. Fix it on `main`,
then move the tag: `git tag -d "v$V" && git push origin ":refs/tags/v$V"`,
tag again, and push.

Once the GitHub release or the Go tag exists, never move the tag, because
Go's checksum database and JitPack remember the first commit. Release
`X.Y.(Z+1)` instead.

If only `npm` failed, publish the attached tarball by hand:
`gh release download "v$V" -p 'leanto-runtime-*.tgz' -D /tmp/rel &&
npm publish "/tmp/rel/leanto-runtime-$V.tgz" --access public`. An npm
version can be published only once. A hand publish has no provenance,
because `--provenance` needs the workflow's OIDC token; rerunning the
failed `npm` job with `gh run rerun --failed` keeps it.

If only `pypi` failed, first check whether PyPI already has `$V`
(`pip index versions leanto-runtime`): a version can be uploaded once. If it
does not, `gh run rerun --failed` reruns the job and keeps the workflow's
attestation. If the rerun cannot succeed, upload the release's files by hand,
with an API token for this project that you create on pypi.org for the one
upload and revoke after it:
`gh release download "v$V" -p 'leanto_runtime-*' -D /tmp/rel &&
python3 -m twine upload /tmp/rel/leanto_runtime-$V*`. A hand upload has no
attestation, because only the workflow's OIDC token signs one.

If only `rubygems` failed, first check whether RubyGems already has `$V`
(`gem list -r -a leanto-runtime`): a version can be published once. If it
does not, `gh run rerun --failed` reruns the job. If the rerun cannot
succeed, push the release's gem by hand, with an API token for this gem
that you create on rubygems.org for the one push and revoke after it:
`gh release download "v$V" -p 'leanto-runtime-*.gem' -D /tmp/rel &&
gem push "/tmp/rel/leanto-runtime-$V.gem"`. A hand push has no trusted
publishing attestation.

If only `crates` failed, first check whether crates.io already has `$V`
(`cargo search leanto-runtime` is not proof; the crate page is): a version
can be uploaded once. If it does not, `gh run rerun --failed` reruns the job
(the token is re-minted, so the rerun keeps Trusted Publishing). There is
no hand-upload fallback that keeps the trusted-publisher binding; do not
upload with a long-lived token — fix the job and rerun it.

If the Go tag push failed, push it by hand:
`git tag "runtime/go/v$V" "v$V^{commit}" && git push origin "runtime/go/v$V"`.
Do not rerun the `publish` job after its GitHub release exists: the rerun
fails at `gh release create`, so the jobs that need `publish` (`crates`,
`npm`, `pypi`, `rubygems`) are skipped again. A late `publish` failure
therefore leaves crates.io without `$V` (it has no hand fallback): push the
Go tag by hand as above, then publish the next patch version for the crate.

## 7. JitPack

JitPack builds `runtime/java` from the tag (`jitpack.yml`) the first time
someone asks for it. Its build environment changes without notice (0.7.0's
failed on a pom that had built for 0.6.0), and a tag cannot be rebuilt with
new files, so before tagging, have it build the release commit: push it to
a throwaway branch, then
`curl -fsS "https://jitpack.io/com/github/jordw/leanto/<10-char sha>/leanto-<10-char sha>.pom" -o /dev/null`
(repeat until exit 0; read `.../<sha>/build.log` if it fails) and delete
the branch. After the tag, ask for the tag's build too. Ask for it now, so the first user does not wait or hit
a failed build:

```sh
curl -fsS "https://jitpack.io/com/github/jordw/leanto/v$V/leanto-v$V.pom" -o /dev/null; echo $?
curl -fsS "https://jitpack.io/com/github/jordw/leanto/v$V/build.log" | tail -20
```

The first request starts the build and may time out. Repeat until the
`.pom` is there (exit 0) and the build log ends in success. JitPack caches a
failed build. To retry, open `https://jitpack.io/#jordw/leanto`, pick the
tag and read the log; after fixing the problem (which needs a new tag),
press "Get it" again.

## 8. Install from the real tag, every language

```sh
bin/verify-release "$V" --strict    # the dev image has every toolchain: bin/dev bin/verify-release "$V" --strict
```

[`bin/verify-release`](../bin/verify-release) does this step in one script.
It downloads the release's binary tarball and `SHA256SUMS`, checks the
checksum and runs `leanto --version`. Then it installs the runtime from the
tag in every language, each in an empty directory with no leanto checkout
nearby:
TypeScript (the release's tarball, then `@leanto/runtime` from npm when it is
published), Go (`runtime/go/v$V`), Rust (a git dependency at `v$V`), Python
3.12+ (from git at `v$V`, then `leanto-runtime==$V` from PyPI when it is
published; the files PyPI serves are checked against the release's
`SHA256SUMS` first, and a missing version fails rather than skips when
`PYPI_TRUSTED_PUBLISHING` is `enabled`, as `verify-release.yml` passes
that repository variable through), Ruby (from git at `v$V`, then
`leanto-runtime $V` from RubyGems when it is published; the gem RubyGems
lists is checked against the release's `SHA256SUMS` first, and a missing
version fails rather than skips when `RUBYGEMS_TRUSTED_PUBLISHING` is
`enabled`, as `verify-release.yml` passes that variable through too), Rust
(also checked against crates.io once `leanto-runtime $V` is published
there: the `.crate` it serves is checked against `SHA256SUMS` and the
index's checksum first, and a missing version fails rather than skips when
`CRATES_TRUSTED_PUBLISHING` is `enabled`),
Java (JitPack, which must have built the tag: step 7) and a Lake
host project that requires leanto at `v$V`. Each prints its `VERSION`, which
must be `$V`. A failed install fails the run, naming the language and the
step. A language whose toolchain is missing is reported as SKIPPED, with
the reason. `--strict` makes any skip a failure, and `--only ts,go,...`
runs a subset of the languages.

To run it in CI after the release (it gates nothing):
`gh workflow run verify-release.yml -f version="$V" && gh run watch`.
The weekly `slow.yml` job `release-tags` also runs `bin/verify-release` on the
latest `vX.Y.Z` release tag (or `gh workflow run slow.yml -f what=release-tags
-f version="$V"`), so a published release that stops installing is reported
automatically; registry versions whose trusted publishing is still disabled
are reported as SKIPPED, and enabled ones fail when missing.

If the script itself is broken, do it by hand. Run each install in an
empty directory; each must print `$V`. The exact commands are the `lang_*`
functions in the script:

```sh
cd "$(mktemp -d)"
gh release download "v$V" -R jordw/leanto -p "leanto-$V-linux-x64.tar.gz" -p SHA256SUMS
sha256sum --ignore-missing -c SHA256SUMS
tar xzf "leanto-$V-linux-x64.tar.gz" && "leanto-$V-linux-x64/bin/leanto" --version
# TypeScript: npm install the release's leanto-runtime-$V.tgz; then import("@leanto/runtime")
# Go:         go get github.com/jordw/leanto/runtime/go@v$V           (runtime/go/v$V tag)
# Rust:       leanto-runtime = { git = "https://github.com/jordw/leanto", tag = "v$V" }
#             (or leanto-runtime = "=$V" from crates.io, pinned exactly)
# Python:     pip install "leanto-runtime==$V"   (PyPI, once published), or the git form:
#             pip install "leanto-runtime @ git+https://github.com/jordw/leanto@v$V#subdirectory=runtime/py"
# Ruby:       gem "leanto-runtime", "~> $V"   (RubyGems, once published), or the git form:
#             gem "leanto-runtime", git: "https://github.com/jordw/leanto", tag: "v$V", glob: "runtime/rb/*.gemspec"
# Java:       mvn dependency:get -DremoteRepositories=https://jitpack.io -Dartifact=com.github.jordw:leanto:v$V
# Lake:       a host project with the release's lean-toolchain and [[require]] leanto, rev = "v$V"
```

The full check compiles generated code and runs it against each installed
runtime. `tests/runtimes/run.sh` does this against a local copy. For the
real tag, follow [guide.md](guide.md#install-the-runtime) in a fresh
project, with `leanto gen … --runtime package` for each language.

## 9. After the release

- `docs/findings.md`: note what the installs in step 8 found, dated.
- Announce with the release link; the README's status line already points
  at `v$V`.
