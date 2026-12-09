[← README](../README.md)

# Releasing leanto

The steps for a release `X.Y.Z`, in order, with the commands. The examples
use `0.3.0`; set `V` once and the commands below take it from there:

```sh
V=0.3.0
```

A release is one commit on `main` that every place names `$V` in, and two
tags on it: `v$V` (leanto, and the runtimes installed by Cargo, pip, Bundler
and JitPack) and `runtime/go/v$V` (the Go runtime module, which Go finds by a
tag with its directory's prefix). Generated code needs the runtime of exactly
its leanto version, so the versions are never bumped separately: leanto does
not build when they disagree (`Leanto/Backend/Runtime.lean`,
`Leanto/Backend/TSPackage.lean`).

## 1. Start from a green main

```sh
git switch main && git pull --ff-only
git status --short          # nothing
bin/stamp check             # .verified names this tree
gh run list --branch main --workflow test.yml --limit 1   # completed, success
```

The per-push `test` only checks the verification stamp (CONTRIBUTING.md,
"The verification stamp"), so also run the full suite in CI by hand and wait
for it (`gh workflow run slow.yml -f what=all && gh run watch`); the
corpus and perf take an hour or so. The release path is rehearsed too
(step 4, "Rehearsal"): `what=all` includes it.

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
| `runtime/rs/rt.rs`, `runtime/rs/Cargo.toml` | `VERSION`, `VERSION_X_Y_Z`; the crate's `version` |
| `runtime/py/leanto_rt/__init__.py`, `runtime/py/pyproject.toml` | `VERSION`, `require_version`'s `Literal`; the project's `version` and its install comment |
| `runtime/rb/lib/leanto/runtime.rb`, `runtime/rb/leanto-runtime.gemspec` | `VERSION`; `s.version` and its install comment |
| `runtime/java/leanto/rt/Rt.java`, `runtime/java/pom.xml` | `VERSION`, `VERSION_X_Y_Z`; `<version>` and the JitPack coordinates in its comment |
| `README.md`, `docs/guide.md`, `docs/typescript.md`, `runtime/ts/README.md` | the latest-release link, the `rev = "v…"` pins, `leanto --version` output, the install snippets for every language |
| `init.sh` | `ref=v…` (the release the script belongs to; `tests/init/run.sh` checks it) and the tag in its usage comment |
| `tests/runtimes/rb/Gemfile` | the tag of the gem (`tests/runtimes/run.sh` points it at a local copy) |

It leaves alone `CHANGELOG.md`, `changes/`, `docs/findings.md`, `audit/` and every line
that tells history ("after 0.2.0", "predates"). It stops, changing nothing,
when another tracked file names the old version (add that file to `PLACES`,
or `EXCLUDE` in the script), when a place no longer names it,
or when a manifest would not end up with the exact version line leanto
checks (`REQUIRED`: a manifest left at some third version).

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

Read the section through once: fragments are written by different changes,
so merge entries that say the same thing and fill the "Breaking changes"
intro if it needs more than the default sentence. The release workflow
publishes that section as the release notes and fails without it. Check:

```sh
awk -v v="$V" 'index($0, "## [" v "]") == 1 { on = 1; next } on && /^## \[/ { exit } on { print }' CHANGELOG.md | head
```

## 4. Build and test the bumped tree

```sh
bin/dev lake build      # leanto's version self-checks: names any runtime line that disagrees
bin/test                # generated code is regenerated (bin/gen), with the new runtimes
bin/gen-diff v<previous> --no-gen   # what changed in generated code since the last release
```

Generated code is not committed, so the bump has none to rewrite; expect
`bin/gen-diff` to show the version in every runtime copy and version check,
and look at anything else it shows.
`tests/runtimes` installs every runtime at the new tag from a local copy of
the repository (with GitHub's layout and tags), and `tests/npm` installs the
packed npm tarball, so a version left behind fails there. Then build the
release locally once, as the workflow will:

```sh
bin/release             # dist/leanto-$V-linux-<arch>.tar.gz and dist/leanto-runtime-$V.tgz
ls dist/
```

**Rehearsal.** The `release` job in [`slow.yml`](../.github/workflows/slow.yml)
runs this `bin/release` on a fresh x64 runner, with no tag, and checks what
it packs: `dist/` holds exactly the two files above, the packed binary's
`--version` and the npm tarball's install print `$V`. Run it before tagging
whenever the release path changed (`gh workflow run slow.yml -f what=release
&& gh run watch`). It publishes nothing and needs no secrets.

## 5. Commit, push, tag

```sh
git add -A && git commit -m "Release $V"
bin/test --stamp        # the release commit's own stamp (release.yml checks it)
git push origin main
gh run watch "$(gh run list --branch main --workflow test.yml --limit 1 --json databaseId -q '.[0].databaseId')"
git tag -a "v$V" -m "leanto $V"
git push origin "v$V"
```

Tag only after `test` passed on that commit (its stamp matches). Do not push `runtime/go/v$V`
yourself: the release workflow does, after the GitHub release succeeded.

## 6. The release workflow

Pushing `v$V` runs [`release`](../.github/workflows/release.yml):

1. `linux` (`ubuntu-latest`, `ubuntu-24.04-arm`): `bin/release` in the dev
   image: `leanto-$V-linux-x64.tar.gz`, `leanto-$V-linux-arm64.tar.gz`, each
   smoke-tested against `tests/host`; on x64 also `leanto-runtime-$V.tgz`
   (`runtime/ts/pack.sh`).
2. `macos`: `bin/release --native`: `leanto-$V-darwin-arm64.tar.gz`.
   The x64 job also runs `bin/gen` and packs the generated tree
   (`bin/gen --list`), since nothing on the push path builds it.
3. `publish`: checks that the tagged tree has a matching verification stamp
   (`bin/stamp check`) and that the tag is `v` + `lakefile.toml`'s
   version, takes the release notes from `CHANGELOG.md`, adds
   `leanto-$V-generated.tar.gz` (the x64 job's generated tree of the
   tagged commit, so users can diff versions),
   writes `SHA256SUMS`, creates the GitHub release with all of them, then
   pushes `runtime/go/v$V`.
4. `npm`: publishes `leanto-runtime-$V.tgz` to npm as `@leanto/runtime`, by
   npm Trusted Publishing: npm mints a short-lived token from the job's
   GitHub OIDC token (`id-token: write`), so no long-lived `NPM_TOKEN`
   secret is stored, and the same token signs the package's provenance
   automatically. Requires the Trusted Publisher connection on npm bound to
   this repository and its `npm` environment; without the connection the
   publish fails and nothing is published.

```sh
gh run watch "$(gh run list --workflow release.yml --limit 1 --json databaseId -q '.[0].databaseId')"
gh release view "v$V" --json assets -q '.assets[].name'
# leanto-$V-darwin-arm64.tar.gz leanto-$V-linux-arm64.tar.gz leanto-$V-linux-x64.tar.gz
# leanto-$V-generated.tar.gz leanto-runtime-$V.tgz SHA256SUMS
git ls-remote --tags origin "v$V" "runtime/go/v$V"   # both, on the same commit
npm view "@leanto/runtime@$V" version   # Trusted Publishing: the OIDC token mints the npm token; no NPM_TOKEN secret
```

If it fails before `publish`, fix it on `main`, then move the tag (nothing
was published): `git tag -d "v$V" && git push origin ":refs/tags/v$V"`, tag
again, push. Once the GitHub release or the Go tag exists, never move the
tag (Go's checksum database and JitPack remember the first commit): release
`X.Y.(Z+1)` instead. If only `npm` failed, publish the attached tarball by
hand: `gh release download "v$V" -p 'leanto-runtime-*.tgz' -D /tmp/rel &&
npm publish "/tmp/rel/leanto-runtime-$V.tgz" --access public` (an npm
version can be published only once; `--provenance` needs the workflow's OIDC
token, so a hand publish has none: rerunning the failed `npm` job with
`gh run rerun --failed` keeps it). If the Go tag push failed:
`git tag "runtime/go/v$V" "v$V^{commit}" && git push origin "runtime/go/v$V"`.

## 7. JitPack

JitPack builds `runtime/java` from the tag (`jitpack.yml`) the first time
someone asks for it. Ask for it now, so the first user does not wait or hit
a failed build:

```sh
curl -fsS "https://jitpack.io/com/github/jordw/leanto/v$V/leanto-v$V.pom" -o /dev/null; echo $?
curl -fsS "https://jitpack.io/com/github/jordw/leanto/v$V/build.log" | tail -20
```

The first request starts the build and may time out; repeat until the `.pom`
is there (exit 0) and the build log ends in success. A failed build is
cached: open `https://jitpack.io/#jordw/leanto`, pick the tag, read the log,
and press "Get it" again after fixing (which needs a new tag).

## 8. Install from the real tag, every language

```sh
bin/verify-release "$V" --strict    # the dev image has every toolchain: bin/dev bin/verify-release "$V" --strict
```

[`bin/verify-release`](../bin/verify-release) is this step as one script.
It downloads the release's binary tarball and `SHA256SUMS` and checks the
checksum, runs `leanto --version`, then installs the runtime in every language
from the tag, each in an empty directory with no checkout of leanto around:
TypeScript (the release's tarball, then `@leanto/runtime` from npm when it is
published), Go (`runtime/go/v$V`), Rust (a git dependency at `v$V`), Python
3.12+, Ruby, Java (JitPack, which must have built the tag: step 7) and a Lake
host project that requires leanto at `v$V`. Each prints its `VERSION`, which
must be `$V`. A failed install fails the run naming the language and the step.
A language whose toolchain is missing is SKIPPED with the reason, and
`--strict` makes any skip a failure; `--only ts,go,...` runs some languages.

In CI, after the release (it gates nothing):
`gh workflow run verify-release.yml -f version="$V" && gh run watch`.

By hand, if the script is what is broken (each install in an empty directory,
each must print `$V`; the exact commands are the `lang_*` functions in the
script):

```sh
cd "$(mktemp -d)"
gh release download "v$V" -R jordw/leanto -p "leanto-$V-linux-x64.tar.gz" -p SHA256SUMS
sha256sum --ignore-missing -c SHA256SUMS
tar xzf "leanto-$V-linux-x64.tar.gz" && "leanto-$V-linux-x64/bin/leanto" --version
# TypeScript: npm install the release's leanto-runtime-$V.tgz; then import("@leanto/runtime")
# Go:         go get github.com/jordw/leanto/runtime/go@v$V           (runtime/go/v$V tag)
# Rust:       leanto-rt = { git = "https://github.com/jordw/leanto", tag = "v$V" }
# Python:     pip install "leanto-runtime @ git+https://github.com/jordw/leanto@v$V#subdirectory=runtime/py"
# Ruby:       gem "leanto-runtime", git: "https://github.com/jordw/leanto", tag: "v$V", glob: "runtime/rb/*.gemspec"
# Java:       mvn dependency:get -DremoteRepositories=https://jitpack.io -Dartifact=com.github.jordw:leanto:v$V
# Lake:       a host project with the release's lean-toolchain and [[require]] leanto, rev = "v$V"
```

The full check, generated code compiled and run against each installed
runtime, is what `tests/runtimes/run.sh` does against a local copy; for the
real tag, follow [guide.md](guide.md#install-the-runtime) in a fresh project
with `leanto gen … --runtime package` for each language.

## 9. After the release

- `docs/findings.md`: note what the installs in step 8 found, dated.
- Announce with the release link; the README's status line already points
  at `v$V`.
