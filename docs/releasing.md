[← README](../README.md)

# Releasing leanto

A release `X.Y.Z` is one commit on `main` that names `X.Y.Z` everywhere,
tagged `vX.Y.Z`. The tag starts `.github/workflows/release.yml`, which builds
the standalone binary for linux-x64, linux-arm64 and darwin-arm64 and
publishes a GitHub release: the three tarballs, their `SHA256SUMS`, and the
version's section of `CHANGELOG.md` as notes. There are no runtime packages:
`leanto gen` writes the runtime next to the code it generates.

Each platform also uploads Lake's build archive of the package
(`leanto-<Lean platform triple>.tar.gz`, from `lake pack` in `bin/release`),
beside the tarballs and in `SHA256SUMS`. `lakefile.toml` sets `releaseRepo`
and `preferReleaseBuild`, so a host that requires leanto at the tag downloads
and unpacks it on `lake build` instead of compiling leanto, and compiles from
source, with a warning, when the archive is missing for its platform or tag.
Lake does not read `SHA256SUMS`, so the host does not checksum it. The name
has no Lean version: a release supports one Lean version (`lean-toolchain`),
which `Leanto/Host.lean` enforces.

```sh
V=0.8.0
```

A prerelease version (`X.Y.Z-rcN`) tags `v<V>` the same way; the
publish job passes `--prerelease`.

## Patch releases: `bin/patch-release`

```sh
bin/patch-release [--dry-run] [--from <step>] X.Y.Z <commit>...
```

It cuts `release-X.Y.Z` from the latest `v*` tag, cherry-picks the commits,
bumps the version, commits "Release X.Y.Z", runs `bin/test --update`, pushes
the branch (which starts `slow.yml`'s proof suite on the commit), waits for that
run to pass, tags and pushes `vX.Y.Z`, watches the release run, runs
`bin/verify-release`, and merges the branch into local `main` (steps: `check
fetch cut pick bump commit update push suite tag watch verify merge`). A failed
step names itself: fix it and rerun with `--from <step>`. `--dry-run` does only
the local steps and leaves the branch for inspection. Write the version's
`CHANGELOG.md` section before the `commit` step. A person pushes `main` after
the merge; pushing `main` runs the suite on it.

## A minor or major release, by hand

1. **Start from a green main.** `git status` clean, and the latest `slow.yml`
   run on `main`'s last push is green (that run is the proof suite). Then run
   what no push runs: `gh workflow run slow.yml -f what=fuzz` (random inputs,
   Lean's answers against the generated code's, and random projects of three
   models, compiled and run in every language) and `-f what=release`
   (`bin/release` without a tag).
2. **Bump.** `bin/bump-version --check "$V"` lists what it would change and
   fails if a place naming the old version is missed; `bin/bump-version "$V"`
   rewrites `lakefile.toml`, `Leanto/Host.lean` (`leanto --version`), the
   install line in `README.md` and `init.sh`'s `ref`.
3. **Changelog.** Write `## [$V] - <today, UTC>` in `CHANGELOG.md` from
   `git log v<previous>..`: what a user notices, under Breaking, Added,
   Changed, Fixed or Security, with migration steps for breaking changes. The
   release workflow fails without this section.
4. **Test and build.** Commit ("Release $V"). `bin/test` is optional locally: the
   check is `slow.yml`'s run on the pushed commit (step 5). `bin/release` builds
   `dist/leanto-$V-linux-<arch>.tar.gz` in the dev container and checks the
   packed binary against `tests/host` (it must write what `lake exe leanto`
   writes there).
5. **Tag.** Push `main`, wait for the `slow.yml` run on that push to pass, then
   `git tag -a "v$V" -m "leanto $V" && git push origin "v$V"`. Only a
   repository admin can push a `v*` tag (a repository ruleset).

## The release workflow

`linux` (x64 and arm64, `bin/release` in the dev image) and `macos`
(`bin/release --native`) build the tarballs. Then, for a pushed tag only:

- `assemble`: `slow.yml` passed on the tagged commit, the tag is
  `v` + `lakefile.toml`'s version, `CHANGELOG.md` has the section; writes
  `SHA256SUMS`.
- `preflight`: the files match `SHA256SUMS` and every tarball is there.
  Uploads nothing.
- `publish`: checks that `slow.yml` passed on the tagged commit and the sums
  again, then creates the GitHub release from exactly those files.

A manual run (`workflow_dispatch`) only builds the tarballs.
`tests/workflows/check_release_gates.py`, run on every push, checks this order
and that nothing before `publish` uploads.

If it fails before `publish`, nothing was released: fix it on `main`, delete
and re-push the tag. Once the GitHub release exists, never move the tag;
release `X.Y.(Z+1)` instead.

## Verify

```sh
bin/dev bin/verify-release "$V" --strict      # or: gh workflow run verify-release.yml -f version=$V
```

It downloads this platform's tarball, checks it against `SHA256SUMS` and runs
`leanto --version`, then builds a fresh Lake project that requires leanto at
`v$V`, checks that Lake downloaded the build archive and compiled no `Leanto`
module, and runs `leanto --version` from it. `slow.yml`'s `release-tags` job
(`gh workflow run slow.yml -f what=release-tags`) runs the same on the latest tag.
