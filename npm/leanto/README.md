# leanto (npm launcher)

A thin launcher: `npx leanto init` provisions the pinned Lean
toolchain (checksummed elan into `$ELAN_HOME`, with your consent),
seeds `logic/lean-toolchain` and a `lakefile.toml` requiring the
matching leanto release, and runs that release's `leanto init`.
Afterwards the host's own commands (`npm run logic:gen`, …) find or
provision Lean themselves through the committed `logic/bootstrap.sh`;
the app runs without Lean.

Status: **not published**. The name `leanto` returned 404 from the
npm registry when this was written (2026-12-17), i.e. it appears
unregistered, but only the maintainer can claim and publish it under
an npm account they control. Until then, use `./init.sh` from the
repository, a standalone `leanto init` binary, or this package from a
local tarball (`npm pack`, then `npx --package ./leanto-<version>.tgz
leanto init`). Do not run an unverified public package of this name.

## Publication steps (maintainer, separate from the binary release)

1. Claim/authenticate: log in to npm as the package owner, confirm
   the name `leanto` is still available (`npm view leanto` → 404);
   if it has been taken, publish scoped instead (rename the package
   to `@<owner>/leanto`, update this file and the README's command,
   and note the change) — never publish over someone else's name.
2. Bump: the version here is `package.json`'s; `bin/bump-version`
   rewrites it with every other place. If the supported Lean version
   changed, update `TOOLCHAIN` in `bin/leanto.js` to match the new
   `lean-toolchain` (the init lane checks they agree).
3. Test the exact bytes: `bin/test --lang init` packs this directory
   and runs the tarball in an empty host (tests/init/npm.sh), with a
   local fake elan — no registry is touched by the tests.
4. Publish: `npm publish` from this directory (the publish token /
   2FA lives with the maintainer, not in CI), then verify from a clean
   machine/home: `npx leanto init` in a scratch TypeScript project
   and `npm run logic:check` in a fresh clone of it.
5. The binary release (`.github/workflows/release.yml`) is unchanged
   and does not publish this package; the two are released together
   by hand, at the same version.
