# Security policy

## Reporting a vulnerability

Please report security issues privately, through GitHub's
[private vulnerability reporting](https://github.com/jordw/leanto/security/advisories/new)
("Report a vulnerability" on the repository's Security tab), not in a public
issue. Include what you found, how to reproduce it (the Lean input, the
leanto version or commit, the target language), and what an attacker could
do with it. We will acknowledge a report within a week and agree a
disclosure date with you.

## What counts

leanto generates code that applications run, often for rules that matter
(prices, permissions, protocols), so these are security issues:

- **Generated code that behaves differently from the Lean** in a way an
  attacker could use: a check that passes when Lean's would fail, an amount
  computed differently, input accepted that Lean rejects. (Wrong output that
  is not exploitable is still a serious bug; report it with the "Wrong
  output" issue template.)
- **The runtimes** (`Leanto/Backend/<Language>/`, copied next to generated code): anything
  that lets input crash, hang or exhaust memory in a way the Lean would not,
  or that executes or evaluates input.
- **Generated code that is unsafe to run on untrusted input**, for example
  through code injection from a Lean string literal or identifier.
- **The build and release tooling** (`bin/`, `docker/`, `.github/`): anything
  that could let a pull request or a dependency tamper with a published
  release.

The translation is proved too, down to the text of the file and of its runtime,
but the proofs rest on a description of each language and on the rest of
[what is trusted](docs/guide.md#what-is-trusted), which tests check. A way to
make generated code violate a proved spec, called with arguments of the declared
types, is therefore always in scope.

## Running leanto on a project

leanto reads a Lean project's build output, so what it trusts is what
building the project trusts:

- **It runs the project's code.** Every command but `--version` imports the
  project's modules with their environment extensions loaded, which Lean
  allows only with initializer execution enabled: the `initialize`
  declarations of every imported module run, as they do in `lean` and `lake
  build`, and building the project (which leanto needs first) already ran
  its macros, tactics and `#eval`s. `list`, `check` and `summary` are no
  exception: the `@[leanto]` attribute, the spec tags and matcher
  information all live in extension state. Run leanto only on a project
  whose code you would build. Imports use trust level 0, so a declaration
  leanto itself adds is kernel-checked; imported declarations are never
  re-checked, so `leanto check` trusts the `.olean` files `lake build`
  wrote.
- **It runs only leanto's own Lean.** The standalone binary refuses a
  project whose `lean-toolchain` names anything but
  `leanprover/lean4:v<version>` (or the equivalent `leanprover/lean4:<version>`,
  `v<version>`, `<version>`) before running anything, and runs `lean
  --print-prefix` with `ELAN_TOOLCHAIN` set to that toolchain, so elan never
  downloads or runs a toolchain that a `lean-toolchain` file names (the
  project's, or a parent directory's when the project has none and
  `LEAN_PATH` is set). With `LEAN_SYSROOT` set (as by `lake env`), leanto
  runs no `lean` at all.
- **It writes only inside `--out`.** `leanto gen` writes and removes
  regular files reached through real directories under `--out`: it refuses
  to write through a symlink (a directory, a file or `.leanto-files`) and
  never removes a directory or anything the manifest names outside `--out`
  (absolute paths, `..`, `\`, drive letters, symlinks). It checks each entry
  just before using it; another process changing `--out` at the same moment
  is outside this guarantee.

`tests/machine/hardening/run.sh` (part of `bin/test`) checks the last two.

## Supply chain

The CI and release workflows pin every GitHub Action to a commit SHA (its
version in a comment), and install elan from a pinned release whose SHA-256
is checked (`docker/install-elan.sh`, used by the dev image and the
workflows). Each workflow's `GITHUB_TOKEN` is read-only except where a job
needs more: the release's `publish` job (`contents: write`, to create the
release and push the Go module tag), its `npm` job (`id-token: write`, for
npm Trusted Publishing: npm mints a short-lived token from the workflow's
GitHub OIDC token and uses it for the publish and for provenance, so no
long-lived `NPM_TOKEN` secret is stored), and the Pages `deploy` job
(`pages: write`, `id-token: write`).

## Supported versions

Until 1.0, only the latest release (and `main`) receive fixes.
