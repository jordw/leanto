# The Python runtime on PyPI: `leanto-runtime`

Status: design (0.7 work). Not a Spec: nothing here changes `Specs/`, the
promise, or the public API. It adds a package to the release, the way
`@leanto/runtime` on npm is one.

## The problem

Python code generated with `--runtime package` imports `leanto_rt`, and its
runtime must be exactly the leanto version that generated it
(`rt.require_version`, typed `Literal["X.Y.Z"]`). Today the only way to get
it is a pip install from git at a tag:

```
pip install "leanto-runtime @ git+https://github.com/jordw/leanto@v<version>#subdirectory=runtime/py"
```

That works, but it builds from source on every install, needs git and
network access to GitHub, and has no index entry that `pip`, `uv` or a
lock file can pin by version (`leanto-runtime==0.7.0`). The other runtimes
are in the same position except npm, and npm already has its package. The
first to add is PyPI: the runtime is pure Python (one module, `py.typed`,
no dependencies), so it is the simplest package to build and to verify.

## The name

`leanto-runtime` (module `leanto_rt`). Checked on 2026-12-10 with
`https://pypi.org/pypi/<name>/json`: `leanto-runtime`, `leanto` and
`leanto-rt` each returned 404 (no project). Reasons for `leanto-runtime`:

- it is the name of the Ruby gem and the Maven artifact the design already
  uses (docs/archive/findings-2026-11-27_2026-12-06.md, "the plan for the other languages"), and npm's is
  `@leanto/runtime`: one name for "the runtime" in every registry;
- `leanto` is the compiler's name, a Lean tool. A Python package called
  `leanto` would suggest the compiler is on PyPI.

Alternative if the name is taken when someone checks again: `leanto-rt`
(also free today). It matched the Rust crate at the time of the check
above; that crate has since been renamed `leanto-runtime`, which is now
a reason against this alternative. Do not pick a name that reads as the compiler.

Reservation: nothing holds the name before the first upload, which the
release makes. The pending publisher in the checklist below ties the name
to this repository's workflow, so the first upload cannot come from anywhere
else. Whether PyPI holds the name earlier is not something this check can
tell, so the name is checked again just before enabling the gate.

## Metadata (runtime/py/pyproject.toml)

| Field | Value | Why |
|---|---|---|
| `name` | `leanto-runtime` | above |
| `version` | the release's `X.Y.Z` (bumped with the rest) | generated code names it; `bin/bump-version` checks it |
| `license` | `"MIT"` (SPDX string, PEP 639) | LICENSE is MIT, the same as every runtime |
| `license-files` | not set | the in-tree git install has no LICENSE in `runtime/py/`; setuptools includes a LICENSE in the project root when it exists, which the staged build provides (runtime/py/pack.sh copies it) |
| `readme` | `README.md` (new, `runtime/py/README.md`) | the PyPI page; install line and link to docs/python.md |
| `requires-python` | `>=3.12` | the runtime uses PEP 695 `type` and `class Ok[A]`, and `typing.override`; pyright runs with `pythonVersion 3.12` (tests/py, tests/runtimes) |
| `dependencies` | none | the runtime imports the standard library only |
| `classifiers` | `Programming Language :: Python :: 3 :: Only`, `Programming Language :: Python :: 3.12`, `Typing :: Typed`, `Topic :: Software Development :: Code Generators` | no `License ::` classifier: setuptools 77+ rejects it next to a license expression |
| `keywords` | `lean, lean4, leanto, codegen, runtime` | as the npm package |
| `urls` | `Repository` = https://github.com/jordw/leanto, `Homepage` = https://github.com/jordw/leanto/blob/main/docs/python.md | as the npm package's `homepage` |
| `[tool.setuptools]` | `packages = ["leanto_rt"]`, `package-data` `py.typed` | as today |

`py.typed` ships inside the wheel. `pyright --strict` over generated code
needs it, and the runtime test checks that it is in the installed package.

## Building (runtime/py/pack.sh)

`sh runtime/py/pack.sh <out-dir>` builds both distributions, as
`runtime/ts/pack.sh` builds the npm tarball:

1. copies `pyproject.toml`, `README.md`, `leanto_rt/` and the repository's
   `LICENSE` into a fresh temporary directory (not into `runtime/py/`);
2. runs `python -m build --no-isolation --outdir <stage>/dist <stage>`: an
   sdist, then a wheel built from that sdist (the form PyPI consumers
   should see). `--no-isolation` uses the image's setuptools, because the
   build cannot reach the network (`docker/Dockerfile` pins setuptools for
   the runtime's own tests; `tests/runtimes` has the same constraint). The
   build backend is setuptools 84.2.1 there, which satisfies `>=77`;
3. copies `leanto_runtime-<V>.tar.gz` and `leanto_runtime-<V>-py3-none-any.whl`
   into `<out-dir>`, prints their two paths, and removes the staging area.

It runs in the dev container only (`bin/release` calls it there, as it does
for npm), since it needs `build` and `twine`, which are pinned in
`docker/Dockerfile` next to pyright and mypy.

`twine check --strict` checks both files (the README renders, the metadata
is valid). Reproducibility is not a goal of this change: the npm pack is
byte-stable because `npm pack` dates its entries, and the wheel is not;
nothing compares the two builds' bytes.

## Version lock-step

`bin/bump-version` must name every file that names the version. Today's
`PLACES` covers `runtime/py/pyproject.toml` and `runtime/py/leanto_rt/__init__.py`.
This change adds:

- `runtime/py/README.md`: its install lines name the version (the PyPI
  pin and the git pin);
- `docs/python.md`: the same two install lines.

Both go into `PLACES`, so `bin/bump-version --check` stops when either is
missed. No new `REQUIRED` line: the existing `version = "@V@"` line in
`runtime/py/pyproject.toml` already makes the manifest a required place.

## The release (.github/workflows/release.yml)

1. `linux` (the x64 job): `bin/release` writes the two PyPI files into
   `dist/` next to the npm tarball. The upload of the binaries changes from
   `dist/*.tar.gz` to `dist/leanto-*.tar.gz`, so the sdist does not ride in
   the `leanto-*` artifacts; the x64 job uploads them as `pypi-runtime`
   (the same shape as `npm-runtime`).
2. `publish`: downloads `pypi-runtime` into `dist/`, adds the wheel and the
   sdist to `SHA256SUMS` and to the GitHub release's assets. The release
   therefore gains two assets: `leanto_runtime-<V>-py3-none-any.whl` and
   `leanto_runtime-<V>.tar.gz`.
3. `npm` (unchanged).
4. `pypi` (new): `needs: [publish]`, `if: github.event_name == 'push' &&
   github.ref_type == 'tag' && vars.PYPI_TRUSTED_PUBLISHING == 'enabled'`,
   `environment: pypi`,
   `permissions: id-token: write`, `contents: read`. It downloads
   `pypi-runtime` into `pypi-dist/`, checks that the files are named for the
   tag's version, installs the wheel from its file into a fresh venv and
   prints `leanto_rt.VERSION`, then runs
   `pypa/gh-action-pypi-publish` (pinned by SHA, v1.14.3:
   `7245906fb61fa33a13554f9d5fb856fe61758086`), which exchanges the job's
   OIDC token for a short-lived PyPI token. No token is stored in GitHub.
   The action also uploads PEP 740 attestations by default.

Why a repository variable as the gate: a job with `environment: pypi` runs
whether or not PyPI knows the workflow. Without the gate, the first tag after
this change would run the job, fail on PyPI's "invalid publisher", and leave
a red run on every release until someone enabled it. The variable makes "not
yet" a skipped job, and enabling it a deliberate act. The npm job has no
such gate because npm's connection already exists (npm already publishes each release).

Nothing in `test.yml` (per-push) changes. The pypi job runs only on a
pushed tag: `publish` and `npm` carry the same `event_name == 'push'` gate,
so a manual `workflow_dispatch` run, even on a tag ref, only builds the
tarballs and keeps them as artifacts (docs/releasing.md, step 6).

## Verifying the install (bin/verify-release, the `py` step)

`lang_py` keeps the git install at the tag and adds a `pypi` piece, as `ts`
adds `npm`:

- it reads the project's simple index entry, `https://pypi.org/simple/leanto-runtime/`
  (a read-only request; `LEANTO_PYPI_INDEX` replaces the index, for tests);
- if the entry lists `leanto_runtime-<version>` files, it installs
  `leanto-runtime==<version>` from that index into a fresh venv and prints
  `leanto_rt.VERSION`, which must be `<version>`;
- if the project is not there (404), or has no file for that version, the
  piece is SKIPPED and the skip is said, as npm's is; any other HTTP status
  fails the run.

`--strict` counts a skip as a failure, so `verify-release --strict` stays
red for PyPI until the first PyPI release. That is the same rule as npm's and
it is a decision for the person (see "Decisions" below).

## Tests

- `tests/packaging/run.sh`, in lane `py` (run by bin/test, not per push):
  `pack.sh` builds both files; `twine check --strict`; the wheel's contents
  (`leanto_rt/py.typed`, the `Name`, `Version` and `Requires-Python`
  metadata); a fresh venv, `pip install --no-index <wheel file>`; the
  installed package's `VERSION` printed and equal to lakefile.toml's
  version; two generated trees (`leanto gen … --runtime package`) that
  pyright strict accepts, and one that names another version, which it must
  reject; and the generated module imported with `python -W error`, which
  calls `require_version`.
- `tests/packaging/verify-pypi.sh`, in lane `runtimes` (no network): it runs
  `bin/verify-release`'s `pypi` piece, extracted from that script between
  two marker lines, against a local HTTP simple index (`python3 -m
  http.server` on 127.0.0.1). Index with the release's wheel: the piece
  installs it from the index and passes with the version printed. Index
  without the project: the piece is SKIPPED. An index that cannot be reached
  (or answers with another status): the run fails and names the index.

Both run in well under a minute, so the per-push `test` workflow is
unchanged.

## What a person must do once, on pypi.org and GitHub

This cannot be done by an agent. In order:

1. Sign in to PyPI as the account that will own `leanto-runtime` (this
   repository's owner), and turn on two-factor authentication.
2. Open *Your account → Publishing → Add a new pending publisher* (the
   project does not exist yet, so a pending publisher creates it on first
   upload). Fill in exactly:
   - PyPI project name: `leanto-runtime`
   - Owner: `jordw`
   - Repository name: `leanto`
   - Workflow name: `release.yml`
   - Environment name: `pypi`
3. On GitHub, in jordw/leanto: *Settings → Environments → New environment*,
   named `pypi`, with exactly the protected settings in
   docs/releasing.md step 6 ("Protected environments"): deployment
   branches and tags restricted to the single tag pattern `v*` (no
   branch), and yourself as a required reviewer, so that a tag's PyPI
   upload waits for your approval (PyPI publishes are irreversible: a
   version can be uploaded once, and a deleted file's version stays taken).
   Do the same for the `npm` environment (the npm job runs in it): same
   `v*`-only deployment rule, same required reviewer, no secrets in either.
4. Set the repository variable that opens the gate, only after steps 2 and 3:
   `gh variable set PYPI_TRUSTED_PUBLISHING --body enabled -R jordw/leanto`
   (or Settings → Secrets and variables → Actions → Variables).
5. Do not create a `PYPI_TOKEN` or any other secret. The workflow needs none.

After the first release that runs the `pypi` job, PyPI replaces the pending
publisher with a normal trusted publisher for the project; check it under
the project's *Publishing* page.

## Decisions, and what I chose

- **PyPI first.** Pure Python, one module, no dependencies: the simplest
  package to build and to verify. The other registries (RubyGems, crates.io,
  Maven Central) need their own names, signing or secrets and get their own
  designs.
- **Name `leanto-runtime`**, not `leanto`. See "The name".
- **Trusted Publishing, no stored token.** The same as npm's job. A token would
  be a long-lived secret that can publish a version that cannot be unpublished.
- **Both distributions, attached to the GitHub release.** PyPI wants an sdist
  and a wheel; attaching them lets `verify-release` and a reader check the
  bytes PyPI receives against `SHA256SUMS`. Alternative: wheel only. Chose
  both because PyPI's own tooling (and mirrors) expects the sdist.
- **`--no-isolation`.** The build is offline in the dev image and in the
  `runtimes` lane; isolation would fetch setuptools from an index.
- **The gate is a repository variable, not a skip-by-default in the code.**
  See the pypi job above.
- **`verify-release --strict` stays strict** (a PyPI skip is a failure), to
  match npm. Alternative, which I did not choose: count "not published yet"
  as a pass. That would make a strict run green before the first upload
  could be checked, so it would hide the one thing this check is for.

## Not decided here (for a person)

- Whether `verify-release --strict` should fail while PyPI has no release
  (see the last bullet above). Default: yes, as npm.
- Whether the release's assets list (`gh release view`) should gain the
  two PyPI files. This design says yes. It is visible to anyone who downloads
  a release.
