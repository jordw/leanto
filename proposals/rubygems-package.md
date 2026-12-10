# The Ruby runtime on RubyGems: `leanto-runtime`

Status: design (the PyPI package, proposals/pypi-package.md, done the same
way). Not a Spec: nothing here changes `Specs/`, the promise, or the public
API. It adds a registry to the release, the way npm and PyPI already are
ones.

## The problem

Ruby code generated with `--runtime package` requires `leanto/runtime`, and
its runtime must be exactly the leanto version that generated it
(`Leanto::Rt.require_version!`). Today the only way to get it is a Bundler
git install at the tag:

```
gem "leanto-runtime", git: "https://github.com/jordw/leanto", tag: "v<version>",
    glob: "runtime/rb/*.gemspec"
```

That works, but it needs git and network access to GitHub at bundle time,
and has no index entry a Gemfile can pin by version alone
(`gem "leanto-runtime", "~> <version>"`). The gemspec already exists
(runtime/rb/leanto-runtime.gemspec); it was metadata-thin (no description,
no URIs, an author that was the project name) and nothing built or
published it.

## The name

`leanto-runtime` (files `lib/leanto/runtime.rb`, `sig/leanto/runtime.rbs`).
Checked on 2026-12-10 against `https://rubygems.org/api/v1/gems/
leanto-runtime.json`: 404 (no gem). It is also the PyPI project's name and
the Maven artifact's: one name for "the runtime" in every registry, and not
`leanto`, which reads as the compiler.

Reservation: nothing holds the name before the first upload. The pending
trusted publisher below ties it to this repository's workflow, so the first
upload cannot come from anywhere else; the name is checked again just
before enabling the gate.

## Metadata (runtime/rb/leanto-runtime.gemspec)

| Field | Value | Why |
|---|---|---|
| `name` | `leanto-runtime` | above |
| `version` | the release's `X.Y.Z` (bumped with the rest) | generated code names it; `bin/bump-version` checks it |
| `summary`, `description` | one line, then what the runtime is and that generated code checks the version | the gem page; both were missing |
| `authors` | the LICENSE copyright holder's name | was `leanto`, which is not a person |
| `license` | `MIT` | LICENSE |
| `homepage` | `https://github.com/jordw/leanto` | the repository |
| `metadata["homepage_uri"]` | `.../blob/main/docs/ruby.md` | as PyPI's Homepage and npm's homepage |
| `metadata["source_code_uri"]` | `https://github.com/jordw/leanto` | distinct from homepage_uri (RubyGems warns when they coincide) |
| `metadata["changelog_uri"]` | `.../blob/main/CHANGELOG.md` | the release notes |
| `metadata["rubygems_mfa_required"]` | `"true"` | RubyGems asks new gems for MFA; trusted publishing's OIDC token is not a stored credential, and the gem's owners keep MFA on the account |
| `required_ruby_version` | `>= 3.2` | unchanged: docs/ruby.md ("It needs Ruby 3.2 or later"), RuboCop's TargetRubyVersion |
| `files` | `lib/leanto/runtime.rb`, `sig/leanto/runtime.rbs`, `README.md`, `LICENSE` | the runtime, its RBS (generated `sig/` files refer to it), the gem page (new `runtime/rb/README.md`), the licence |

The gem has no dependencies beyond Ruby's standard library, so there are
no runtime dependencies to declare.

## Building (runtime/rb/pack.sh)

`sh runtime/rb/pack.sh <out-dir>` builds `leanto-runtime-<v>.gem`, as
`runtime/py/pack.sh` builds the PyPI pair and `runtime/ts/pack.sh` the npm
tarball: copy the gemspec, `lib/`, `sig/`, `README.md` and the repository's
`LICENSE` into a fresh temporary directory (never build in `runtime/rb/`,
where a stray `.gem` could be packed by mistake), `gem build` there, copy
the one `.gem` out and print its path. It runs in the dev container only
(`bin/release` calls it there, as for npm and PyPI).

## Version lock-step

`bin/bump-version` already covers the gemspec and `runtime.rb` (with the
`REQUIRED` line `s.version = "@V@"`). This change adds one place:
`runtime/rb/README.md`, whose install lines name the version (the RubyGems
pin and the git tag form), like `runtime/py/README.md` for PyPI. The
gemspec's comment gains the same two forms, so a bump rewrites them with
the version line.

## The release (.github/workflows/release.yml)

1. `linux` (the x64 job): `bin/release` writes the `.gem` into `dist/`;
   the job uploads it as `rubygems-runtime` (the same shape as
   `pypi-runtime`).
2. `publish`: downloads `rubygems-runtime` into `dist/`, adds the gem to
   `SHA256SUMS` and to the GitHub release's assets.
3. `rubygems` (new): `needs: [publish]`,
   `if: github.event_name == 'push' && github.ref_type == 'tag' &&
   vars.RUBYGEMS_TRUSTED_PUBLISHING == 'enabled'`, `environment: rubygems`,
   `permissions: id-token: write`, `contents: read`. It downloads
   `rubygems-runtime` into `rubygems-dist/`, checks the gem names the tag's
   version, installs it from its file into a clean `GEM_HOME` and prints
   `Leanto::Rt::VERSION`, then runs
   `rubygems/configure-rubygems-credentials` (pinned by SHA, v2.2.0:
   `c6ca7f4bac0e29c9bde8eeae0a0a986b27efa05f`), which exchanges the job's
   OIDC token for a short-lived RubyGems token, and `gem push` of the
   release's gem file. No token is stored in GitHub.

`rubygems/release-gem` (the other official action) was not used: it runs
`bundle exec rake release` in a checkout, assuming a root Gemfile and
Bundler's release tasks (it would also push the tag, which this workflow
already did). Here the gem is built by `bin/release`, attached to the
GitHub release and hash-checked before the publish job runs, so `gem push`
of that file is the whole publish; only the credentials action is shared.

The gate is a repository variable for PyPI's reason: without it, the first
tag after this change would run the job, fail on RubyGems' "invalid
publisher", and leave a red run on every release until someone enabled it.
A manual `workflow_dispatch` run never publishes (the `event_name ==
'push'` condition), as for `publish`, `npm` and `pypi`.

Note on the first upload: a pending trusted publisher needs, besides the
publisher itself, the RubyGems account ID of the gem's owner passed to the
configure action (`owner:`). The workflow reads it from the optional
repository variable `RUBYGEMS_OWNER_ID` (empty once the first upload has
turned the pending publisher into a normal one). The pending publisher's
form itself asks for the GitHub owner (`jordw`), not the numeric ID; the
ID is shown on the pending publisher's page after it is created.

## Verifying the install (bin/verify-release, the `rb` step)

`lang_rb` keeps the git install at the tag and adds a `rubygems` piece, as
`py` adds PyPI's:

- it reads `https://rubygems.org/api/v1/versions/leanto-runtime.json`
  (`LEANTO_RUBYGEMS_API` replaces that base, for tests);
- if the entry for this version exists, its `sha` (the gem file's SHA-256)
  must equal the release's `SHA256SUMS` line, the gem file it names is
  downloaded and hashed against `SHA256SUMS` again, then installed into a
  clean `GEM_HOME` and `Leanto::Rt::VERSION` must be this version;
- if the project is not there (404), or has no entry for this version, the
  piece is SKIPPED and the skip is said, as PyPI's is; any other HTTP
  status fails the run. With `RUBYGEMS_TRUSTED_PUBLISHING=enabled`, a
  missing version fails instead of skipping.

`--strict` counts a skip as a failure, so `verify-release --strict` stays
red for RubyGems until the first RubyGems release, as it does for PyPI.

## Tests

- `tests/packaging/run-rb.sh`, in lane `rb`: `pack.sh` builds the gem;
  its metadata and files (`lib/leanto/runtime.rb`,
  `sig/leanto/runtime.rbs`, `README.md`, `LICENSE`; name, version,
  summary/description, authors, URIs, MFA, `required_ruby_version`); a
  clean `GEM_HOME`, `gem install --local` offline; `Leanto::Rt::VERSION`
  equal to lakefile.toml's; two generated trees (`--runtime package`,
  Examples.Cart and Examples.Semver, as tests/runtimes) run on the
  installed gem printing Lean's results; code naming another version
  fails to load.
- `tests/packaging/verify-rubygems.sh`, in lane `runtimes` (no network):
  `bin/verify-release`'s `rubygems` piece, extracted between marker lines,
  against a stub versions API on 127.0.0.1. Published: installs and prints
  the version. Not published / other versions only: SKIPPED. Unreachable:
  fails, naming the API. `RUBYGEMS_TRUSTED_PUBLISHING=enabled` with a
  missing version: fails. A gem file whose hash differs from
  `SHA256SUMS`: fails, naming it.

## What a person must do once, on rubygems.org and GitHub

This cannot be done by an agent. In order:

1. Sign in to rubygems.org as the account that will own `leanto-runtime`
   (this repository's owner), and turn on multi-factor authentication (the
   gem requires it).
2. Create a *pending trusted publisher* for the gem (the gem does not exist
   yet, so the pending publisher creates it on first upload). Fill in
   exactly:
   - Gem name: `leanto-runtime`
   - GitHub owner: `jordw`
   - Repository name: `leanto`
   - Workflow filename: `release.yml`
   - Environment name: `rubygems`

   Then copy the RubyGems account ID shown for the pending publisher (it
   is the `owner` input the configure action needs for the first push).
3. On GitHub, in jordw/leanto: *Settings → Environments → New environment*,
   named `rubygems`, with exactly the protected settings in
   docs/releasing.md step 6 ("Protected environments"): deployment
   branches and tags restricted to the single tag pattern `v*` (no
   branch), and yourself as a required reviewer, so that a tag's RubyGems
   upload waits for your approval (a gem version can be published once).
4. Set the repository variables, only after steps 2 and 3:
   `RUBYGEMS_TRUSTED_PUBLISHING=enabled`, and `RUBYGEMS_OWNER_ID=<the ID
   from step 2>` (the second is only for the first upload; it can be
   deleted afterwards).
5. Do not create a RubyGems API token or any other secret. The workflow
   needs none.

After the first release that runs the `rubygems` job, RubyGems replaces the
pending publisher with a normal trusted publisher for the gem; check it on
the gem's *Trusted Publishers* page.

## Decisions, and what I chose

- **Trusted Publishing, no stored token.** The same as npm and PyPI. A token
  would be a long-lived secret that can publish a version that cannot be
  unpublished.
- **`configure-rubygems-credentials` + `gem push`, not `release-gem`.** See
  "The release" above.
- **The gem is attached to the GitHub release**, and its bytes are checked
  against `SHA256SUMS` by `verify-release` before anything is installed
  from them. Alternative: publish from `linux` without attaching. Chose
  attaching because that is what lets a reader (and the verifier) check
  that RubyGems serves the release's file.
- **The gate is a repository variable**, as PyPI's. See "The release".
- **`verify-release --strict` stays strict** (a RubyGems skip is a
  failure), to match PyPI and npm, for the reason given in
  proposals/pypi-package.md.

## Not decided here (for a person)

- Whether `verify-release --strict` should fail while RubyGems has no
  release. Default: yes, as PyPI.
- Whether both example installs (RubyGems pin and git tag) stay in every
  doc, or the git form is dropped once RubyGems has the version. This
  change keeps both, as Python's docs do.
- Pinning `ruby/setup-ruby` and the configure action to the SHAs above was
  checked against their tags on 2026-12-10 (online). What could not be
  verified offline, or at all from here: that the pending-publisher form
  still takes exactly these fields, and that the first `gem push` through
  it behaves as documented. The `rubygems` rehearsal in slow.yml installs
  the gem from its file but publishes nothing, so the first real test is
  the first enabled release.
