# Secrets and sensitive-data sweep: jordw/leanto

Date: 2026-12-05. Scope: every commit reachable on GitHub, plus every commit
GitHub still serves by SHA after a branch was deleted or force-pushed, plus every
object in this local clone. Report only: nothing was pushed, deleted or rewritten.
Values below are redacted to their first 4 characters.

## Verdict

**No real secret was found.** There is nothing to rotate.

The only sensitive item is personal data, not a secret: the commit author email
`jord…@gmail.com` (name "Jordan Williams") is on all 257 commits of `main` and on
every other commit. It is public now that the repository is public (see Finding 1).

## What was scanned

| Source | How it was obtained | Count |
|---|---|---|
| Live refs on GitHub | `git ls-remote`: `main`, `refs/pull/1/head`, tags `v0.1.0`, `v0.2.0` | 4 refs |
| Deleted / force-pushed refs | Every `before`/`after` SHA in the GitHub repository-activity API (`/repos/…/activity`, 149 events) and the events API, fetched by SHA (GitHub still serves them) into local `refs/scan/*` | 127 SHAs, all retrieved |
| Local-only objects | 5 local `rw/*` branches, 2 unreachable stash commits, and every loose or packed blob | 284 commits, 5046 blobs |
| Release assets | `v0.2.0` darwin-arm64 and linux-x64 tarballs, extracted (all assets were uploaded by `github-actions[bot]`) | 2 of 6 archives |
| PR #1, issues, forks | `gh pr view`, `gh issue list`, forks API | 1 PR, 0 issues, 0 forks |

Tools:

- **gitleaks** (docker `zricethezav/gitleaks:latest`), run as `git --log-opts=--all` (232 non-merge commits) and as `dir` over all 5046 blobs dumped from the object store. **0 findings.**
- **trufflehog 3.100.1** (docker), run as `git file://` and as `filesystem` over the blob dump with `--no-verification`, so unverified candidates also count. **0 verified, 0 unverified.** The same over the extracted release tarballs: **0.**
- **grep over all blobs and commit messages** for:
  - key prefixes: `sk-ant-`, `ghp_`, `gho_`, `ghs_`, `github_pat_`, `AKIA`, `ASIA`, `npm_`, `xox?-`, `AIza`, `hf_`, `sk_live_`, JWTs, `BEGIN … PRIVATE KEY`;
  - `password` / `api_key` / `token` / `secret` assignments;
  - emails, private IPs, internal hostnames (`.internal`, `.local`, `amazonaws`, `ts.net`, `ngrok`), `s3://`, `arn:aws`;
  - home paths (`/home/*`, `/Users/*`, `/tmp/claude-*`, `/work/*`);
  - names of the rw tooling and sessions.

  Nothing sensitive, except the items listed below.
- **File names across all history** (2137 paths): no `.env`, `*.pem`, `*.key`, `id_rsa`/`id_ed25519`, `.npmrc`, `.netrc`, `.git-credentials`, `.aws`, `.ssh`, cookies, `.claude/settings.local.json` or anything under `.claude/`, `*.p12`/`*.pfx`, `*.sqlite`/`*.db`, `*.har`, or logs.

## Findings

| # | Finding | Real secret? | Where | On main? |
|---|---|---|---|---|
| 1 | Author/committer email `jord…@gmail.com` with full name | No (personal data) | All commits on every ref | **Yes**: all 257 commits |
| 2 | Name "Jordan Williams" in `LICENSE` (copyright line) | No (intended) | `LICENSE` | Yes |
| 3 | `NPM_TOKEN`, `NODE_AUTH_TOKEN` referenced in workflows and docs | No: only `${{ secrets.NPM_TOKEN }}` and prose; no value anywhere | `.github/workflows/release.yml`, docs | Yes |
| 4 | Container paths `/work/.lake/...`, `/work/corpus`, `/work/tests` in captured compiler/test output under `corpus/` and `tests/` | No: a generic container workspace path; no user name, host name or account | ~260 blobs | Yes |
| 5 | Private-looking IPs `10.0.0`, `10.20.30` | No: semver test strings (`"10.20.30-alpha.1+build.5"`, `"b": "10.0.0"`) | test fixtures | Yes |
| 6 | `/home/runner`, `/Users/runner` inside release binaries | No: GitHub-hosted runner paths | release assets v0.1.0 / v0.2.0 | n/a |
| 7 | Commit `d9f7953` "macOS release debug (temporary)", which adds `.github/workflows/macos-debug.yml` (elan install, `lake build`, `otool`/`nm`) | No: nothing sensitive in it | Was `macos-debug`, deleted 2026-11-30; still fetchable by SHA | **No**: not on main |
| 8 | `Co-Authored-By: Claude … <noreply@anthropic.com>` in commit messages | No | Commit messages | Yes |

Also checked and absent: emails other than `@example.com` fixtures and
`noreply@github.com` / `noreply@anthropic.com`; hostnames of private
infrastructure; AWS account IDs or ARNs; S3 buckets; rw session names; paths
under `/home/dev` or the Claude scratchpad.

### On Finding 1 (the email)

- It is public whatever you do now. The repository has been public since
  **2026-11-27T21:26Z** (GitHub `PublicEvent`), so its history may already be
  cloned or indexed.
- Rewriting history (`git filter-repo --mailmap`) would change every SHA. That
  breaks the tags, both releases, PR #1 and the SHAs cited in docs and findings.
  Old commits would also stay fetchable through `refs/pull/1/head` until GitHub
  Support garbage-collects them.
- Recommendation: accept it as is. If you would rather not publish that email
  in future commits, set
  `git config user.email <id>+jordw@users.noreply.github.com` and turn on
  GitHub's "Block command line pushes that expose my email".

## Branches and refs on GitHub

The ~14 `origin/rw/child-*` branches were **already deleted on GitHub on
2026-11-30T02:57Z**. They were only stale remote-tracking refs in this clone,
and `git fetch --all --prune` removed them. **Today GitHub has no branch except
`main`.** `git branch -r --merged origin/main` lists only `origin/main`.

Live refs other than main:

| Ref | Tip | Last commit | Merged into main | Recommendation |
|---|---|---|---|---|
| `refs/pull/1/head` (PR #1, from `rw-fixes`) | `dc9f…` | 2026-11-29 | Yes (ancestor) | Keep. It is read-only; GitHub does not let you delete it. |
| tag `v0.1.0` | → `22df…` | | Yes (ancestor) | Keep. It is a release. |
| tag `v0.2.0` | | | Yes (ancestor) | Keep. It is a release. |

Branches that were on GitHub and are deleted (from the activity log). Every
commit listed here can still be fetched from GitHub by SHA, and all were
scanned above.

| Branch | Tip | Last commit | Deleted at | Merged into main | Recommendation |
|---|---|---|---|---|---|
| `macos-debug` | `d9f7…` | 2026-11-29 | 2026-11-30T03:25Z | **No**: 1 commit, temporary debug workflow | Already deleted; nothing to do |
| `rw-fixes` | `dc9f…` | 2026-11-29 | 2026-11-30T02:57Z | Yes (ancestor) | Already deleted |
| `rw/swift-heron` | `06d3…` | 2026-11-29 | 2026-12-03T09:25Z | Yes (ancestor) | Already deleted |
| `rw/child-2145c39649f0ac60f02c` | `dc7a…` | 2026-11-28 | 2026-11-30T02:57Z | Yes | Already deleted |
| `rw/child-29c399f1e8df6f14aa13` | `0641…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-2af77cdad223d0381b4a` | `9d06…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-35ec4931cff069bb1fc6` | `4865…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-3e108105344109cfe705` | `8e4c…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-4463d4434858042c0181` | `c019…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-5c82ef7e0eb2dbec2d5c` | `b372…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-60d3de57609105d2f12d` | `d59b…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-6c44667a44c8d465a27d` | `2142…` | 2026-11-27 | same | Yes | Already deleted |
| `rw/child-70cf9148d75c962fd331` | `64f5…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-77726530dcb1feee7c86` | `f030…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-77a2bd5b91bb10e7bb4e` | `bae5…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-8fd18845d9a5b21dbcfb` | `42e7…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-9250815508d68b2f9ec7` | `d666…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-bbfaefececc44ef39362` | `01ea…` | 2026-11-28 | same | Yes | Already deleted |
| `rw/child-cf6de99720a6645cd2c9` | `0b1a…` | 2026-11-28 | same | Yes | Already deleted |

Every intermediate (force-pushed-over) SHA in the activity log is an ancestor of
`main` except `d9f7953` (`macos-debug`). The four earlier `v0.1.0` tag objects
that were deleted and recreated (`8ad6…`, `b4f3…`, `09af…`, `fdf4…`) all
point at commits on main.

Local-only (never pushed; not public): `rw/ivory-tiger`, `rw/keen-koala`,
`rw/light-otter`, `rw/mellow-owl` and `rw/snowy-badger`, all from 2026-12-04
and with 2–7 commits not on main. There are also two unreachable stash commits
from 2026-11-27. All were scanned and are clean.

## Recommendations (not done; report only)

1. Nothing needs rotating.
2. Add these to `.gitignore` as a guard: `.env`, `.env.*`, `*.pem`, `*.key`,
   `.claude/settings.local.json`, `.npmrc`. The current `.gitignore` covers none
   of them.
3. Optional: use a GitHub noreply email for future commits (Finding 1).
4. Not covered by this sweep: the 55 public GitHub Actions run logs and the
   GitHub Pages site (`jordw.github.io/leanto`). The secret `NPM_TOKEN` would be
   masked in logs; a later check could download the logs and grep them the same
   way.
5. To repeat the sweep, fetch the SHAs from `gh api repos/jordw/leanto/activity`
   into `refs/scan/*`, then run `gitleaks git --log-opts=--all` and
   `trufflehog git file://.`.
