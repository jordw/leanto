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
- **The runtimes** (`runtime/*/`, copied next to generated code): anything
  that lets input crash, hang or exhaust memory in a way the Lean would not,
  or that executes or evaluates input.
- **Generated code that is unsafe to run on untrusted input**, for example
  through code injection from a Lean string literal or identifier.
- **The build and release tooling** (`bin/`, `docker/`, `.github/`): anything
  that could let a pull request or a dependency tamper with a published
  release.

Proofs cover the Lean, not the translation: a spec proved in Lean holds for
the generated code only as far as leanto's translation is faithful, which is
what the conformance tests check. A way to make generated code violate a
proved spec is therefore always in scope.

## Supported versions

Until 1.0, only the latest release (and `main`) receive fixes.
