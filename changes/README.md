# Changelog fragments

One file per change since the last release: `changes/<slug>.md`, named after
the change (`py-int-tonat.md`, not a number), with its section in front
matter and its entry below, in [CHANGELOG.md](../CHANGELOG.md)'s style:

```md
---
section: Fixed
---
- Python: `Int.toNat` of a negative `Int` returned it unchanged; now `0`
  (Fixtures/IntToNat.lean).
```

`section` is one of `Breaking`, `Added`, `Changed`, `Fixed`, `Security`.
A new file never conflicts with another branch's, where lines appended to
CHANGELOG.md always did. `bin/changelog` checks every fragment and prints
the section they make; at release, `bin/changelog <version>` writes it into
CHANGELOG.md and deletes them ([docs/releasing.md](../docs/releasing.md),
step 3).
