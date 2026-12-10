---
section: Fixed
---
- Docs and comments: two relative links pointed at files that do not exist
  (`docs/design.md` to `proposals/vectors.md`, an archived findings entry to
  `costs.md`); `bin/test`'s build lane now checks every relative link in
  tracked markdown (`tests/links/check.py`). `Fixtures/ListLiteralUnion` and
  `Leanto/Machine` cited the wrong findings file for entries that moved in
  the docs split, and `leanto vectors`' help now names its default output
  directory (`vectors/`) and says unions are generated.
