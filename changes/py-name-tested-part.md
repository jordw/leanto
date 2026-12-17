---
section: Fixed
---
- The Python that `gen` writes passes `mypy --strict` for `CorpusHard.Text.Csv`
  and `CorpusHard.Text.Expr`. A part of a variable that a test looks at
  (`a2[1] is None`, `isinstance(a3[0], TokOp)`), that the loop then uses and
  whose variable it gives a new value, is now read into a name first
  (`tail = a2[1]`, `head = a3[0]`), because mypy drops the narrowing of the
  part in that case. Four of 35 generated modules changed; the rest are
  byte-identical.
