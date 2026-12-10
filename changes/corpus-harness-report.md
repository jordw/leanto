---
section: Fixed
---
- Corpus reporting: `corpus/report.mjs` takes the leanto commit from git
  when the results do not name one (the hard report said "commit ?"),
  prints each failing cell's kind and first detail line, and scores
  harness-caused failures as kind `harness`, separately from product
  failures. The Ruby harness (`corpus/harness/rb.rb`) now closes nested
  modules at their `end` when resolving an entry's module (it picked a
  closed type module and reported 30 phantom crashes) and reports a
  wrong-module pick as a harness failure; the affected Ruby tasks that
  were re-run now pass.
