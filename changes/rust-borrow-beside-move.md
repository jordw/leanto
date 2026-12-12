---
section: Fixed
---
- Rust: a field of a parameter read beside the parameter's last use in one
  operator or comparison (`i.others - leavingOf i`, `i.others < leavingOf i`)
  generated `&i.others - leaving_of(i)`, which Rust refuses (E0505: `i` is
  moved while the borrow is still an argument of the same call). The last
  use is cloned there now, as before 0.7. From 0.7.0
  (Fixtures/BorrowMove.lean, replayed in every language).
