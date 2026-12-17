---
section: Changed
---
- The Go printer of the small core writes a list built from the head and the
  tail of one list as that list, and no assignment of a variable to itself;
  `rt.Chars` (Leanto/Small/go/rt/chars.go) is 24 bytes, so that `Head` and `Tail`
  inline, with smaller rooms and no room for a one-character list. The code
  is the same in behaviour; text-heavy code is about 1.3 to 2 times faster.
