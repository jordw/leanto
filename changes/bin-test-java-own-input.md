---
section: Fixed
---
- `bin/test`: the java lane failed now and then with `find: .../gen/javatv: No
  such file or directory`, in the full parallel run, after its own check had
  seen the tree. The lane now generates `Fixtures.JavaTypeVars` itself, into its
  own scratch directory, and reads nothing another lane or the build lane wrote
  for it.
