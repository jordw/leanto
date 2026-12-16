# validate: Char.toUpper "tested only" (2026-12-16, unfinished)

tests/validate/run.sh on untouched origin/main ae564a81 (fresh worktree, only `bin/dev lake build`
run first, not `bin/dev --dev lake build`) fails too: "right transcriptions proved: 20, expected 24".
Not caused by the proofs-links-rust-go branch; the findings entry saying "pre-pass reproduced with
tables reverted" stands, but "pre-existing" is now established only for that build order.
Cause found: Char.toUpper's proof fails with "maximum recursion depth has been reached" and an
unsolved `'a'.val ≤ v0.val` goal (also ValidateLoop merge/countZeros, allDigits). tests/lanes/build.sh
builds the whole dev package (`cd dev && lake build`) before validate; a full `bin/dev --dev lake build`
in the fresh worktree was running when stopped, so whether that build order fixes it is NOT known.
Building only Correctness.Validate.Hints did not fix it.
To see the error: print `v.detail` where Leanto/Validate.lean line ~976 sets the verdict.
Coverage (item 3: bin/dev bash tests/e2e/coverage.sh --lang rs,go --only examples) was not run.
