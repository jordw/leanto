# runtime/: legacy reference runtimes (not shipped)

These are the reference runtimes of the retired compiler and its
formerly published packages. They are **not** what `leanto gen`
ships: generated code carries the runtimes in `Leanto/Small/<lang>/`
(the small compiler's own), which is the authoritative implementation.

What remains here is load-bearing in one narrow way:
`Leanto/Runtime/` contains Lean models that quote some of these files
verbatim (each quote is marked `/- source: runtime/…`), and
`tests/runtime-quotes/run.sh` checks the quotes are current. Deleting
a file here therefore means first removing or re-pointing its quotes
in `Leanto/Runtime/` — it is not free-standing dead code to clear out
unexamined.
