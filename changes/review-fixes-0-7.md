---
section: Fixed
---
- Contracts: a function a spec only assumes was printed as constrained, so
  it read "proved", when the hypothesis went through a `let`, an applied
  `fun`, an `if` condition or a helper outside the `--proofs` modules
  (`OutImplies (f n = m) Q`). A `let` and an applied `fun` now take the
  place of each use, and a constant that is not unfolded has its `Prop` and
  instance arguments read as hypotheses, except `∧`, `∨`, `∃`, `↔` and
  `decide` (Fixtures/ContractPositions.lean).
- Contracts: a kit was listed with `Faults.spec`'s exclusions while the
  proof assumed more: a bound by another definition of the kit's namespace
  (`K.strict`, `K.quiet f`), a `let`-bound bound, or `f.le spec = false`.
  Only `f.le K.Faults.spec = true` now resolves a kit.
- Contracts: the refined-types line said values are checked "when built";
  in Rust, Go and Java only the JSON decoders check them, and it now says so.
- Explore records: `--record` always explores exact states (a coarse
  `Hashable` could merge states and hide a violation); a record whose
  `reachable` property was not reached is stale (its invariants may hold
  vacuously); a record is current only if the build is of its sources,
  imports included (`lake build --no-build`), also in `contract`, `gen` and
  `explore --check`; and a function the model only uses in a guard is not
  listed as explored. A subdirectory named `*.json` or a file that is not
  UTF-8 is reported instead of aborting.
- Workflow recorders, all six languages: the response was written before
  `resume` ran, so a `resume` that threw left a trace `leanto replay` called
  agreement. The response is now written with the step `resume` returns,
  and replay reports a response with no step after it as a divergence.
  Ruby's recorder kept the host's own strings, so changing one later
  changed the trace; it now records text.
- `leanto replay --workflow` now overrides the trace's `workflow` field.
- JSON: Lean's decoders accepted an `Except` with both `ok` and `error`
  (`ok` won); like the generated decoders they now reject it, and all
  seven say `expected an object {"ok": ...} or {"error": ...}`. Lean's tree
  map order error now has the languages' wording.
- JSON, all six languages: a set that is not an array says `expected an
  array`, as Lean's decoders do (it said `an array (a set)`).
- API JSON: Lean's reference decoder computed `10^exponent` and aborted on
  `0e-30000000000`. TypeScript, Java, Go and Rust decoded a `HashSet String` without
  the API number rule. Java put a tree map's index before the enclosing
  field in the error path.
- Docs: the crates.io line is pinned (`"=0.7.0"`), a crate using generated
  code reaches the runtime through it, and the history notes survive
  `bin/bump-version`. `bin/dev` passes the `*_TRUSTED_PUBLISHING`
  variables into the container.
