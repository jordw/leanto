---
section: Added
---
- Proved end to end, Ruby: every Ruby function body is built as a tree
  (`Leanto/Backend/RubyAst.lean`) and printed from it, the only body path;
  `tests/rb-ast` parses each printed body back with Prism to the tree it came
  from. `chkFn` (`Leanto/Backend/RubyCheck.lean`) checks a tree against the
  plain IR and `ruby_eval_eq_ir` (`Correctness/Target/Ruby/`) proves a checked
  tree evaluates exactly as its IR. `ruby_end_to_end`
  (`Correctness/EndToEnd/Ruby.lean`) chains the links for each function
  `rbE2eOk` accepts; 179 primitives are linked to their proofs (`RubyLink`).
  `gen --to rb --validate` labels such a function `leanto: proved end to end
  (Ruby)`, `--require-proved` accepts it, and `tests/e2e/coverage.sh` counts
  Ruby. The boundary conversions are proved to round-trip
  (`Correctness/Runtime/RubyBoundary.lean`).
- Ruby: inside generated code a `List` is a chain of immutable `Rt::Cons`
  cells (`nil` is the empty list) and an `Option` is `Rt::NONE` or an
  `Rt::Some`, nested ones included, as the IR's values are; exported
  signatures, codecs and the ABI are unchanged: the exported wrapper converts
  arguments and results between those and host code's frozen arrays and
  `nil`-or-the-value.
- The IR evaluator's map keys compare with a structural `Key.beq`
  (`Leanto/IR/Value.lean`), the same comparison the derived `BEq` made, now
  proved lawful (`Leanto/IR/Value.lean`): a derived `BEq` on the
  nested `Key` was opaque to proofs.
- Ruby's persistent map (`PMap`) is proved to keep every version's map across
  updates (`Correctness/Runtime/RubyPMap.lean`).
- Ruby: `map_empty`, `map_insert`, `map_erase`, `map_get`, `map_get_d`,
  `map_contains`, `map_union` are proved against the IR's `Std.HashMap.Raw`
  (`Correctness/EndToEnd/RubyMaps.lean`) for well-formed maps with keys of
  one kind; a function using them does not count as proved until that is
  proved of every map. Linked: `list_find`, `list_merge_sort`, `array_modify`,
  `array_erase_idx_bang`, `array_empty`, `bool_eq`, `nat_shr`.
