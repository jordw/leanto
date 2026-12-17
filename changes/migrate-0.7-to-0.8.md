---
section: Breaking
---
- Migrating from 0.7 to 0.8: the compiler is rebuilt, so regenerate every
  generated tree and review the diff before shipping it. `leanto gen` is the
  only generator now, and it proves each function from its Lean definition to
  the generated code; a function it cannot prove is refused with its location
  and the reason, and nothing is written for that module. There is no
  tested-only output.
- Regenerate, do not patch: delete the old generated trees (or generate into
  a fresh `--out`) and commit the new output. The runtime now ships inside
  the generated tree: `gen` writes one module file plus its runtime file(s)
  (`rt.ts`, `rt.py`, `rt.rb`, `rt/rt.go` and friends, `leanto/Rt.java`,
  `src/rt.rs`) next to the code, so there is no runtime package to install
  and no `--runtime package` mode. Re-running `gen` into the same `--out`
  updates what it wrote, removes stale files it wrote, and refuses to
  overwrite a file it did not write.
- Lists are linked lists now. A Lean `List` is the runtime's linked list in
  every language (TypeScript: `null | { head, tail }`; Ruby: `Rt::Cons` or
  `nil`; Python: `tuple[A, List[A]] | None`; Go: `rt.List[T]`), where 0.7
  generated the host language's array for it. A Lean `Array` is the host
  language's own array. Host code that constructed, indexed or iterated a
  0.7 `List` as an array must build and read cons cells instead; exported
  wrappers convert at the boundary only where they did in 0.7.
- JSON codecs are generated with the module: `encodeT`/`decodeT` text codecs
  for each type in the exported signatures (for example `encodeLineItem` /
  `decodeLineItem`), unless `--no-codecs` is passed. `Nat`, `Int` and the
  fixed-width unsigned integers are decimal strings in JSON, `Nat53`/`Int53`
  are numbers, and a `Float` is its IEEE-754 bits. Stored JSON written by 0.7
  codecs is not readable by 0.8 decoders where the shapes above changed:
  re-encode stored values, or keep a 0.7 decoder for old data.
- Imports changed with the layout. TypeScript: import the module file and
  `./rt.ts` (or `./rt.js` / `./rt` with `--ts-imports js|bare`) from the
  generated tree. Ruby: `require_relative` the module and its `rt`, and take
  the new `sig/<module>.rbs` signatures into account; Ruby records take positional
  arguments. Go: generated packages sit in your module
  (`--module <path> --no-go-mod`) or in their own module with a `go.mod` in
  `--out`, and the runtime is the `rt` package under them. Java: `--package`
  names the generated classes' package (`com.acme` gives `com.acme.Logic`);
  it is no longer a prefix on the module name. Rust: the output is a crate
  (`src/lib.rs`, one `src/<module>.rs` per module, `rt.rs`/`num.rs`, a
  `Cargo.toml` depending only on the `num-*` crates). Python: the output is
  a package (`__init__.py` files, `rt.py`, `py.typed`).
- Unsupported Lean, and what to write instead (each refusal names the
  construct, where it is, and the workaround; see docs/limitations.md):
  `IO` and `partial` definitions (keep effects in the host); `Float32` (use
  `Float`); iterating a `HashMap`/`HashSet` in Lean's order (keep a
  deterministic key list, or use `Std.TreeMap`/`Std.TreeSet`);
  `Std.TreeMap`/`Std.TreeSet` beyond the supported subset (builtin-keyed
  `Nat`/`Int`/`String`/`Char`/`Bool`/`UIntN` maps; no custom comparators,
  no `get!`, `union`, `inter`, `diff`, `alter` or `modify`); empty types in
  an exported signature (use `Unit` or a type with a constructor); dependent
  types other than `Fin n` and `Vector`, value-dependent structures in
  particular; Lean iterators (`Std.Iter`) other than a split taken as a
  list; a `String.Slice`'s underlying string and bounds; `for` over a
  `Subarray` (loop over `arr.extract a b`); `Array.filterMap`, `partition`,
  `zipWith`, `count` and `Array.sum` in their monadic/library forms (use
  the `List` versions, or a `foldl`); modules whose names differ only in
  case; `sorry`, user `@[implemented_by]` and unproved `@[csimp]` behind
  exported code; `String.toUpper`/`toLower` and string `<=` inside a sort.
  `Nat53` is a record in the output, not a plain number. Deep recursion is
  no longer rewritten onto an explicit stack: generated code recurses where
  Lean recurses (a tail call is still a loop), and past the host's stack an
  exported function raises a leanto recursion-too-deep error.
- Removed commands and options. Commands: `dump-ir`, `validate`, `contract`,
  `vectors`, `batch` and `list --subset`. Executables: `leanto-ts`,
  `leanto-rb`, `leanto-py`, `leanto-go`, `leanto-java`, `leanto-rs`,
  `leanto-init` and `leanto-small` (all one `leanto` now; `leanto init`
  replaces the last). `gen` options: `--validate`, `--require-proved`,
  `--runtime`, `--ts-runtime`, `--json`, `--borrow-params` and
  `--cost-lint`. `--ts-imports` stays. The translation proof those options
  opted into is now unconditional: `--require-spec` (with `--proofs`) remains
  as the separate, optional business-spec gate (`=one` by default, `=any`,
  `=all`), and it is not a substitute for, or a relaxation of, the mandatory
  translation proof.
- Trust assumptions that remain (docs/findings.md, 2026-12-17, small core):
  that each language runs the code forms and runtime operations as the
  operations models say; the printers; the checks of host-passed arguments;
  and the JSON tokenizer/quoting in Lean, which is tested rather than proved.
  `Float.pow` uses the host's libm `pow`, whose last ulp can differ between
  platforms.
