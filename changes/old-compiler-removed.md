---
section: Breaking
---
- The old compiler is gone: `leanto gen` is the compiler that proves what it
  writes (Added), and output changes accordingly. Each module is one file
  (`Shop.ts`, not `Shop/Cart.ts`); a `List` is the runtime's linked list,
  an `Array` the language's own array; Ruby records take positional
  arguments; `Nat53` is a record, not a plain number; JSON is through
  `encodeT`/`decodeT`, with `Nat` and `Int` as strings. Java's `--package`
  names the classes' package (`com.acme` gives `com.acme.Logic`), no longer
  a prefix.
- Gone with it: the commands `dump-ir`, `validate`, `contract`, `vectors`,
  `batch` and `list --subset`; the executables `leanto-ts`, `leanto-rb`,
  `leanto-py`, `leanto-go`, `leanto-java`, `leanto-rs`, `leanto-init` and
  `leanto-small` (all one `leanto` now). `--ts-imports` stays.
- `leanto init`'s starter module uses `Array` and `Nat`, and its notes
  describe the new output.
