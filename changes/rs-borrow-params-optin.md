---
section: Breaking
---
- Rust read-only-parameter borrowing is now **opt-in** and IR-visible.
  `leanto gen --to rs` emits every parameter by value (leanto's own calling
  convention, exactly the ABI before borrowing was introduced); a host that
  wants it passes `--borrow-params`, which emits a read-only parameter as a
  reference (`&T`; `&str` for a `String`) the way `Rust.borrowedParams`
  decides. The decision is made once, in `Backend/Rust.generate` (its `borrow`
  flag), and carried in `Ctx.borrowed`/`refParams`/`refLocals` to the printer:
  no parameter is `&`-borrowed unless the flag is set. The repository's own
  Rust tests and host code opt in (`tests/lanes/gen.sh`, `build.sh`,
  `apps/billing/run.sh`), so their generated trees are unchanged and
  `bin/gen-diff` stays byte-identical; `tests/lanes/rs.sh` pins both forms:
  the by-value default has no `&`-parameters, `--borrow-params` adds them, and
  both compile and lint clean (Fixtures/BorrowRegress.lean, generated in the
  rs lane).
- Defensive hardening of the Rust move analysis against the borrow-vs-move
  class (a borrow that outlives a move of the same value, Rust `E0505`): a
  borrowed parameter is `pinned` in `fnDecl`'s `liveBlock` — the `&str`
  (`refParams`) kind together with the already-pinned `&T` (`refLocals`) — so
  `movable` never emits a move for one, even one the read-only analysis
  classified as never mutated or moved. A direct reproduction of the
  downstream `wantWarm` failure was out of reach (the module is not available;
  the generator already clones conservatively in every candidate shape
  tried), so this is a class-level guard plus the regression fixture rather
  than a proven fix of that one function.