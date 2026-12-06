---
section: Changed
---
- Rust: every type with a Lean `Inhabited` instance implements `Default`,
  derived ones too (only hand-written instances did; samples/Rust friction
  3, Fixtures/InhabitedDefault.lean), so `std::mem::take(&mut self.state)`
  works. The root module's items are re-exported at the crate root
  (`logic::State` beside `logic::logic::State`; friction 14). Generated
  files start with `#![cfg_attr(rustfmt, rustfmt::skip)]`, so `cargo fmt`
  and format-on-save leave them alone (friction 11), and the compiler's
  temporaries bound to a field or a call are named after it
  (`let owner = …`, not `let x63 = …`; friction 13).
