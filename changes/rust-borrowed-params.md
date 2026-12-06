---
section: Breaking
---
- Rust: a generated function that only reads a parameter of a type that is
  not `Copy` (a structure, a list, a map, a `Nat`, …) now borrows it:
  `available(s: &State, room: &Nat, …)`, as a `String` it only reads was
  already `&str` (clippy's `needless_pass_by_value`; samples/Rust friction
  7). A function that keeps or updates a value still takes it by value.
  Migration: add `&` at the call (`available(&self.state, &room, …)`
  instead of `available(self.state.clone(), room, …)`); rustc's "consider
  borrowing here" suggestion is the fix at every call site. A function
  passed as a `fn(T) -> U` pointer becomes a closure,
  `|x| check(&x)`.
- Rust: the runtime's `List::any`, `all`, `find`, `filter`, `partition`
  (and `any_range`, `all_range`, `filter_range`), `Map::any`, `all`,
  `filter` and `set_any`, `set_all`, `set_filter` call their predicate
  with a reference (`FnMut(&T) -> bool`) instead of a clone of each
  element (5× faster on the sample app's `available`; friction 6).
  Migration for host code calling them directly: take `&T` in the closure
  (`xs.any(|x| *x > 3)`).
