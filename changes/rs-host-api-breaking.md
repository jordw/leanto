---
section: Breaking
---
- Rust: a recursive field is an `rt::Rec<T>`, not an `Arc<T>` (its drop,
  `==`, `Ord`, `Hash`, `Debug` and codecs no longer overflow the stack on
  deep values). Migration: build fields with `Rec::new(v)` (or `v.into()`)
  instead of `Arc::new(v)`; reading through `Deref` is unchanged.
- Rust: a type whose Lean `compare` is hand-written (or derived over a
  hand-written `==`) has `Ord` only when a `Std.LawfulBEqOrd` or
  `Std.LawfulEqOrd` instance proves it agrees with `==`; it always has
  `lean_compare`. Migration: `xs.sort()` becomes
  `xs.sort_by(T::lean_compare)`, `a < b` becomes
  `a.lean_compare(&b).is_lt()`, or prove the instance in Lean.
- Rust: a copy of a generic type at an `Option` (`SlotAtOptionT`) has the
  type's own traits, so none that a hand-written Lean instance would
  define. Migration: compare with the generated functions (`slot_eq`).
- Rust: a public function that only reads a `String` takes `&str`.
  Migration: pass `&s` or `"text"` (drop `.to_string()`/`.into()`).
- Rust: decoders take an `rt::Path` (built only when an error names it),
  and `rt::MAX_JSON_DEPTH` is deprecated (`usize::MAX`: JSON nests without
  limit). Migration: only host code that wrote a decoder by hand with
  `Codec::new` changes its closure to `|j, path: &rt::Path<'_>|`;
  `Codec::decode_value(j, "$")` still takes a string.
