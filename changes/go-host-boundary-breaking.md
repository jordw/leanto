---
section: Breaking
---
- Go: enums are structs with an unexported tag, not `string` types; the
  zero value is the first constructor. Migration: replace `Color("red")`
  with `ColorRed` (or `ColorCodec().Decode`), and `string(c)` with
  `c.String()`.
- Go: `rt.HashMap` (and any struct holding one) is not comparable.
  Migration: replace `a == b` with `rt.MapEqual(a, b)` or `a.Equal(b, eq)`.
- Go: colliding exported names are chosen deterministically, with a
  warning from `leanto gen`: a function named like a type is `<Name>Fn`
  (was `<Name>2`), a constructor `<Type>_<Ctor>` and a codec
  `<Type>_Codec` (were numbered), two functions or types are numbered in
  the order of their Lean names (was declaration order), subscript digits
  are digits (`P₁` is `P1`, was `P`). Migration: use the names the warning
  prints (`regress.Narrow2` → `regress.NarrowFn`).
- Go: a function in a call-graph cycle that is not `@[leanto]` takes the
  recursion depth as a last parameter (generated code calls these; host
  code calls the `@[leanto]` functions, whose signatures are unchanged).
  Migration: none for `@[leanto]` functions.
