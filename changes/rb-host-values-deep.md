---
section: Breaking
---
- Ruby: functions host code does not call (helpers, type-class instance
  plumbing such as `inst_b_eq_…`) moved from `<Module>` to
  `<Module>::LeanImpl`; a module's methods are now its `@[leanto]`
  functions and codecs. Migration: call the `@[leanto]` function, or tag the
  helper `@[leanto]`.
- Ruby: of two functions with one snake-case name, the second keeps its Lean
  name instead of a number (`CountBelow`, was `count_below2`). Migration:
  `M.count_below2(…)` → `M.CountBelow(…)`.
- Ruby: a structure or union built by host code with a field Lean would not
  accept (`Circle.new(r: -2)`, a String tag in a `List Nat`, `nil` for a
  `Bool`) now raises `Leanto::Rt::InvalidValueError` (an ArgumentError), and
  so does an `@[leanto]` function given such a value inside a list, option,
  pair, map or result; before, generated code computed with it. Migration:
  pass Lean values; rescue `ArgumentError` where input comes from outside.
- Ruby: argument errors are `Leanto::Rt::InvalidValueError` (still an
  `ArgumentError`), with `path`, `expected` and `value`.
