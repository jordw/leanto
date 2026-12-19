import Leanto
/-! `Option (Option α)` at the boundary: `some none` and `none` stay apart in every language. -/
namespace Small.Fixtures.NestedOption

/-- `none` stays `none`; `some none` and `some (some n)` are kept. -/
@[leanto] def keep (x : Option (Option Nat)) : Option (Option Nat) := x

/-- The three cases told apart: 0 `none`, 1 `some none`, n + 2 `some (some n)`. -/
@[leanto] def code (x : Option (Option Nat)) : Nat :=
  match x with
  | none => 0
  | some none => 1
  | some (some n) => n + 2

/-- The inverse of `code`. -/
@[leanto] def decode (n : Nat) : Option (Option Nat) :=
  match n with
  | 0 => none
  | 1 => some none
  | k + 2 => some (some k)

/-- An option of an option of a list of strings (the host sees an array). -/
@[leanto] def wrap (xs : List String) (k : Nat) : Option (Option (List String)) :=
  if k == 0 then none else if k == 1 then some none else some (some xs)

end Small.Fixtures.NestedOption
