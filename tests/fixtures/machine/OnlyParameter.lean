import Leanto
/-! A type that has no value of its parameter: Rust has no such type (tests/genout/own-names.sh). -/
namespace Fixtures.OnlyParameter
inductive T (α : Type) where
  | node (kids : List (T α))
  | leaf
@[leanto] def same (x : T Nat) : T Nat := x
end Fixtures.OnlyParameter
