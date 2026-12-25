import Leanto

/-! A model in the layout `Foo/Api.lean`, for the name of its Rust crate (tests/fixtures/small/Fixtures/CrateName-check.sh). -/
namespace Small.Fixtures.CrateName

@[leanto] def next (n : Nat) : Nat := n + 1

end Small.Fixtures.CrateName
