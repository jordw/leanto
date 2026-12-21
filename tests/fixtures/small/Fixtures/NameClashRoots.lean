import Leanto
/-! Two exported roots `fooBar` and `foo_bar`: Lean names differ, but
per-language spellings collide (snake_case and camelCase alike).
Regression fixture: generation must be refused (see `fixtures.sh`). -/
namespace Small.Fixtures.NameClashRoots

@[leanto] def fooBar (n : Nat) : Nat := n + 1

@[leanto] def foo_bar (n : Nat) : Nat := n + 2000

end Small.Fixtures.NameClashRoots
