import Leanto
-- Function names (findings #11 and #12 of audit/rb/REPORT.md): `?` and `!`
-- stay, `'` is `_prime`, and names of methods Ruby calls on a module are
-- escaped
namespace Shelf.Names

@[leanto] def get (xs : List Nat) (i : Nat) : Nat := xs.getD i 0
@[leanto] def get? (xs : List Nat) (i : Nat) : Option Nat := xs[i]?
@[leanto] def get! (xs : List Nat) (i : Nat) : Nat := xs[i]!
@[leanto] def get' (xs : List Nat) (i : Nat) : Nat := xs.getD i 1
@[leanto] def get_ (xs : List Nat) (i : Nat) : Nat := xs.getD i 2
@[leanto] def isValid? (n : Nat) : Bool := n > 3
def helper? (n : Nat) : Bool := n % 2 == 0
@[leanto] def even (n : Nat) : Bool := helper? n

end Shelf.Names

namespace Shelf.Names
-- methods Ruby calls on a module
@[leanto] def singletonMethodAdded (n : Nat) : Nat := n + 20
@[leanto] def privateClassMethod (n : Nat) : Nat := n + 21
@[leanto] def methodMissing (n : Nat) : Nat := n + 22
@[leanto] def constMissing (n : Nat) : Nat := n + 23
@[leanto] def respondToMissing? (n : Nat) : Bool := n > 9
@[leanto] def included (n : Nat) : Nat := n + 24
end Shelf.Names
