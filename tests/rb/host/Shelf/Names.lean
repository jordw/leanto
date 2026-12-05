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
