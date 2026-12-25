import Leanto
/-! Functions that give back what they were given, inside of other types: only what was checked may count as checked at the next call
(tests/genout/given.mts). -/
namespace Fixtures.Given

structure Acct where
  balance : Nat
  history : Array Nat
/-- A reply has an account only if it is `ok`. -/
inductive Reply where
  | ok (acct : Acct)
  | err (msg : String)
/-- The same in a type made of itself, with a field that has another type in another constructor. -/
inductive Ev where
  | move (at_ : Acct)
  | note (at_ : Nat) (left right : Ev)

@[leanto] def keep (r : Reply) : Reply := r
@[leanto] def keepEv (e : Ev) : Ev := e
@[leanto] def keepBoth (r : Option Reply × Acct) : Option Reply × Acct := r
@[leanto] def balance (a : Acct) : Nat := a.balance + 1
/-- An option of an option is in a box. -/
@[leanto] def boxed (a : Acct) (n : Nat) : Option (Option Acct) := if n == 0 then none else if n == 1 then some none else some (some a)

end Fixtures.Given
