import Leanto
/-! A type with a parameter and a field that is an option of it: a constructor's check compares a number that a type checker takes for
an `α`. -/
namespace Small.Fixtures.OptionalParameter

structure Limit (α : Type) where
  least : α
  most : Option α
inductive Range (α : Type) where
  | upTo (most : Option α)
  | from_ (least : α)

@[leanto] def allows (l : Limit Nat) (n : Nat) : Bool := l.least ≤ n && match l.most with | some m => n ≤ m | none => true
@[leanto] def has (r : Range Nat) (n : Nat) : Bool := match r with
  | .upTo (some m) => n ≤ m
  | .upTo none => true
  | .from_ k => k ≤ n
def yes (b : Bool) : String := if b then "y" else "n"
@[leanto] def report (n : Nat) : String :=
  yes (allows ⟨3, none⟩ n) ++ yes (allows ⟨1, some 200⟩ n) ++ yes (has (.upTo (some 4)) n) ++ yes (has (.upTo none) n) ++ yes (has (.from_ 5) n)

end Small.Fixtures.OptionalParameter
