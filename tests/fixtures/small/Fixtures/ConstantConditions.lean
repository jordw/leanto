import Leanto
/-! Conditions whose answer leanto knows, in loops and out of them: TypeScript's compiler refuses some of them, and Ruby's may never end with one
in a loop. And variables that are `none` or empty whichever way they are made, whose type Rust has to be told. -/
namespace Small.Fixtures.ConstantConditions
structure Settings where
  strict : Bool
  cap : Nat
def settings : Settings := ⟨true, 5⟩
/-- Whether discounts are on, for now. -/
def discounts : Bool := true

def discounted (xs : List Nat) (acc : Nat) : Nat := match xs with
  | [] => acc
  | x :: xs => if discounts && x > 100 then discounted xs (acc + x - 10) else discounted xs (acc + x)
def capped (xs : List Nat) (acc : Nat) : Nat := match xs with
  | [] => acc
  | x :: xs => if settings.strict && x > settings.cap then acc else capped xs (acc + x)
def skipping (xs : List Nat) (acc : Nat) : Nat := match xs with
  | [] => acc
  | x :: xs => let skip := false; skipping xs (if skip then acc else acc + x)
def either (xs : List Nat) (acc : Nat) : Nat := match xs with
  | [] => acc
  | x :: xs => if true || x == 3 then either xs (acc + x) else either xs acc
def neither (n : Nat) : Nat := if false && n > 2 then n * 7 else if !discounts then n * 5 else n * 3

def noneAnyway (a : Option Nat) (n : Nat) : Nat :=
  let m : Option Nat := if a.isSome then none else if n > 3 then none else none
  match m with | some k => k + n | none => n + 1
def emptyAnyway (a : Option Nat) (n : Nat) : Nat :=
  let m : List Nat := match a with | some _ => [] | none => []
  m.length + n
def noneInside (a : Option Nat) (n : Nat) : Nat :=
  let m : Option (Option Nat) := match a with | some 2 => none | _ => some none
  match m with | some (some k) => k + n | some none => n | none => 7

@[leanto] def report (n : Nat) : String :=
  let xs := [n, 3, 150, n + 4, 2]
  let a := if n % 3 == 0 then none else some n
  s!"{discounted xs 0} {capped [n, 1, 9, 2] 0} {skipping xs 1} {either xs 2} {neither n} {noneAnyway a n} {emptyAnyway a n} {noneInside a n}"
end Small.Fixtures.ConstantConditions
