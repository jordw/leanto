import Leanto
/-! One name for variables of several types, in branches of their own: mypy takes the first one's type for all (tests/genout/branch-types.sh). -/
namespace Fixtures.BranchTypes

@[leanto] inductive Level where | low | high
@[leanto] inductive Expr where
  | num (n : Nat)
  | text (s : String)
  | add (a b : Expr)
  | not (a : Expr)
@[leanto] inductive Value where | num (n : Nat) | text (s : String) | flag (b : Bool)

def half (n : Nat) : Option Nat := if n % 2 = 0 then some (n / 2) else none
def name (n : Nat) : Except String Nat := if n = 0 then .error "zero" else .ok n
def level (n : Nat) : Option Level := if n = 0 then none else if n < 5 then some .low else some .high
def pair (n : Nat) : Nat × String := (n + 1, toString n)

@[leanto] def f (b : Bool) (n : Nat) : Nat :=
  if b then match half n with | none => 0 | some m => m
  else match name n with | .error _ => 1 | .ok k => k + 2
@[leanto] def four (k n : Nat) : String :=
  match k with
  | 0 => match half n with | none => "odd" | some m => s!"{m}"
  | 1 => match name n with | .error e => e | .ok k => s!"{k + 2}"
  | 2 => match level n with | none => "none" | some .low => "low" | some .high => "high"
  | _ => match pair n with | (a, b) => s!"{a}{b}"
@[leanto] def value : Expr → Except String Value
  | .num n => .ok (.num n)
  | .text s => .ok (.text s)
  | .add a b => match value a, value b with
    | .ok (.num x), .ok (.num y) => .ok (.num (x + y))
    | .ok (.text x), .ok (.text y) => .ok (.text (x ++ y))
    | .error e, _ | _, .error e => .error e
    | _, _ => .error "add"
  | .not a => match value a with
    | .ok (.flag b) => .ok (.flag !b)
    | .ok (.num n) => .ok (.flag (n == 0))
    | .ok _ => .error "not"
    | .error e => .error e
@[leanto] def walk (xs : List Nat) (b : Bool) : Nat := Id.run do
  let mut s := 0
  for x in xs do
    if b then
      let r := half x
      s := s + r.getD 1
    else
      let r := pair x
      s := s + r.1 + r.2.length
  return s
/-- A variable without a value at first, in two branches. -/
@[leanto] def later (b : Bool) (n : Nat) : Nat :=
  if b then (let r := match half n with | none => 7 | some m => (if m < 3 then 1 else m); r * r + 1)
  else (let r := match name n with | .error e => e | .ok k => (if k < 3 then "low" else s!"{k}"); (r ++ r).length)
@[leanto] def show_ (e : Expr) : String := match value e with
  | .error e => e | .ok (.num n) => s!"{n}" | .ok (.text s) => s | .ok (.flag b) => if b then "yes" else "no"
@[leanto] def report : String :=
  let fs := (List.range 4).map fun n => s!"{f true n} {f false n} {four 0 n} {four 1 n} {four 2 n} {four 3 n}"
  s!"{fs} {show_ (.not (.add (.num 0) (.num 0)))} {show_ (.add (.text "a") (.text "b"))} {show_ (.add (.text "a") (.num 1))} {walk [1, 2, 3] true} {walk [1, 2, 30] false} {later true 8} {later true 3} {later false 0} {later false 12}"

end Fixtures.BranchTypes
