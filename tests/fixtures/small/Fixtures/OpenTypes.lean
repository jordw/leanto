import Leanto
/-! Variables whose values leave a part of their type open, whichever way they are made: Rust has to be told it, and mypy of some. And
conditions that are settled by their second half. -/
namespace Small.Fixtures.OpenTypes
inductive Either (α β : Type) where
  | left (a : α) | right (b : β) | neither
structure Box (α : Type) where
  n : Nat
  of : α

def pair (n : Nat) : Nat := let p : Option Nat × Nat := if n > 3 then (none, 1) else (none, n); match p.1 with | some k => k | none => p.2
def good (n : Nat) : Nat := let m : Except String Nat := if n > 3 then .ok n else .ok 1; match m with | .ok k => k | .error e => e.length
def bad (n : Nat) : Nat :=
  let e : Except (List Nat) (Option Nat) := if n > 3 then .error [] else .error [n]
  match e with | .error l => l.length | .ok (some k) => k | .ok none => 5
def array (n : Nat) : Nat := let m : Array Nat := if n > 3 then #[] else #[]; m.size + n
def one (n : Nat) : Nat := let m : Either (List Nat) (Option Nat) := if n > 3 then .left [] else .left [n]; match m with
  | .left l => l.length | .right (some k) => k | .right none => 6 | .neither => 7
def none_ (n : Nat) : Nat := let m : Either Nat Nat := if n > 3 then .neither else .neither; match m with | .left l => l | .right k => k + 1 | .neither => n
def box (n : Nat) : Nat := let m : Box (Option Nat) := if n > 3 then ⟨n, none⟩ else ⟨2, none⟩; match m.of with | some k => k | none => m.n
def list (n : Nat) : Nat := let m : List (Option Nat) := if n > 3 then [none] else [none, none]; m.length + (match m with | some k :: _ => k | _ => 0)
def both (n : Nat) : Nat := let m : Except String (Option Nat) := if n > 3 then .ok none else .error "x"; match m with
  | .ok (some k) => k | .ok none => 3 | .error e => e.length
def on : Bool := true
def checked (n : Nat) : Except String Nat := do
  let k ← (if on then pure (n + 1) else throw "off")
  return k * 2

def second (xs : List Nat) (acc : Nat) : Nat := match xs with
  | [] => acc
  | x :: xs => if x > 3 && !on then acc else if x > 200 || on then second xs (acc + x) else second xs 0
def third (n : Nat) : Nat := if !(n > 3 && false) && (n > 5 || on) then n + 1 else n

@[leanto] def report (n : Nat) : String :=
  let c := match checked n with | .ok k => k | .error e => e.length
  s!"{pair n} {good n} {bad n} {array n} {one n} {none_ n} {box n} {list n} {both n} {c} {second [n, 2, 9] 1} {third n}"
end Small.Fixtures.OpenTypes
