import Leanto
/-!
Functions that call themselves for the rest of the list that they make: `x :: f rest`. Each is a loop in every language, so a long
list doesn't overflow the stack.
-/
namespace Small.Fixtures.ListMaking

/-- The rest changes with each step, so this is no fold. -/
def split (cents people : Nat) : List Nat :=
  match people with
  | 0 => []
  | others + 1 =>
    let share := cents / (others + 1)
    share :: split (cents - share) others

inductive Token where
  | word | number (n : Nat)
  deriving DecidableEq, Repr

/-- In some branches nothing is added, in others two at once. -/
def lex (cs : List Char) (n : Nat) : List Token :=
  match cs with
  | [] => if n = 0 then [] else [.number n]
  | c :: rest =>
    if c.isDigit then lex rest (n * 10 + (c.toNat - '0'.toNat))
    else if n = 0 then .word :: lex rest 0
    else [.number n, .word] ++ lex rest 0

/-- Two lists at a time, and another argument that changes. -/
def pairs (xs ys : List Nat) (k : Nat) : List Nat :=
  match xs, ys with
  | x :: xs, y :: ys => (x + y) :: k :: pairs xs ys (k + 1)
  | [], ys => ys
  | xs, [] => xs ++ [k]

/-- It ends by its size, not by its shape. -/
def halves (n : Nat) : List Nat := if h : n = 0 then [] else n :: halves (n / 2)
termination_by n
decreasing_by omega

/-- Of any type. -/
def fill (n : Nat) (x : α) : List α :=
  match n with
  | 0 => []
  | n + 1 => x :: fill n x

/-- Texts: each one is put before the rest. -/
def lines (n : Nat) (indent : String) : List String :=
  match n with
  | 0 => ["end"]
  | n + 1 => (indent ++ toString n) :: lines n (if n % 2 == 0 then indent else indent ++ " ")

/-- Calls itself in another way too, so it is no such loop. -/
def heads (n : Nat) : List Nat :=
  match n with
  | 0 => []
  | n + 1 => ((heads n).length + 1) :: heads (n / 2)
termination_by n
decreasing_by all_goals omega

/-- With a name that only Lean has, and the library's of that kind. -/
def down' : Nat → List Nat
  | 0 => []
  | n + 1 => n :: down' n

def sum (xs : List Nat) : Nat := xs.foldl (· + ·) 0

/-- What only a loop gets to the end of. -/
def long (n : Nat) : Nat :=
  sum (split (3 * n) n) + (lex (List.replicate n 'a') 0).length + sum (pairs (fill n 1) (fill n 2) 0) + (fill n true).length

@[leanto] def report (n : Nat) : String :=
  if n > 200 then toString (long (n * 1000)) else
  let tokens := (lex (s!"a{n}bc{n * 7}".toList) 0).map fun
    | .word => "w"
    | .number n => toString n
  s!"{split 1000 n} {tokens} {pairs (split 50 n) (split 7 3) n} {halves n} {fill n "x"} {lines n ""} {heads (n % 10)} {down' n} {List.range' 3 n 2} {[2:n].toList}"

end Small.Fixtures.ListMaking
