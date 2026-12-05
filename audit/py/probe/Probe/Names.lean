import Leanto
/-! Identifier collisions: Python keywords and builtins, a structure named
like a type parameter, fields that snake-case to one name. -/
namespace Probe.Names

/-- A structure named `A`: generic functions call their first type
parameter `A` too. -/
@[leanto] structure A where
  x : Nat
  deriving BEq, Repr

@[leanto] def pairWithA {α : Type} (y : α) (n : Nat) : α × A := (y, ⟨n⟩)

@[leanto] def firstA {α : Type} (ys : List α) (n : Nat) : Option α × A := (ys.head?, { x := n + 1 })

/-- A field named like a builtin type, then a field of that type. -/
@[leanto] structure Token where
  str : String
  int : Nat
  name : String
  count : Nat

@[leanto] def tokenShow (t : Token) : String := s!"{t.str}/{t.int}/{t.name}/{t.count}"

/-- Functions named like builtins and soft keywords. -/
@[leanto] def list (n : Nat) : List Nat := List.range n
@[leanto] def type (n : Nat) : String := if n == 0 then "zero" else "pos"
@[leanto] def id (n : Nat) : Nat := n + 1
@[leanto] def «match» (s : String) : Bool := s == "m"
@[leanto] def print (n : Nat) : String := toString n
@[leanto] def len (xs : List Nat) : Nat := xs.length + 100
@[leanto] def useAll (n : Nat) : String :=
  s!"{(list n).length} {type n} {id n} {«match» "m"} {print n} {len [1, 2]} {(List.range n).length}"

/-- An enum whose constructors are Python keywords. -/
@[leanto] inductive Kw where
  | none | true | «class» | «import»
  deriving BEq, Repr

@[leanto] def kwCode : Kw → Nat
  | .none => 0 | .true => 1 | .class => 2 | .import => 3

/-- A union whose constructors are named like builtins. -/
@[leanto] inductive Val where
  | int (n : Int)
  | str (s : String)
  | list (xs : List Nat)
  | object

@[leanto] def valShow : Val → String
  | .int n => s!"int {n}"
  | .str s => s!"str {s}"
  | .list xs => s!"list {xs}"
  | .object => "object"

@[leanto] def report : String :=
  s!"pairWithA = {(pairWithA "y" 3).2.x}\n" ++
  s!"firstA = {(firstA [7, 8] 3).2.x} {(firstA [7, 8] 3).1.getD 0}\n" ++
  s!"tokenShow = {tokenShow ⟨"s", 1, "n", 2⟩}\n" ++
  s!"useAll = {useAll 3}\n" ++
  s!"kwCode = {[Kw.none, .true, .class, .import].map kwCode}\n" ++
  s!"valShow = {[Val.int (-1), .str "a", .list [1], .object].map valShow}\n"

#eval IO.print report

end Probe.Names
