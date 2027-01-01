import Leanto
/-! Maps in maps, with lists in the inner ones, a tree of trees, and a type with a `Map` of its parameter that is used at a list: the conversion
for the host took a value's own parts for one that holds itself, and refused. -/
namespace Small.Fixtures.MapsInside
abbrev Inner := Leanto.Map String (List Nat)
structure Book where
  pages : Leanto.Map Nat Inner
  last : Option Inner
@[leanto] def add (m : Leanto.Map Nat Inner) (k : Nat) (s : String) (xs : List Nat) : Leanto.Map Nat Inner :=
  m.insert k (((m.get? k).getD Leanto.Map.empty).insert s xs)
@[leanto] def book (n : Nat) : Book :=
  let m := add (add (add Leanto.Map.empty n "a" [n, 1]) (n + 1) "b" []) n "c" [2, n]
  { pages := m, last := m.get? n }
def inner (m : Inner) : Nat := m.toList.foldl (fun a p => p.2.foldl (· + ·) (a * 3 + p.1.length)) 0
@[leanto] def total (b : Book) : Nat :=
  b.pages.toList.foldl (fun a p => a * 2 + p.1 + inner p.2) 0 + (match b.last with | some m => inner m | none => 0)
@[leanto] def deep (m : Leanto.Map String (Leanto.Map Nat (Leanto.Map String (List Nat)))) : Nat :=
  m.toList.foldl (fun a p => p.2.toList.foldl (fun a q => a + q.1 + inner q.2) a) 0
inductive Rose (α : Type) where
  | node (value : α) (kids : List (Rose α))
@[leanto] def leaf (v : Nat) (vs : List Nat) : Rose Nat := .node v (vs.map fun n => .node n [])
@[leanto] def twice (r : Rose (Rose Nat)) : Nat := match r with | .node (.node v ks) us => v + ks.length * 10 + us.length * 100
structure Shelf (α : Type) where
  of : Leanto.Map Nat α
  first : α
@[leanto] def shelf (n : Nat) : Shelf (List Nat) := { of := Leanto.Map.empty.insert n [n, 2], first := [n] }
@[leanto] def onShelf (s : Shelf (List Nat)) : Nat := s.of.toList.foldl (fun a p => p.2.foldl (· + ·) (a + p.1)) s.first.length
@[leanto] def report (n : Nat) : String :=
  s!"{twice (.node (leaf n [1, n]) [.node (leaf 3 []) []])} {onShelf (shelf n)} {total (book n)} {deep (Leanto.Map.ofList [("x", (book n).pages), ("y", (book (n + 2)).pages)])}"
end Small.Fixtures.MapsInside
