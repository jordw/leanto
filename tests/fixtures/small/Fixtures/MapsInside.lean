import Leanto
/-! Maps in maps, with lists in the inner ones: the conversion for the host took a map's own subtrees for a map in itself, and refused. -/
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
@[leanto] def report (n : Nat) : String :=
  s!"{total (book n)} {deep (Leanto.Map.ofList [("x", (book n).pages), ("y", (book (n + 2)).pages)])}"
end Small.Fixtures.MapsInside
