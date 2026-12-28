import P2A.Api

namespace P2B

@[leanto] structure Item where
  name : String
  tags : List String
@[leanto] structure Shelf where
  items : P2A.Paged Item
  last : P2A.Answer Item (List Item)
@[leanto] def item (n : Nat) : Item := { name := s!"item {n}", tags := (List.range (n % 3)).map toString }
@[leanto] def shelf (n : Nat) : Shelf := {
  items := { size := item n, items := (List.range (n % 4)).map item, next := if n % 2 == 0 then none else some (item 1) }
  last := if n % 4 == 0 then .known (item 2) else if n % 4 == 1 then .both (item 1) [item 2, item 5] 3
    else .failed (if n % 4 == 2 then .ok (item n) else .error "none") }
@[leanto] def weight (i : Item) : Nat := i.name.length + i.tags.length
@[leanto] def count (s : Shelf) : Nat :=
  weight s.items.size + (s.items.items.map weight).foldl (· + ·) 0 + (match s.items.next with | none => 0 | some i => weight i) +
    (match s.last with
      | .known i => weight i
      | .both i is n => weight i + (is.map weight).foldl (· + ·) n.toNat
      | .failed (.ok i) => 2 * weight i
      | .failed (.error e) => e.length)
@[leanto] def find (n : Nat) (s : Shelf) : Except String Item :=
  if n < s.items.items.length then .ok s.items.size else .error s!"no {n}"
@[leanto] def report (n : Nat) : String :=
  s!"{count (shelf n)} {match find (n / 2) (shelf n) with | .ok i => i.name | .error e => e}"

end P2B
