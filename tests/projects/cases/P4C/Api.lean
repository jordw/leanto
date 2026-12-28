import P4A.Api
import P4B.Api

namespace P4C

/-- Its map's node checks a sum with a list in it, of another model's types. -/
@[leanto] structure Tree where
  index : Leanto.Map Nat (Except P4A.Page (List P4A.Item))
  key : Nat
@[leanto] def tree (n : Nat) : Tree := {
  index := (Leanto.Map.empty : Leanto.Map Nat (Except P4A.Page (List P4A.Item))).insert n (if n % 2 == 0 then .error (P4A.page n) else .ok [P4A.item n])
  key := n }
@[leanto] def sizeOfTree (t : Tree) : Nat :=
  t.index.toList.foldl (fun s p => s * 3 + p.1 + (match p.2 with | .error q => P4A.sizeOfPage q | .ok is => (is.map P4A.sizeOfItem).foldl (· + ·) 0)) t.key
@[leanto] def check (m : Option (Char × P4B.Value)) (o : P4B.Order P4A.Page) : Nat :=
  (match m with | none => 5 | some v => v.1.toNat + P4B.sizeOfValue v.2) + (o.type_.toList.foldl (fun s p => s * 3 + p.1 + P4B.sizeOfValue p.2) 1) + P4A.sizeOfPage o.left
@[leanto] def report (n : Nat) : String :=
  s!"{sizeOfTree (tree n)} {check (if n % 2 == 0 then none else some ('x', P4B.value n)) { type_ := (Leanto.Map.empty : Leanto.Map Nat P4B.Value).insert n (P4B.value n), left := P4A.page n }}"

end P4C
