import Leanto
/-! A type with a `Leanto.Map` or a `Leanto.Set` in it derives what others do (Leanto/MapInstances.lean): a failing `#guard` or
example fails this file. -/
open Leanto

structure Stock where
  items : Leanto.Map String Nat
  seen : Leanto.Set Nat
  deriving Repr, BEq, DecidableEq, Hashable, EncodeJson, DecodeJson

def ab : Stock := ⟨.ofList [("a", 1), ("b", 2), ("c", 3)], .ofList [1, 2]⟩
def ba : Stock := ⟨.ofList [("c", 3), ("b", 2), ("a", 1)], .ofList [2, 1]⟩
def big (es : List Nat) : Leanto.Map Nat Nat := .ofList (es.map fun k => (k, k))

-- the entries, whatever the order that they came in, or the tree that they are in
#guard big [1, 2] == big [2, 1]
#guard big [1, 2] ≠ big [2, 1]
#guard hash (big [1, 2]) == hash (big [2, 1])
#guard big [1, 2] != big [1, 3]
#guard (Leanto.Set.ofList [1, 2] : Leanto.Set Nat) == .ofList [2, 1]
#guard encodeJson ab == encodeJson ba
#guard encodeJson ab == "{\"items\":[[\"a\",\"1\"],[\"b\",\"2\"],[\"c\",\"3\"]],\"seen\":[\"1\",\"2\"]}"
#guard toString (repr (big [2, 1])) == "Leanto.Map.ofList [(1, 1), (2, 2)]"

def decoded (α : Type) [DecodeJson α] [BEq α] (s : String) (x : α) : Bool := match decodeJsonText (α := α) s with | .ok y => y == x | .error _ => false
def refused (α : Type) [DecodeJson α] (s at_ : String) : Bool := match decodeJsonText (α := α) s with | .ok _ => false | .error e => (e.splitOn at_).length == 2
#guard decoded (Leanto.Map Nat Nat) (encodeJson (big (List.range 50))) (big (List.range 50).reverse)
#guard decoded (Leanto.Set Nat) "[\"1\",\"2\"]" (.ofList [2, 1])
#guard decoded (Leanto.Map Nat Nat) "[]" {}
-- a key that is there twice, or out of order, and what isn't a list of pairs
#guard refused (Leanto.Map Nat Nat) "[[\"1\",\"1\"],[\"1\",\"2\"]]" "$[1]"
#guard refused (Leanto.Map Nat Nat) "[[\"0\",\"0\"],[\"2\",\"1\"],[\"1\",\"2\"]]" "$[2]"
#guard refused (Leanto.Set Nat) "[\"2\",\"1\"]" "$[1]"
#guard refused (Leanto.Map Nat Nat) "{}" "$"

example (es : List (Nat × Nat)) : (Leanto.Map.ofList es).Sorted := Leanto.Map.ofList_sorted es

/-! A machine whose state has a map in it: `DecidableEq` gives it the lawful `==` that a machine needs. -/
structure Votes where
  by_ : Leanto.Map Nat Bool
  deriving Repr, DecidableEq, Hashable, EncodeJson, DecodeJson

inductive Vote | yes (who : Nat) | no (who : Nat)
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

@[leanto_machine] def votes : Machine Votes Vote where
  init := ⟨{}⟩
  step s v := match v with
    | .yes n => if s.by_.contains n then none else some ⟨s.by_.insert n true⟩
    | .no n => if s.by_.contains n then none else some ⟨s.by_.insert n false⟩
  inputs := [.yes 1, .no 1, .yes 2, .no 2]
  invariants := [⟨"atMostTwo", fun s => s.by_.size ≤ 2⟩]
  settled s := s.by_.size == 2
#guard (votes.check "votes").ok
