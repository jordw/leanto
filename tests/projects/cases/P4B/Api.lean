import P4A.Api

namespace P4B

@[leanto] inductive Value where
  | stop
  | more (left : Leanto.Map Nat P4A.Page × Array String) (again : Value)
@[leanto] structure Order (α : Type) where
  type_ : Leanto.Map Nat Value
  left : α
@[leanto] def value (n : Nat) : Value :=
  .more ((List.range (n % 4)).foldl (fun (m : Leanto.Map Nat P4A.Page) i => m.insert i (P4A.page i)) {}, #[s!"a{n}"]) .stop
@[leanto] def sizeOfValue : Value → Nat
  | .stop => 1
  | .more v r => v.1.toList.foldl (fun s p => s * 3 + p.1 + P4A.sizeOfPage p.2) 1 + v.2.size + sizeOfValue r
@[leanto] def sizeOfOrder (o : Order Nat) : Nat := o.type_.toList.foldl (fun s p => s + sizeOfValue p.2) o.left
/-- Of a model that uses this one and not that of `Entry`. -/
@[leanto] def score (n : Nat) (e : P4A.Entry Char) : Option (List (Leanto.Map String (Option Int))) :=
  let k := n + (match e.kind with | .error m => m | .ok c => c.toNat) + e.of.toNat
  if k % 3 == 0 then none else some ((List.range (k % 3)).map fun i => (Leanto.Map.empty : Leanto.Map String (Option Int)).insert s!"k{i}" (if i == 0 then none else some (Int.ofNat i)))
@[leanto] def report (n : Nat) : String :=
  s!"{sizeOfValue (value n)} {sizeOfOrder { type_ := (Leanto.Map.empty : Leanto.Map Nat Value).insert n (value n), left := 2 }} {((score n { kind := .ok 'x', of := 'y' }).getD []).length}"

end P4B
