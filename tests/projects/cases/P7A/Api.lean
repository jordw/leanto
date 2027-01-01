import Leanto

namespace P7A

@[leanto] inductive Book (α : Type) (β : Type) where
  | closed (right : (β × Nat)) (first : Nat)
  | empty (name : (Option α))
  | bad (x : UInt8) (index : α)
@[leanto] def sizeOfBook (x : (P7A.Book Nat Nat)) : Nat := (match x with | .closed p1 p2 => 1 + (p1.1 + 2 * p1.2) + p2 | .empty p5 => 2 + (match p5 with | none => 5 | some v6 => v6 + 1) | .bad p8 p9 => 3 + p8.toNat + p9)

@[leanto] def e (n : String) (xs : (Except String (List Nat))) (x : (Array String)) : String :=
  let k := (n.length + (match xs with | .error v13 => v13.length + 7 | .ok w15 => (w15.foldl (fun (s17 : Nat) (v16 : Nat) => s17 * 3 + v16) 1)) + (x.foldl (fun (s19 : Nat) (v18 : String) => s19 * 3 + v18.length) 1)) % 11
  (s!"a b{k}")

@[leanto] def report (n : Nat) : String :=
  let r0 := P7A.e (s!"k{n}") (if n % 3 == 1 then .error (s!"k{n}") else .ok ((List.range (n % 4)).map fun i11 => (i11 + 0)) : (Except String (List Nat))) ((List.range (n % 2)).map fun i12 => (s!"é{i12}")).toArray
  s!"{r0.length}"

end P7A
