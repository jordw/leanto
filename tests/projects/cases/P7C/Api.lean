import Leanto
import P7A.Api
import P7B.Api

namespace P7C

@[leanto] structure Result where
  kind : (Leanto.Map Nat Char)
  right : Nat
  first : (Leanto.Map String (Option P7B.E))
@[leanto] def mkResult (n : Nat) : Result := ({ kind := ((List.range (n % 4)).foldl (fun (m103 : (Leanto.Map Nat Char)) i102 => m103.insert (i102 + 2) (if i102 % 2 == 0 then 'x' else 'é')) {}), right := (n + 3), first := ((List.range (n % 4)).foldl (fun (m105 : (Leanto.Map String (Option P7B.E))) i104 => m105.insert (s!"é{i104}") (if i104 % 3 == 0 then none else some (P7B.mkE i104))) {}) } : P7C.Result)
@[leanto] def sizeOfResult (x : Result) : Nat := ((x.kind.toList.foldl (fun (s109 : Nat) (v108 : Nat × Char) => s109 * 3 + v108.1 + v108.2.toNat) 1) + x.right + (x.first.toList.foldl (fun (s111 : Nat) (v110 : String × (Option P7B.E)) => s111 * 3 + v110.1.length + (match v110.2 with | none => 5 | some v112 => (P7B.sizeOfE v112) + 1)) 1))

@[leanto] structure Event (α : Type) where
  value : (P7A.Book α P7B.Node)
  kind : (Array Nat)
@[leanto] def sizeOfEvent (x : (P7C.Event Nat)) : Nat := ((match x.value with | .closed p118 p119 => 1 + ((P7B.sizeOfNode p118.1) + 2 * p118.2) + p119 | .empty p124 => 2 + (match p124 with | none => 5 | some v125 => v125 + 1) | .bad p127 p128 => 3 + p127.toNat + p128) + (x.kind.foldl (fun (s130 : Nat) (v129 : Nat) => s130 * 3 + v129) 1))

@[leanto] structure Shelf (α : Type) where
  name : (Option P7B.Node)
  e : α
  a : α
@[leanto] def sizeOfShelf (x : (P7C.Shelf Nat)) : Nat := ((match x.name with | none => 5 | some v131 => (P7B.sizeOfNode v131) + 1) + x.e + x.a)

@[leanto] def f (f : (Leanto.Map String Nat)) (n : UInt8) (g : Char → Nat) : (List Nat) :=
  let k := ((f.toList.foldl (fun (s138 : Nat) (v137 : String × Nat) => s138 * 3 + v137.1.length + v137.2) 1) + n.toNat) % 5
  (List.range k).map fun i => g (if i % 2 == 0 then 'x' else 'é')

@[leanto] def size (xs : P7B.Node) (x : (Option (Option Int))) (b : P7B.E) : (P7C.Shelf P7B.E) :=
  let k := ((P7B.sizeOfNode xs) + (match x with | none => 5 | some v145 => (match v145 with | none => 5 | some v147 => (v147 + 9).toNat + 1) + 1) + (P7B.sizeOfE b)) % 11
  ({ name := (if k % 3 == 0 then none else some (P7B.mkNode k)), e := (P7B.mkE k), a := (P7B.mkE k) } : (P7C.Shelf P7B.E))

@[leanto] def find (m : (Option P7B.E)) : (Option (P7C.Shelf P7B.E)) :=
  let k := ((match m with | none => 5 | some v158 => (P7B.sizeOfE v158) + 1)) % 11
  if k == 5 then (if k % 3 == 0 then none else some ({ name := (if k % 3 == 0 then none else some (P7B.mkNode k)), e := (P7B.mkE k), a := (P7B.mkE k) } : (P7C.Shelf P7B.E))) else some (P7C.size (P7B.mkNode k) (if k % 3 == 0 then none else some (if k % 3 == 0 then none else some (Int.ofNat k - 5))) (P7B.mkE k))

@[leanto] def report (n : Nat) : String :=
  let r0 := P7C.f ((List.range (n % 4)).foldl (fun (m136 : (Leanto.Map String Nat)) i135 => m136.insert (s!"k{i135}") (i135 + 4)) {}) (UInt8.ofNat (n * 12)) (fun v => v.toNat + n)
  let r1 := P7C.size (P7B.mkNode n) (if n % 3 == 0 then none else some (if n % 3 == 0 then none else some (Int.ofNat n - 5))) (P7B.mkE n)
  let r2 := P7C.find (if n % 3 == 0 then none else some (P7B.mkE n))
  s!"{(r0.foldl (fun (s173 : Nat) (v172 : Nat) => s173 * 3 + v172) 1)} {((match r1.name with | none => 5 | some v176 => (P7B.sizeOfNode v176) + 1) + (P7B.sizeOfE r1.e) + (P7B.sizeOfE r1.a))} {(match r2 with | none => 5 | some v184 => ((match v184.name with | none => 5 | some v188 => (P7B.sizeOfNode v188) + 1) + (P7B.sizeOfE v184.e) + (P7B.sizeOfE v184.a)) + 1)}"

end P7C
