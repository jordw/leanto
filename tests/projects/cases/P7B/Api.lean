import Leanto
import P7A.Api

namespace P7B

@[leanto] structure Node where
  index : (Except Nat UInt8)
  f : (P7A.Book UInt64 UInt8)
@[leanto] def mkNode (n : Nat) : Node := ({ index := (if n % 3 == 1 then .error (n + 4) else .ok (UInt8.ofNat (n * 11)) : (Except Nat UInt8)), f := (if n % 3 == 1 then (P7A.Book.empty (if n % 3 == 0 then none else some (UInt64.ofNat (n * 49))) : (P7A.Book UInt64 UInt8)) else (if n % 3 == 0 then (P7A.Book.closed ((UInt8.ofNat (n * 25)), (n + 2)) (n + 3) : (P7A.Book UInt64 UInt8)) else (P7A.Book.bad (UInt8.ofNat (n * 29)) (UInt64.ofNat (n * 25)) : (P7A.Book UInt64 UInt8)))) } : P7B.Node)
@[leanto] def sizeOfNode (x : Node) : Nat := ((match x.index with | .error v24 => v24 + 7 | .ok w26 => w26.toNat) + (match x.f with | .closed p29 p30 => 1 + (p29.1.toNat + 2 * p29.2) + p30 | .empty p33 => 2 + (match p33 with | none => 5 | some v34 => v34.toNat + 1) | .bad p36 p37 => 3 + p36.toNat + p37.toNat))

@[leanto] inductive E where
  | stop
  | more (items : UInt8) (again : E)
def chainE : Nat → E
  | 0 => .stop
  | n + 1 => .more (UInt8.ofNat (n * 9)) (chainE n)
@[leanto] def mkE (n : Nat) : E := chainE (n % 4)
@[leanto] def sizeOfE : E → Nat
  | .stop => 1
  | .more v r => v.toNat + 2 * sizeOfE r

@[leanto] def put (b : (List (Leanto.Map Nat (List P7B.Node)))) (m : (Array P7B.Node)) : (List String) :=
  let k := ((b.foldl (fun (s46 : Nat) (v45 : (Leanto.Map Nat (List P7B.Node))) => s46 * 3 + (v45.toList.foldl (fun (s48 : Nat) (v47 : Nat × (List P7B.Node)) => s48 * 3 + v47.1 + (v47.2.foldl (fun (s50 : Nat) (v49 : P7B.Node) => s50 * 3 + (P7B.sizeOfNode v49)) 1)) 1)) 1) + (m.foldl (fun (s54 : Nat) (v53 : P7B.Node) => s54 * 3 + (P7B.sizeOfNode v53)) 1)) % 11
  if k == 5 then ((List.range (k % 2)).map fun i60 => (s!"a b{i60}")) else [(P7A.e (s!"k{k}") (if k % 3 == 1 then .error (s!"é{k}") else .ok ((List.range (k % 4)).map fun i58 => (i58 + 2)) : (Except String (List Nat))) ((List.range (k % 4)).map fun i59 => (s!"k{i59}")).toArray), (P7A.e (s!"k{k}") (if k % 3 == 1 then .error (s!"é{k}") else .ok ((List.range (k % 4)).map fun i58 => (i58 + 2)) : (Except String (List Nat))) ((List.range (k % 4)).map fun i59 => (s!"k{i59}")).toArray)]

@[leanto] def a (y : (Except P7B.Node (List P7B.Node))) : Nat :=
  (match y with | .error v65 => (P7B.sizeOfNode v65) + 7 | .ok w67 => (w67.foldl (fun (s71 : Nat) (v70 : P7B.Node) => s71 * 3 + (P7B.sizeOfNode v70)) 1))

@[leanto] def find (m : (List P7B.Node)) (f : P7B.E) (y : P7B.E) : (Except String (List String)) :=
  let k := ((m.foldl (fun (s79 : Nat) (v78 : P7B.Node) => s79 * 3 + (P7B.sizeOfNode v78)) 1) + (P7B.sizeOfE f) + (P7B.sizeOfE y)) % 11
  if k == 5 then (if k % 3 == 1 then .error (s!"k{k}") else .ok ((List.range (k % 3)).map fun i94 => (s!"a b{i94}")) : (Except String (List String))) else if k == 0 then .error "none" else .ok (P7B.put ((List.range (k % 3)).map fun i86 => ((List.range (i86 % 4)).foldl (fun (m88 : (Leanto.Map Nat (List P7B.Node))) i87 => m88.insert (i87 + 3) ((List.range (i87 % 4)).map fun i89 => (P7B.mkNode i89))) {})) ((List.range (k % 4)).map fun i91 => (P7B.mkNode i91)).toArray)

@[leanto] def report (n : Nat) : String :=
  let r0 := P7B.put ((List.range (n % 2)).map fun i38 => ((List.range (i38 % 4)).foldl (fun (m40 : (Leanto.Map Nat (List P7B.Node))) i39 => m40.insert (i39 + 4) ((List.range (i39 % 4)).map fun i41 => (P7B.mkNode i41))) {})) ((List.range (n % 3)).map fun i43 => (P7B.mkNode i43)).toArray
  let r1 := P7B.a (if n % 3 == 1 then .error (P7B.mkNode n) else .ok ((List.range (n % 2)).map fun i63 => (P7B.mkNode i63)) : (Except P7B.Node (List P7B.Node)))
  let r2 := P7B.find ((List.range (n % 3)).map fun i74 => (P7B.mkNode i74)) (P7B.mkE n) (P7B.mkE n)
  s!"{(r0.foldl (fun (s96 : Nat) (v95 : String) => s96 * 3 + v95.length) 1)} {r1} {(match r2 with | .error v97 => v97.length + 7 | .ok w99 => (w99.foldl (fun (s101 : Nat) (v100 : String) => s101 * 3 + v100.length) 1))}"

end P7B
