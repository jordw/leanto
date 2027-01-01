import Leanto
import P6A.Api
import P6B.Api

namespace P6C

@[leanto] inductive Shelf where
  | held (left : (Leanto.Map Nat (P6A.State × (Option P6A.Tree))))
  | some_ (x : P6B.Node)
  | paid (x : (Except P6B.Node (List (List P6B.Node)))) (first : (Leanto.Map Nat (Option (List P6A.Tree))))
@[leanto] def mkShelf (n : Nat) : Shelf := (if n % 3 == 1 then (P6C.Shelf.some_ (P6B.mkNode n) : P6C.Shelf) else (if n % 3 == 0 then (P6C.Shelf.held ((List.range (n % 4)).foldl (fun (m139 : (Leanto.Map Nat (P6A.State × (Option P6A.Tree)))) i138 => m139.insert (i138 + 3) ((P6A.mkState i138), (if i138 % 3 == 0 then none else some (P6A.mkTree i138)))) {}) : P6C.Shelf) else (P6C.Shelf.paid (if n % 3 == 1 then .error (P6B.mkNode n) else .ok ((List.range (n % 4)).map fun i130 => ((List.range (i130 % 3)).map fun i131 => (P6B.mkNode i131))) : (Except P6B.Node (List (List P6B.Node)))) ((List.range (n % 4)).foldl (fun (m134 : (Leanto.Map Nat (Option (List P6A.Tree)))) i133 => m134.insert (i133 + 0) (if i133 % 3 == 0 then none else some ((List.range (i133 % 2)).map fun i136 => (P6A.mkTree i136)))) {}) : P6C.Shelf)))
@[leanto] def sizeOfShelf (x : Shelf) : Nat := (match x with | .held p145 => 1 + (p145.toList.foldl (fun (s147 : Nat) (v146 : Nat × (P6A.State × (Option P6A.Tree))) => s147 * 3 + v146.1 + ((P6A.sizeOfState v146.2.1) + 2 * (match v146.2.2 with | none => 5 | some v152 => (P6A.sizeOfTree v152) + 1))) 1) | .some_ p156 => 2 + (P6B.sizeOfNode p156) | .paid p159 p160 => 3 + (match p159 with | .error v161 => (P6B.sizeOfNode v161) + 7 | .ok w163 => (w163.foldl (fun (s167 : Nat) (v166 : (List P6B.Node)) => s167 * 3 + (v166.foldl (fun (s169 : Nat) (v168 : P6B.Node) => s169 * 3 + (P6B.sizeOfNode v168)) 1)) 1)) + (p160.toList.foldl (fun (s173 : Nat) (v172 : Nat × (Option (List P6A.Tree))) => s173 * 3 + v172.1 + (match v172.2 with | none => 5 | some v174 => (v174.foldl (fun (s177 : Nat) (v176 : P6A.Tree) => s177 * 3 + (P6A.sizeOfTree v176)) 1) + 1)) 1))

@[leanto] def total (f : UInt8) (n : (List P6B.Node)) : (List P6B.Node) :=
  let k := f.toNat + (n.foldl (fun (s183 : Nat) (v182 : P6B.Node) => s183 * 3 + (P6B.sizeOfNode v182)) 1) % 11
  if f.toNat + (n.foldl (fun (s183 : Nat) (v182 : P6B.Node) => s183 * 3 + (P6B.sizeOfNode v182)) 1) % 2 == 0 then n else ((List.range (k % 3)).map fun i186 => (P6B.mkNode i186))

@[leanto] def count (f : (Option (List Char))) (xs : (Except P6A.State (Except P6B.Item P6B.Node))) : (List Nat) :=
  let k := ((match f with | none => 5 | some v195 => (v195.foldl (fun (s198 : Nat) (v197 : Char) => s198 * 3 + v197.toNat) 1) + 1) + (match xs with | .error v199 => (P6A.sizeOfState v199) + 7 | .ok w201 => (match w201 with | .error v204 => (P6B.sizeOfItem v204) + 7 | .ok w206 => (P6B.sizeOfNode w206)))) % 11
  if k == 5 then ((List.range (k % 3)).map fun i214 => (i214 + 0)) else [(P6B.update (if k % 3 == 1 then .error (P6B.mkItem k) else .ok (P6A.mkTree k) : (Except P6B.Item P6A.Tree)) (k % 2 == 0)), (P6B.update (if k % 3 == 1 then .error (P6B.mkItem k) else .ok (P6A.mkTree k) : (Except P6B.Item P6A.Tree)) (k % 2 == 0))]

@[leanto] def report (n : Nat) : String :=
  let r0 := P6C.total (UInt8.ofNat (n * 51)) ((List.range (n % 2)).map fun i180 => (P6B.mkNode i180))
  let r1 := P6C.count (if n % 3 == 0 then none else some ((List.range (n % 4)).map fun i189 => (if i189 % 2 == 0 then 'x' else 'é'))) (if n % 3 == 1 then .error (P6A.mkState n) else .ok (if n % 3 == 1 then .error (P6B.mkItem n) else .ok (P6B.mkNode n) : (Except P6B.Item P6B.Node)) : (Except P6A.State (Except P6B.Item P6B.Node)))
  s!"{(r0.foldl (fun (s216 : Nat) (v215 : P6B.Node) => s216 * 3 + (P6B.sizeOfNode v215)) 1)} {(r1.foldl (fun (s220 : Nat) (v219 : Nat) => s220 * 3 + v219) 1)}"

end P6C
