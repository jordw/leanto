import Leanto
import P6A.Api

namespace P6B

@[leanto] structure Item where
  e : P6A.Tree
  type_ : P6A.State
  right : ((Leanto.Map Nat P6A.Tree) × (Option P6A.State))
@[leanto] def mkItem (n : Nat) : Item := ({ e := (P6A.mkTree n), type_ := (P6A.mkState n), right := (((List.range (n % 4)).foldl (fun (m58 : (Leanto.Map Nat P6A.Tree)) i57 => m58.insert (i57 + 3) (P6A.mkTree i57)) {}), (if n % 3 == 0 then none else some (P6A.mkState n))) } : P6B.Item)
@[leanto] def sizeOfItem (x : Item) : Nat := ((P6A.sizeOfTree x.e) + (P6A.sizeOfState x.type_) + ((x.right.1.toList.foldl (fun (s69 : Nat) (v68 : Nat × P6A.Tree) => s69 * 3 + v68.1 + (P6A.sizeOfTree v68.2)) 1) + 2 * (match x.right.2 with | none => 5 | some v72 => (P6A.sizeOfState v72) + 1)))

@[leanto] inductive E where
  | stop
  | more (result : (List P6B.Item)) (again : E)
def chainE : Nat → E
  | 0 => .stop
  | n + 1 => .more ((List.range (n % 2)).map fun i76 => (P6B.mkItem i76)) (chainE n)
@[leanto] def mkE (n : Nat) : E := chainE (n % 4)
@[leanto] def sizeOfE : E → Nat
  | .stop => 1
  | .more v r => (v.foldl (fun (s79 : Nat) (v78 : P6B.Item) => s79 * 3 + (P6B.sizeOfItem v78)) 1) + 2 * sizeOfE r

@[leanto] structure Node where
  value : (Except P6B.Item P6B.E)
@[leanto] def mkNode (n : Nat) : Node := ({ value := (if n % 3 == 1 then .error (P6B.mkItem n) else .ok (P6B.mkE n) : (Except P6B.Item P6B.E)) } : P6B.Node)
@[leanto] def sizeOfNode (x : Node) : Nat := ((match x.value with | .error v85 => (P6B.sizeOfItem v85) + 7 | .ok w87 => (P6B.sizeOfE w87)))

@[leanto] def f (x : (Except P6B.Item P6B.Node)) : (Array (List (Except P6B.E P6A.State))) :=
  let k := ((match x with | .error v95 => (P6B.sizeOfItem v95) + 7 | .ok w97 => (P6B.sizeOfNode w97))) % 11
  ((List.range (k % 3)).map fun i102 => ((List.range (i102 % 2)).map fun i103 => (if i103 % 3 == 1 then .error (P6B.mkE i103) else .ok (P6A.mkState i103) : (Except P6B.E P6A.State)))).toArray

@[leanto] def update (f : (Except P6B.Item P6A.Tree)) (y : Bool) : Nat :=
  (match f with | .error v110 => (P6B.sizeOfItem v110) + 7 | .ok w112 => (P6A.sizeOfTree w112)) + (if y then 1 else 2)

@[leanto] def report (n : Nat) : String :=
  let r0 := P6B.f (if n % 3 == 1 then .error (P6B.mkItem n) else .ok (P6B.mkNode n) : (Except P6B.Item P6B.Node))
  let r1 := P6B.update (if n % 3 == 1 then .error (P6B.mkItem n) else .ok (P6A.mkTree n) : (Except P6B.Item P6A.Tree)) (n % 2 == 1)
  s!"{(r0.foldl (fun (s118 : Nat) (v117 : (List (Except P6B.E P6A.State))) => s118 * 3 + (v117.foldl (fun (s120 : Nat) (v119 : (Except P6B.E P6A.State)) => s120 * 3 + (match v119 with | .error v121 => (P6B.sizeOfE v121) + 7 | .ok w123 => (P6A.sizeOfState w123))) 1)) 1)} {r1}"

end P6B
