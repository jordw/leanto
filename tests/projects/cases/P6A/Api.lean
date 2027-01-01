import Leanto

namespace P6A

@[leanto] inductive State where
  | held (items : UInt32)
  | open_
@[leanto] def mkState (n : Nat) : State := (if n % 2 == 0 then (P6A.State.held (UInt32.ofNat (n * 19)) : P6A.State) else (P6A.State.open_ : P6A.State))
@[leanto] def sizeOfState (x : State) : Nat := (match x with | .held p1 => 1 + p1.toNat | .open_ => 2)

@[leanto] structure Tree where
  type_ : (Except String P6A.State)
  index : (Leanto.Map Nat String)
  x : (List P6A.State)
  items : (List (List P6A.State))
@[leanto] def mkTree (n : Nat) : Tree := ({ type_ := (if n % 3 == 1 then .error (s!"k{n}") else .ok (P6A.mkState n) : (Except String P6A.State)), index := ((List.range (n % 4)).foldl (fun (m5 : (Leanto.Map Nat String)) i4 => m5.insert (i4 + 2) (s!"😀{i4}")) {}), x := ((List.range (n % 3)).map fun i6 => (P6A.mkState i6)), items := ((List.range (n % 3)).map fun i8 => ((List.range (i8 % 2)).map fun i9 => (P6A.mkState i9))) } : P6A.Tree)
@[leanto] def sizeOfTree (x : Tree) : Nat := ((match x.type_ with | .error v11 => v11.length + 7 | .ok w13 => (P6A.sizeOfState w13)) + (x.index.toList.foldl (fun (s17 : Nat) (v16 : Nat × String) => s17 * 3 + v16.1 + v16.2.length) 1) + (x.x.foldl (fun (s19 : Nat) (v18 : P6A.State) => s19 * 3 + (P6A.sizeOfState v18)) 1) + (x.items.foldl (fun (s23 : Nat) (v22 : (List P6A.State)) => s23 * 3 + (v22.foldl (fun (s25 : Nat) (v24 : P6A.State) => s25 * 3 + (P6A.sizeOfState v24)) 1)) 1))

@[leanto] def count (xs : P6A.Tree) (n : (P6A.State × UInt64)) (m : (List Nat)) : P6A.State :=
  let k := ((P6A.sizeOfTree xs) + ((P6A.sizeOfState n.1) + 2 * n.2.toNat) + (m.foldl (fun (s39 : Nat) (v38 : Nat) => s39 * 3 + v38) 1)) % 11
  (P6A.mkState k)

@[leanto] def score (n : P6A.State) (x : (List P6A.Tree)) (g : String → Nat) : (List Nat) :=
  let k := ((P6A.sizeOfState n) + (x.foldl (fun (s47 : Nat) (v46 : P6A.Tree) => s47 * 3 + (P6A.sizeOfTree v46)) 1)) % 5
  (List.range k).map fun i => g (s!"a b{i}")

@[leanto] def report (n : Nat) : String :=
  let r0 := P6A.count (P6A.mkTree n) ((P6A.mkState n), (UInt64.ofNat (n * 86))) ((List.range (n % 4)).map fun i31 => (i31 + 4))
  let r1 := P6A.score (P6A.mkState n) ((List.range (n % 2)).map fun i42 => (P6A.mkTree i42)) (fun v => v.length + n)
  s!"{(P6A.sizeOfState r0)} {(r1.foldl (fun (s53 : Nat) (v52 : Nat) => s53 * 3 + v52) 1)}"

end P6A
