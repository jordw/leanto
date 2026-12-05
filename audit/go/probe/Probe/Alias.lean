import Leanto
import Std.Data.HashMap
/-! Aliasing against in-place array updates (Leanto/Own.lean) under Go's
slice semantics: every case keeps an old value and updates a new one. -/
namespace Probe.Alias
open Std

def sa (a : Array Nat) : String := "[" ++ ",".intercalate (a.toList.map toString) ++ "]"
def sl (a : List Nat) : String := "[" ++ ",".intercalate (a.map toString) ++ "]"

@[leanto] def extractPush (n : Nat) : String :=
  let a := Array.range n
  let b := a.extract 0 2
  let c := b.push 99
  let d := b.push 98
  s!"{sa a} {sa b} {sa c} {sa d}"

@[leanto] def snapshots (n : Nat) : String := Id.run do
  let mut acc : Array Nat := #[]
  let mut snaps : List (Array Nat) := []
  for i in [0:n] do
    acc := acc.push i
    snaps := snaps ++ [acc]
  return " ".intercalate (snaps.map sa)

@[leanto] def pairReturn (n : Nat) : String := Id.run do
  let mut a : Array Nat := #[]
  for i in [0:n] do
    a := a.push i
  let b := a.push 100
  let c := a.push 200
  return s!"{sa a} {sa b} {sa c}"

@[leanto] structure St where
  log : Array Nat
  n : Nat

@[leanto] def step (s : St) (x : Nat) : St := { s with log := s.log.push x, n := s.n + 1 }

@[leanto] def keepOld (k : Nat) : String := Id.run do
  let mut s : St := ⟨#[], 0⟩
  let mut olds : List St := []
  for i in [0:k] do
    if i % 2 == 0 then olds := s :: olds
    s := step s i
  return s!"{sa s.log} " ++ " ".intercalate (olds.map (sa ·.log))

@[leanto] def twoSteps (k : Nat) : String :=
  let s0 : St := ⟨#[1, 2], 0⟩
  let s1 := (List.range k).foldl step s0
  let s2 := step s1 7
  let s3 := step s1 8
  s!"{sa s1.log} {sa s2.log} {sa s3.log}"

@[leanto] def setKeepOld (n : Nat) : String := Id.run do
  let mut arr := Array.range n
  let old := arr
  for i in [0:n] do
    arr := arr.set! i (i * 10)
  return s!"{sa old} {sa arr}"

@[leanto] def dropAppend (xs : List Nat) : String := Id.run do
  let r := xs.drop 1
  let mut acc := r
  for x in [7, 8] do
    acc := acc ++ [x]
  let mut acc2 := r
  for x in [5] do
    acc2 := acc2 ++ [x]
  return s!"{sl xs} {sl r} {sl acc} {sl acc2}"

@[leanto] def mapValues (n : Nat) : String := Id.run do
  let mut arr : Array Nat := #[]
  let mut m : HashMap Nat (Array Nat) := {}
  for i in [0:n] do
    arr := arr.push i
    m := m.insert i arr
  return " ".intercalate ((List.range n).map fun i => sa (m.getD i #[]))

@[leanto] def closureKeep (n : Nat) : String := Id.run do
  let mut arr := Array.range (n + 1)
  let f := fun (i : Nat) => arr[i]!
  for i in [0:n] do
    arr := arr.set! i 99
  return s!"{f 0} {sa arr}"

@[leanto] def optKeep (n : Nat) : String := Id.run do
  let mut arr : Array Nat := #[1]
  let o := some arr
  for i in [0:n] do
    arr := arr.push i
  return s!"{(o.map sa).getD "-"} {sa arr}"

@[leanto] def branchy (n : Nat) : String := Id.run do
  let mut acc : Array Nat := #[]
  let mut other : Array Nat := #[5, 6]
  for i in [0:n] do
    acc := if i % 3 == 0 then other else acc.push i
    other := other.push (i + 100)
  return s!"{sa acc} {sa other}"

@[leanto] def appendSelf (n : Nat) : String := Id.run do
  let mut a : Array Nat := #[1, 2]
  for _ in [0:n] do
    a := a ++ a
  return sa a

@[leanto] def nestedSnap (n : Nat) : String := Id.run do
  let mut outer : Array (Array Nat) := #[]
  let mut inner : Array Nat := #[]
  for i in [0:n] do
    inner := inner.push i
    outer := outer.push inner
    if i % 2 == 1 then inner := #[]
  return " ".intercalate (outer.toList.map sa)

-- host-passed values: exported functions must leave them alone
@[leanto] def pushAll (xs : Array Nat) (k : Nat) : Array Nat := Id.run do
  let mut a := xs
  for i in [0:k] do
    a := a.push i
  return a

@[leanto] def stepMany (s : St) (k : Nat) : St := (List.range k).foldl step s

@[leanto] def line (i : Nat) : String :=
  " | ".intercalate [extractPush (i % 5), snapshots (i % 5), pairReturn (i % 4), keepOld (i % 6), twoSteps (i % 4),
    setKeepOld (i % 4), dropAppend (List.range (i % 4)), mapValues (i % 4), closureKeep (i % 3), optKeep (i % 3),
    branchy (i % 7), appendSelf (i % 4), nestedSnap (i % 6)]

#eval show IO Unit from do
  IO.FS.writeFile "expected/alias.txt" (String.intercalate "\n" ((List.range 30).map line) ++ "\n")
end Probe.Alias
