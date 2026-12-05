import Probe.Common
import Std.Data.HashMap
/-! In-place updates (rw/brisk-crane, Leanto/Own.lean): every case keeps an
old array alive through a path the ownership analysis must see, then
updates. Lean's result is the reference; a TS result that differs means an
array that something else held was updated in place. Exported functions
are also called twice by audit/ts/alias.test.ts on the same host values,
which must not change. Generated against the merged tree (run.sh merged). -/
namespace Probe.Alias
open Probe Std

@[leanto] structure St where
  log : Array Nat
  n : Nat
  deriving Leanto.EncodeJson, Inhabited

@[leanto] structure Pair where
  a : St
  b : St
  deriving Leanto.EncodeJson

@[leanto] inductive Wrap where
  | one (xs : Array Nat)
  | two (xs ys : Array Nat)
  deriving Leanto.EncodeJson

def pushAll (a : Array Nat) (k : Nat) : Array Nat := Id.run do
  let mut a := a
  for i in [0:k] do a := a.push i
  return a

def step (s : St) (i : Nat) : St := { s with log := s.log.push i, n := s.n + 1 }
def run (s : St) (k : Nat) : St := Id.run do
  let mut s := s
  for i in [0:k] do s := step s i
  return s

-- 1. toList: the list is the array itself in TS
@[leanto] def toListThenPush (k : Nat) : List Nat × Array Nat :=
  let a := pushAll #[] k
  let l := a.toList
  (l, pushAll a 2)
-- 2. a fold whose step sometimes returns a captured array instead of its accumulator
@[leanto] def foldSwap (k : Nat) : Array Nat × Array Nat :=
  let keep := pushAll #[] 3
  let r := (List.range k).foldl (fun acc i => if i == 2 then keep else acc.push i) #[]
  (keep, r)
-- 3. a loop that reassigns its variable to another live array
@[leanto] def loopSwap (k : Nat) : Array Nat × Array Nat := Id.run do
  let other := pushAll #[] 2
  let mut a : Array Nat := #[]
  for i in [0:k] do
    if i == 3 then a := other else a := a.push i
  return (other, a)
-- 4. the same state twice in a structure, then a step on one of them
@[leanto] def twice (k : Nat) : Pair :=
  let s := run default k
  let p : Pair := ⟨s, s⟩
  { p with b := step p.b 99 }
-- 5. an array in a map, read back and pushed
@[leanto] def inMap (k : Nat) : Array Nat × Array Nat :=
  let a := pushAll #[] k
  let m : HashMap Nat (Array Nat) := HashMap.emptyWithCapacity.insert 0 a
  let b := (m.getD 0 #[]).push 7
  (m.getD 0 #[], b)
-- 6. an array in a union, matched and pushed
@[leanto] def inUnion (k : Nat) : Wrap × Array Nat :=
  let w := Wrap.two (pushAll #[] k) #[]
  let r := match w with | .one xs => xs.push 1 | .two xs _ => xs.push 2
  (w, r)
-- 7. captured by a closure, then updated, then the closure runs
@[leanto] def closure (k : Nat) : Nat × Array Nat :=
  let a := pushAll #[] k
  let f := fun (_ : Nat) => a.size
  let b := pushAll a 5
  (f 0, b)
-- 8. an element of an array of arrays, pushed in a loop
@[leanto] def nested (k : Nat) : Array (Array Nat) × Array Nat :=
  let outer := #[pushAll #[] k, #[]]
  let inner := pushAll outer[0]! 3
  (outer, inner)
-- 9. an Option holding an array
@[leanto] def inOption (k : Nat) : Option (Array Nat) × Array Nat :=
  let o := some (pushAll #[] k)
  let r := match o with | some xs => pushAll xs 2 | none => #[]
  (o, r)
-- 10. a pair holding the same array twice
@[leanto] def pairTwice (k : Nat) : (Array Nat × Array Nat) × Array Nat :=
  let a := pushAll #[] k
  let p := (a, a)
  (p, pushAll p.1 2)
-- 11. an exported function given host arrays: never updated in place
@[leanto] def hostRun (s : St) (k : Nat) : St := run s k
@[leanto] def hostPush (a : Array Nat) (k : Nat) : Array Nat := pushAll a k
@[leanto] def hostPair (p : Pair) : Pair := { p with a := step p.a 1, b := step p.b 2 }
-- 12. a host callback returning an array the host keeps
@[leanto] def viaCallback (f : Nat → Array Nat) (k : Nat) : Array Nat := pushAll (f k) 3
-- 13. a default value (`Inhabited`) updated
@[leanto] def fromDefault (k : Nat) : St × St := (default, run default k)
-- 14. Array.append onto an owned array whose argument stays live
@[leanto] def appendKeep (k : Nat) : Array Nat × Array Nat := Id.run do
  let ys := pushAll #[] 2
  let mut a : Array Nat := #[]
  for i in [0:k] do a := a ++ ys; a := a.push i
  return (ys, a)
-- 15. the result of a step returned alongside the state it came from, inside a loop
@[leanto] def keepOld (k : Nat) : Array St := Id.run do
  let mut s : St := default
  let mut olds : Array St := #[]
  for i in [0:k] do
    olds := olds.push s
    s := step s i
  return olds.push s
-- 16. Array.set! inside a loop whose index reads the array
@[leanto] def setLoop (k : Nat) : Array Nat × Array Nat := Id.run do
  let orig := pushAll #[] k
  let mut a := orig
  for i in [0:k] do a := a.set! i (a.size + i)
  return (orig, a)
-- 17. List.toArray of a list kept, then pushed
@[leanto] def listToArr (xs : List Nat) : List Nat × Array Nat := (xs, pushAll xs.toArray 2)
@[leanto] def listToArrLocal (k : Nat) : List Nat × Array Nat :=
  let xs := (pushAll #[] k).toList
  (xs, pushAll xs.toArray 2)
-- 18. a step on a state read from an array of states
@[leanto] def fromArray (k : Nat) : Array St × St :=
  let sts := #[run default k]
  (sts, step sts[0]! 5)

def ks : List Nat := [0, 1, 4]
def cases : List String :=
  ks.flatMap fun k => [case "toListThenPush" [j k] (toListThenPush k), case "foldSwap" [j k] (foldSwap k),
    case "loopSwap" [j k] (loopSwap k), case "twice" [j k] (twice k), case "inMap" [j k] (inMap k),
    case "inUnion" [j k] (inUnion k), case "closure" [j k] (closure k), case "nested" [j k] (nested k),
    case "inOption" [j k] (inOption k), case "pairTwice" [j k] (pairTwice k), case "fromDefault" [j k] (fromDefault k),
    case "appendKeep" [j k] (appendKeep k), case "keepOld" [j k] (keepOld k), case "setLoop" [j k] (setLoop k),
    case "listToArrLocal" [j k] (listToArrLocal k), case "fromArray" [j k] (fromArray k),
    case "hostRun" [j (run default 2), j k] (hostRun (run default 2) k), case "hostPush" [j #[1, 2], j k] (hostPush #[1, 2] k),
    case "hostPair" [j (Pair.mk (run default 1) (run default 1))] (hostPair ⟨run default 1, run default 1⟩),
    case "listToArr" [j [1, 2]] (listToArr [1, 2]),
    case "viaCallback" [j k] (viaCallback (fun i => #[i, i]) k)]

#eval emit "Alias" cases
end Probe.Alias
