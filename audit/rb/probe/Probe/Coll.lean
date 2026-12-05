import Leanto
import Std.Data.HashMap
import Std.Data.HashSet
open Std
namespace Probe.Coll

@[leanto] inductive Color | red | green | blue
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

@[leanto] structure Pt where
  x : Int
  y : Int
  tag : String
  deriving BEq, Hashable, Repr, DecidableEq, Inhabited

@[leanto] inductive Shape
  | circle (r : Nat)
  | rect (w h : Nat)
  | poly (pts : List Pt)
  deriving BEq, Hashable, Repr, Inhabited

@[leanto] def headBang (xs : List Nat) : Nat := xs.head!
@[leanto] def getBang (xs : Array String) (i : Nat) : String := xs[i]!
@[leanto] def getBangL (xs : List (List Nat)) (i : Nat) : List Nat := xs[i]!
@[leanto] def getD (xs : Array Nat) (i : Nat) : Nat := xs.getD i 42
@[leanto] def optGet (o : Option Nat) : Nat := o.get!
@[leanto] def panicky (n : Nat) : Nat := if n > 5 then panic! "too big" else n
@[leanto] def maxL (xs : List Int) : Option Int := xs.max?
@[leanto] def sortL (xs : List Int) : List Int := xs.mergeSort (· ≤ ·)
@[leanto] def dedup (xs : List Nat) : List Nat := xs.eraseDups
@[leanto] def lookup (k : String) (xs : List (String × Nat)) : Option Nat := xs.lookup k
@[leanto] def findIdx (xs : List Nat) : Option Nat := xs.findIdx? (· > 3)
@[leanto] def span (xs : List Nat) : List Nat × List Nat := xs.span (· < 3)
@[leanto] def rot (xs : List Nat) (n : Nat) : List Nat := xs.rotateLeft n
@[leanto] def interleave (xs : List Nat) : List Nat := xs.intersperse 0
@[leanto] def flat (xs : List (List Nat)) : List Nat := xs.flatten
@[leanto] def foldr (xs : List Nat) : List Nat := xs.foldr (fun x acc => x :: x :: acc) []
@[leanto] def extract (xs : Array Nat) (a b : Nat) : Array Nat := xs.extract a b
@[leanto] def zipped (xs : List Nat) (ys : List String) : List (Nat × String) := xs.zip ys
@[leanto] def unzipped (xs : List (Nat × String)) : List Nat × List String := xs.unzip
@[leanto] def takeBig (xs : List Nat) : List Nat := xs.take (2^70)
@[leanto] def replicate (n : Nat) : List (List Nat) := List.replicate n []
@[leanto] def setNested (n : Nat) : List (List Nat) :=
  let xs : Array (List Nat) := Array.replicate n []
  (xs.modify 0 (1 :: ·)).toList
@[leanto] def ptEq (a b : Pt) : Bool := a == b
@[leanto] def shapeEq (a b : Shape) : Bool := a == b
@[leanto] def colorEq (a b : Color) : Bool := a == b
@[leanto] def colorIdx : Color → Nat | .red => 0 | .green => 1 | .blue => 2
@[leanto] def area : Shape → Nat
  | .circle r => 3 * r * r
  | .rect w h => w * h
  | .poly ps => ps.length

-- maps with compound keys
@[leanto] def countPairs (xs : List (Nat × String)) : List Nat :=
  let m : HashMap (Nat × String) Nat := xs.foldl (fun m k => m.insert k (m.getD k 0 + 1)) {}
  xs.map (fun k => m.getD k 0) ++ [m.size]
@[leanto] def countPts (xs : List Pt) : List Nat :=
  let m : HashMap Pt Nat := xs.foldl (fun m k => m.insert k (m.getD k 0 + 1)) {}
  xs.map (fun k => m.getD k 0) ++ [m.size]
@[leanto] def countColors (xs : List Color) : List Nat :=
  let m : HashMap Color Nat := xs.foldl (fun m k => m.insert k (m.getD k 0 + 1)) {}
  xs.map (fun k => m.getD k 0) ++ [m.size]
@[leanto] def setSize (xs : List String) : Nat := (HashSet.ofList xs).size
@[leanto] def eraseAll (xs : List Nat) (ys : List Nat) : Nat :=
  (ys.foldl (fun m k => m.erase k) (HashSet.ofList xs)).size
@[leanto] def mapOfList (xs : List (String × Nat)) (k : String) : Option Nat := (HashMap.ofList xs)[k]?
@[leanto] def alterTwice (xs : List String) : List Nat :=
  let m : HashMap String Nat := xs.foldl (fun m k => m.alter k (fun | none => some 1 | some n => if n ≥ 2 then none else some (n + 1))) {}
  xs.map (fun k => m.getD k 0)
@[leanto] def versions (xs : List Nat) : List Nat :=
  -- old versions of a map read after newer ones are made
  let m0 : HashMap Nat Nat := {}
  let m1 := m0.insert 1 1
  let m2 := m1.insert 2 2
  let m3 := m1.insert 3 3
  let m4 := m2.erase 1
  xs.map (fun k => m0.getD k 0 + 10 * m1.getD k 0 + 100 * m2.getD k 0 + 1000 * m3.getD k 0 + 10000 * m4.getD k 0)

-- nested Option / Except
@[leanto] def oo (n : Nat) : Option (Option Nat) := if n == 0 then none else if n == 1 then some none else some (some n)
@[leanto] def ooLen (xs : List (Option (Option Nat))) : Nat := (xs.filterMap id).length
@[leanto] def ooFlat (x : Option (Option Nat)) : Option Nat := x.join
@[leanto] def ooHead (xs : List (Option Nat)) : Option (Option Nat) := xs.head?
@[leanto] def ooFind (xs : List (Option Nat)) : Option (Option Nat) := xs.find? (·.isNone)
@[leanto] def optUnit (b : Bool) : Option Unit := if b then some () else none
@[leanto] def exOpt (n : Nat) : Except String (Option Nat) := if n == 0 then .error "zero" else if n == 1 then .ok none else .ok (some n)
@[leanto] def exChain (xs : List Nat) : Except String Nat := do
  let mut acc := 0
  for x in xs do
    if x == 13 then throw s!"unlucky at {acc}"
    acc := acc + x
  return acc
@[leanto] def exNested (n : Nat) : Except (Except String Nat) (Option (Option Nat)) :=
  if n == 0 then .error (.error "e") else if n == 1 then .error (.ok 1) else .ok (oo (n - 2))

end Probe.Coll
