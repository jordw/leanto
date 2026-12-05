import Probe.Common
import Std.Data.HashMap
import Std.Data.HashSet
/-! Compound values: structural equality and ordering, map keys,
nested Option, Except, panics and defaults. -/
namespace Probe.Data
open Probe Std

@[leanto] structure Pt where
  x : Int
  y : Int
  deriving BEq, Hashable, Repr, Ord, Inhabited, Leanto.EncodeJson

@[leanto] inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  | dot
  deriving BEq, Hashable, Repr, Ord, Inhabited, Leanto.EncodeJson

@[leanto] inductive Color where
  | red | green | blue
  deriving BEq, Hashable, Repr, Ord, Inhabited, DecidableEq, Leanto.EncodeJson

@[leanto] structure Key where
  name : String
  pt : Pt
  c : Color
  u : UInt8
  deriving BEq, Hashable, Repr, Inhabited, Leanto.EncodeJson

@[leanto] def ptEq (a b : Pt) : Bool := a == b
@[leanto] def ptCmp (a b : Pt) : Ordering := compare a b
@[leanto] def shapeEq (a b : Shape) : Bool := a == b
@[leanto] def shapeCmp (a b : Shape) : Ordering := compare a b
@[leanto] def listEq (a b : List Pt) : Bool := a == b
@[leanto] def listCmp (a b : List Nat) : Ordering := compare a b
@[leanto] def pairEq (a b : Nat × String) : Bool := a == b
@[leanto] def optEq (a b : Option (Option Nat)) : Bool := a == b
@[leanto] def memPt (p : Pt) (xs : List Pt) : Bool := xs.contains p
@[leanto] def memPair (p : Nat × Nat) (xs : List (Nat × Nat)) : Bool := xs.contains p
@[leanto] def idxOf (p : Pt) (xs : List Pt) : Nat := xs.idxOf p
@[leanto] def eraseDup (xs : List Pt) : List Pt := xs.eraseDups
@[leanto] def sortPts (xs : List Pt) : List Pt := xs.mergeSort (fun a b => compare a b != .gt)
@[leanto] def maxPt (a b : Pt) : Pt := if compare a b == .lt then b else a

-- maps and sets with compound keys
@[leanto] def countKeys (ks : List Key) : Nat := (HashSet.ofList ks).size
@[leanto] def lookupKey (ks : List Key) (k : Key) : Option Nat :=
  let m : HashMap Key Nat := ks.foldl (fun m x => m.insert x (m.getD x 0 + 1)) {}
  m.get? k
@[leanto] def pairMap (xs : List ((Nat × String) × Nat)) (k : Nat × String) : Nat := (HashMap.ofList xs).getD k 7
@[leanto] def strKeyMap (xs : List String) (k : String) : Nat := (HashMap.ofList (xs.map (·, 1))).getD k 0
@[leanto] def mapOfMap (xs : List (Nat × Nat)) (k : Nat) : Option (Option Nat) :=
  let m : HashMap Nat (Option Nat) := HashMap.ofList (xs.map fun (a, b) => (a, if b == 0 then none else some b))
  m.get? k
@[leanto] def setEqP (a b : List Pt) : Bool := HashSet.ofList a == HashSet.ofList b
@[leanto] def mapErase (xs : List (Pt × Nat)) (k : Pt) : Nat := ((HashMap.ofList xs).erase k).size

-- Option / Except
@[leanto] def oo (n : Nat) : Option (Option Nat) := if n == 0 then none else if n == 1 then some none else some (some n)
@[leanto] def ooGet (n : Nat) : Nat := match oo n with | some (some k) => k | some none => 100 | none => 200
@[leanto] def unitOpt (b : Bool) : Option Unit := if b then some () else none
@[leanto] def listOO (xs : List Nat) : List (Option (Option Nat)) := xs.map oo
@[leanto] def headOO (xs : List Nat) : Option (Option (Option Nat)) := (xs.map oo).head?
@[leanto] def exc (n : Nat) : Except String (Option (Option Nat)) := if n == 9 then .error "nine" else .ok (oo n)
@[leanto] def excBind (n : Nat) : Except String Nat := do
  let a ← (if n > 5 then Except.error s!"big {n}" else pure (n * 2))
  let b ← (if a == 4 then Except.error "four" else pure (a + 1))
  return a + b
@[leanto] def optBind (a b : Option Nat) : Option Nat := do
  let x ← a
  let y ← b
  guard (x != y)
  return x + y
@[leanto] def orElse (a b : Option Nat) : Option Nat := a <|> b
@[leanto] def getBangOpt (a : Option Pt) : Pt := a.get!
@[leanto] def headBang (xs : List Pt) : Pt := xs.head!
@[leanto] def arrBang (xs : Array Shape) (i : Nat) : Shape := xs[i]!
@[leanto] def arrSetBang (xs : Array Nat) (i : Nat) : Array Nat := xs.set! i 99
@[leanto] def panicky (n : Nat) : Nat := if n > 3 then panic! s!"too big: {n}" else n
@[leanto] def defaultKey : Key := default
@[leanto] def listGetBang (xs : List Color) (i : Nat) : Color := xs[i]!
@[leanto] def eraseIdxBang (xs : Array Nat) (i : Nat) : Array Nat := xs.eraseIdx! i

def pts : List Pt := [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 5⟩, ⟨1, 0⟩]
def shapes : List Shape := [.circle 1, .circle 2, .rect 1 2, .rect 2 1, .dot]
def keys : List Key := [⟨"a", ⟨0, 0⟩, .red, 0⟩, ⟨"a", ⟨0, 0⟩, .red, 1⟩, ⟨"a", ⟨0, 0⟩, .red, 0⟩,
  ⟨"b", ⟨0, 0⟩, .red, 0⟩, ⟨"a", ⟨0, 1⟩, .blue, 0⟩, ⟨"a", ⟨0, 1⟩, .blue, 0⟩]
def pairs {α β} (xs : List α) (ys : List β) : List (α × β) := xs.flatMap fun a => ys.map (a, ·)
def oos : List (Option (Option Nat)) := [none, some none, some (some 0), some (some 3)]
def os : List (Option Nat) := [none, some 0, some 3]
def nls : List (List Nat) := [[], [0], [1], [0, 1], [1, 0], [0, 0]]
def ps : List (Nat × String) := [(0, ""), (0, "a"), (1, ""), (1, "😀"), (1, .singleton (.ofNat 0xE000))]

def cases : List String :=
  (pairs pts pts).flatMap (fun (a, b) => [case "ptEq" [j a, j b] (ptEq a b), case "ptCmp" [j a, j b] (ptCmp a b),
    case "maxPt" [j a, j b] (maxPt a b)]) ++
  (pairs shapes shapes).flatMap (fun (a, b) => [case "shapeEq" [j a, j b] (shapeEq a b), case "shapeCmp" [j a, j b] (shapeCmp a b)]) ++
  (pairs nls nls).map (fun (a, b) => case "listCmp" [j a, j b] (listCmp a b)) ++
  (pairs ps ps).map (fun (a, b) => case "pairEq" [j a, j b] (pairEq a b)) ++
  (pairs oos oos).map (fun (a, b) => case "optEq" [j a, j b] (optEq a b)) ++
  [case "listEq" [j pts, j pts] (listEq pts pts), case "listEq" [j pts, j pts.reverse] (listEq pts pts.reverse)] ++
  pts.flatMap (fun p => [case "memPt" [j p, j pts.tail] (memPt p pts.tail), case "idxOf" [j p, j pts] (idxOf p pts)]) ++
  [case "memPair" [j (1, 2), j [(2, 1), (1, 2)]] (memPair (1, 2) [(2, 1), (1, 2)]),
   case "eraseDup" [j pts] (eraseDup pts), case "sortPts" [j pts] (sortPts pts), case "countKeys" [j keys] (countKeys keys)] ++
  keys.map (fun k => case "lookupKey" [j keys, j k] (lookupKey keys k)) ++
  ps.map (fun k => case "pairMap" [j (ps.zip [1, 2, 3, 4, 5]), j k] (pairMap (ps.zip [1, 2, 3, 4, 5]) k)) ++
  ["__proto__", "constructor", "toString", "a", "hasOwnProperty"].map (fun k =>
    case "strKeyMap" [j ["__proto__", "toString", "a"], j k] (strKeyMap ["__proto__", "toString", "a"] k)) ++
  [0, 1, 2, 3].map (fun k => case "mapOfMap" [j [(1, 0), (2, 5)], j k] (mapOfMap [(1, 0), (2, 5)] k)) ++
  [case "setEqP" [j pts, j pts.reverse] (setEqP pts pts.reverse), case "setEqP" [j pts, j pts.tail] (setEqP pts pts.tail),
   case "mapErase" [j (pts.zip [1, 2, 3, 4, 5]), j (Pt.mk 1 0)] (mapErase (pts.zip [1, 2, 3, 4, 5]) ⟨1, 0⟩)] ++
  [0, 1, 2, 7, 9].flatMap (fun k => [case "oo" [j k] (oo k), case "ooGet" [j k] (ooGet k), case "exc" [j k] (exc k),
    case "excBind" [j k] (excBind k)]) ++
  [true, false].map (fun x => case "unitOpt" [j x] (unitOpt x)) ++
  [case "listOO" [j [0, 1, 2]] (listOO [0, 1, 2]), case "headOO" [j [0, 1]] (headOO [0, 1]), case "headOO" [j ([] : List Nat)] (headOO []),
   case "headOO" [j [1]] (headOO [1])] ++
  (pairs os os).flatMap (fun (a, b) => [case "optBind" [j a, j b] (optBind a b), case "orElse" [j a, j b] (orElse a b)]) ++
  [case "getBangOpt" [j (none : Option Pt)] (getBangOpt none), case "headBang" [j ([] : List Pt)] (headBang []),
   case "arrBang" [j #[Shape.dot], j 3] (arrBang #[.dot] 3), case "arrSetBang" [j #[1, 2], j 5] (arrSetBang #[1, 2] 5),
   case "panicky" [j 9] (panicky 9), case "defaultKey" [] defaultKey, case "listGetBang" [j [Color.green], j 4] (listGetBang [.green] 4), case "eraseIdxBang" [j #[1, 2], j 5] (eraseIdxBang #[1, 2] 5)]

#eval emit "Data" cases
end Probe.Data
